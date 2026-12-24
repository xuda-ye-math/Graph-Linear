import GraphLinear.Driver.Label
import GraphLinear.Pilot.Output
import GraphLinear.Pilot.SortEdges

/-!
# The driver on the first graph

`phaseG fmt R W tG aG k` runs the combined algorithm on the first graph `G`, in the block of
variables and arrays with the bases `tG`, `aG`: the first phase (`frontG`), the labelling of
the working graph by the branch taken (`labelG`), the canonical edge list of `G` renamed by the
labelling (`Pilot.sortEdges`: the labelling of the working graph is used as a numbering of `G`
itself, so a complement is undone), and the output of the canonical part (`Pilot.outCanon`).
Then it runs `k br` for the branch `br` taken.

`phaseG_wp`: from the start state, `k br` starts in a state described by `GDone`, which holds
what the comparison on the second graph reads: the numbering, the canonical edge words, the
output so far, the data of the branch, and the untouched part of the memory. The cost is at
most `labelCost K A' j G + 440 (n + m + 1)`.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Scales Pilot Linear Routines.Tape
open scoped Classical

/-- The driver on the first graph: read, orient, label the working graph, sort the canonical
edge list, write the canonical part of the output, and run `k` for the branch taken. -/
def phaseG (fmt : Format) (R : Procs) (W : Program) (tG aG : ℕ) (k : Branch → Stmt) : Stmt :=
  frontG fmt tG aG <| labelG R W tG aG fun br =>
    sortEdges tG aG <| .seq (outCanon tG aG) (k br)

/-- The state after the driver on the first graph `G`, when the branch `br` was taken and `πG`
is the numbering: `n` and `2 m` in the variables `tG`, `tG + 1`, the numbering in the array
`aG + 4`, the canonical edge words in `aG + 11`, the canonical part of the output written, the
data of the branch for the comparison, and every array outside the block of `G` dead and
empty. -/
structure GDone (C : Relations.GraphCanonizer) (Log : LogPred) (w tG aG n : ℕ) (G : Graph n)
    (br : Branch) (πG : Equiv.Perm (Fin n)) (u : ℕ) (σ : HState) : Prop where
  rel : algRel kernelSide denseSide C G πG
  branch_eq : branch kernelSide (work G) = br
  var_n : σ.var tG = n
  var_m2 : σ.var (tG + 1) = 2 * edgeCount G
  pi : σ.arr (aG + 4) = permWords πG
  L : σ.arr (aG + 11) ++ [n] = edgeWords (πG • G)
  lenL : (σ.arr (aG + 11)).length = 2 * edgeCount G
  out : σ.out = edgeWords (πG • G) ++ permWords πG
  ambig : br = .kernel → σ.var (tG + 200 + 1500) = Kernel.numAmbiguous (work G) (ℓ n)
  log : br ≠ .kernel → Log w (tG + 3300) (aG + 2200) n (work G) σ
  base : Base (fun B => B < aG + 4000) u σ

variable {R : Procs} {Log : LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u}

/-- **The driver on the first graph.** -/
theorem phaseG_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {w tG aG n : ℕ} {G : Graph n} {x : List ℕ} (hx : Presents fmt n G x)
    (y : List ℕ) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (hcap : 4 * (n + 2) ^ e₀ + 4096 * (n * n + n + 1) < 2 ^ w)
    (k : Branch → Stmt) (Q : ℕ → List ℕ → Prop) (hQ : CostAntitone Q)
    (hk : ∀ br τ πG, τ.inp = y →
      GDone (hW.canonizerAt w) Log w tG aG n G br πG
        (2 * (n + 2) ^ e₀ + 12 * (n * n + n + 1)) τ →
      WP w (k br) (fun c τ' =>
        Q (labelCost K A' j G + 440 * (n + edgeCount G + 1) + c) τ'.out) τ) :
    WP w (phaseG fmt R W tG aG k) (fun c τ' => Q c τ'.out) (HState.start (x ++ y)) := by
  have hmn := two_mul_edgeCount_add_le G
  have hwl : 4096 * (n + edgeCount G + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
      (lt_of_le_of_lt (Nat.le_add_left _ _) hcap)
  unfold phaseG
  -- 1. the first phase
  refine frontG_runs fmt tG aG hx y _ Q _ hQ ⟨by simp, fun B _ _ => by simp, by simp; omega⟩
    (fun h => h.elim) fun _ τ₁ ⟨hF, g₁⟩ => ?_
  have B₁ : Base (fun B => B = aG ∨ B = aG + 13 ∨ (aG + 100 ≤ B ∧ B < aG + 104))
      (7 * (n * n + n + 1)) τ₁ :=
    (Base.start y).grow' g₁ (fun B h => h.resolve_left id) (by omega)
  -- 2. the labelling of the working graph
  refine labelG_wp hW hR hA hfb hκ hκW (by omega) (by omega) (fun B h => by omega) _ _
    (hQ.shift _) hF B₁ fun br τ₂ hbr L => ?_
  obtain ⟨πG, hπG, hPi⟩ := L.pi
  have g₂ := L.grows
  have B₂ := B₁.grow g₂
  have hu₂ := B₂.used
  obtain ⟨es, hes, hE⟩ := hF.edges
  have hlen : (vals es).length = edgeCount G := by
    rw [show (vals es).length = es.length by simp [vals], hes.length_eq]
  have v₂ : ∀ x, x < tG + 60 → τ₂.var x = τ₁.var x := fun x hx => g₂.var x (by omega)
  -- 3. the canonical edge list
  refine sortEdges_runs w tG aG n (vals es) (Parse.vals_lt es) _ _ τ₂ ((hQ.shift _).shift _)
    ⟨by rw [v₂ _ (by omega), hF.var_n], by rw [v₂ _ (by omega), hF.var_m2, hlen],
      by rw [v₂ _ (by omega), hF.one], by rw [g₂.arr _ (by omega), hE],
      by rw [hPi, length_permWords], fun x hx => lt_of_mem_permWords (by rwa [hPi] at hx),
      B₂.not_live (by omega), fun i h1 h2 => B₂.not_live (by omega),
      by rw [hlen]; omega, by rw [hlen]; exact hwl⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃, i₃, e₃⟩ => ?_
  have v₃ : ∀ x, x < tG + 120 ∨ tG + 180 ≤ x → τ₃.var x = τ₂.var x := fun x hx =>
    e₃.var x (by simp only [win]; omega)
  have hL3 : (τ₃.arr (aG + 11)).length = 2 * edgeCount G := by
    rw [a₃, length_flat, length_canonPairs, hlen]
  have a₃4 : τ₃.arr (aG + 4) = permWords πG := by rw [e₃.arr _ (by omega), hPi]
  have hLG : τ₃.arr (aG + 11) ++ [n] = edgeWords (πG • G) := by
    rw [a₃, hPi, flat_canonPairs hes πG]
  have g₃ := e₃.grows i₃ (fun B hB => by simp at hB; omega) le_rfl
  have B₃ := B₂.grow g₃
  have hu₃ := B₃.used
  have v₃1 : τ₃.var (tG + 1) = 2 * edgeCount G := by
    rw [v₃ _ (by omega), v₂ _ (by omega), hF.var_m2]
  -- 4. the output of the canonical part
  rw [wp_seq]
  refine (outCanon_wp tG aG n τ₃ (by rw [v₃ _ (by omega), v₂ _ (by omega), hF.var_n])
    (by rw [v₃ _ (by omega), v₂ _ (by omega), hF.one]) (by rw [hL3, v₃1])
    (by rw [a₃4, length_permWords]) (by rw [v₃1]; omega)).mono
    fun c₄ τ₄ ⟨hc₄, hout, hinp, hvar, harr, hlive, htape, hhead⟩ => ?_
  have hu₄ : τ₄.used = τ₃.used := by simp only [HState.used, harr, hlive]
  have g : GDone (hW.canonizerAt w) Log w tG aG n G br πG
      (2 * (n + 2) ^ e₀ + 12 * (n * n + n + 1)) τ₄ :=
    { rel := hπG
      branch_eq := hbr
      var_n := by rw [hvar _ (by simp [win]), v₃ _ (by omega), v₂ _ (by omega), hF.var_n]
      var_m2 := by rw [hvar _ (by simp [win]), v₃1]
      pi := by rw [harr, a₃4]
      L := by rw [harr, hLG]
      lenL := by rw [harr, hL3]
      out := by
        rw [hout, e₃.out, g₂.out, g₁.out, ← hLG, a₃4]
        simp
      ambig := fun h => by
        rw [hvar _ (by simp only [win]; omega), v₃ _ (by omega), L.ambig h]
      log := fun h => hR.log_congr _ _ _ _ _ τ₂ τ₄ (L.log h)
        (fun x h1 h2 => by rw [hvar x (by simp only [win]; omega), v₃ x (by omega)])
        (fun B h1 h2 => by rw [harr, e₃.arr B (by omega)])
      base :=
        { fresh := fun B hB => by
            have := B₃.fresh B (by omega)
            rwa [harr, hlive]
          used := by rw [hu₄, hlen] at *; omega
          tape := by rw [htape, B₃.tape]
          head := by rw [hhead, B₃.head] } }
  refine (hk br τ₄ πG (by rw [hinp, i₃, g₂.inp, g₁.inp]; rfl) g).mono
    fun c τ' h => hQ _ _ _ ?_ h
  rw [v₃1] at hc₄
  beta_reduce
  rw [hlen]
  omega

end GraphLinear.Driver
