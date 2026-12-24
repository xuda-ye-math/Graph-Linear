import GraphLinear.Driver.LabelH
import GraphLinear.Driver.PhaseG
import GraphLinear.Pilot.Decide
import GraphLinear.Pilot.Decision

/-!
# The driver on the second graph

`phaseH fmt R W tG aG tH aH br` runs the comparison on the second graph `H`, in the block with
the bases `tH`, `aH`, after the branch `br` was taken on the first graph (block `tG`, `aG`):
the first phase with the cutoff at the edge count of the first graph (`frontH`), the labelling
in the comparison mode (`labelH`), the canonical edge list of `H` (`Pilot.sortEdges`) and the
decision (`Pilot.decide`), which compares the canonical edge lists and writes `1` with the
images of `π_G π_H⁻¹` or `0`.

`phaseH_wp`: from a state described by `GDone`, the run writes a decision `d` with
`Pilot.Decision G H d`, after at most `labelCost K A' j G + 465 (n + m + 1)` operations, a
bound in terms of the first graph only (`model lem::exact_comparison`): the second graph is cut
off at the edge count of the first, its branch is stopped at the first difference from the
branch of the first graph, and its canonization of a whole graph runs only when the first graph
took it too.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Scales Pilot Linear Routines.Tape
open scoped Classical

/-- The driver on the second graph, for the branch `br` taken on the first graph. -/
def phaseH (fmt : Format) (R : Procs) (W : Program) (tG aG tH aH : ℕ) (br : Branch) : Stmt :=
  frontH fmt tH aH (tG + 1) <| labelH R W tG aG tH aH br <|
    sortEdges tH aH <| decide aG tH aH

/-- The decision from the canonical edge words of two graphs numbered by the combined
algorithm (`model lem::exact_comparison`). -/
theorem decision_of_algRel (C : Relations.GraphCanonizer) {n : ℕ} {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : algRel kernelSide denseSide C G πG)
    (hH : algRel kernelSide denseSide C H πH) {LG LH : List ℕ}
    (hLG : LG ++ [n] = edgeWords (πG • G)) (hLH : LH ++ [n] = edgeWords (πH • H)) :
    Decision G H (if LG = LH then 1 :: permWords (Compare.witness πG πH) else [0]) := by
  split_ifs with hL
  · have hK : πG • G = πH • H := edgeWords_inj (by rw [← hLG, ← hLH, hL])
    exact Or.inr ⟨isoOfSmulEq (Compare.witness_smul hK), rfl⟩
  · refine decision_reject fun hiso => hL ?_
    have hK := (algRel_smul_eq_iff kernelSide denseSide C hG hH).2 hiso
    rw [hK, ← hLH] at hLG
    exact List.append_cancel_right hLG

variable {R : Procs} {Log : LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u}

set_option maxRecDepth 4096 in
/-- **The driver on the second graph.** -/
theorem phaseH_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {w tG aG tH aH n : ℕ} {G H : Graph n} {y : List ℕ}
    (hy : Presents fmt n H y) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (ht : tG + 4000 ≤ tH) (ha : aG + 4000 ≤ aH) {br : Branch} {πG : Equiv.Perm (Fin n)}
    {u : ℕ} {σ : HState} (hσ : GDone (hW.canonizerAt w) Log w tG aG n G br πG u σ)
    (hinp : σ.inp = y) (hcap : u + 2 * (n + 2) ^ e₀ + 4096 * (n * n + n + 1) < 2 ^ w) :
    WP w (phaseH fmt R W tG aG tH aH br)
      (fun c τ => c ≤ labelCost K A' j G + 465 * (n + edgeCount G + 1) ∧
        ∃ d, Decision G H d ∧ τ.out = σ.out ++ d) σ := by
  set Q : ℕ → List ℕ → Prop := fun c o =>
    c ≤ labelCost K A' j G + 465 * (n + edgeCount G + 1) ∧
      ∃ d, Decision G H d ∧ o = σ.out ++ d with hQdef
  have hQ : CostAntitone Q := fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩
  have hmn := two_mul_edgeCount_add_le G
  have hwl : 4096 * (n + edgeCount G + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
      (lt_of_le_of_lt (Nat.le_add_left _ _) hcap)
  have hus := hσ.base.used
  unfold phaseH
  -- 1. the first phase, with the cutoff at the edge count of `G`
  refine frontH_runs fmt tH aH (tG + 1) hy [] (edgeCount G) (by omega) _ Q σ hQ
    ⟨by simp [hinp], hσ.var_m2, edgeCount_le_sq G,
      fun B h1 h2 => hσ.base.not_live (by omega), by omega⟩
    (fun hne => ⟨by beta_reduce; omega, _,
      decision_reject fun ⟨φ⟩ => hne (edgeCount_iso φ).symm, rfl⟩)
    fun hmH τ₁ ⟨hF, g₁⟩ => ?_
  have hmH' : edgeCount H = edgeCount G := not_not.1 hmH
  have B₀ : Base (fun B => B < aG + 4000) u (σ.setInp []) :=
    ⟨hσ.base.fresh, hσ.base.used, hσ.base.tape, hσ.base.head⟩
  have B₁ : Base (fun B => B < aG + 4000 ∨ B = aH ∨ B = aH + 13 ∨
      (aH + 100 ≤ B ∧ B < aH + 104)) (u + 7 * (n * n + n + 1)) τ₁ := B₀.grow g₁
  have keepV₁ : ∀ x, x < tH → τ₁.var x = σ.var x := fun x hx =>
    g₁.var x (by simp only [win]; omega)
  have keepA₁ : ∀ B, B < aH → τ₁.arr B = σ.arr B := fun B hB => g₁.arr B (by omega)
  -- 2. the labelling in the comparison mode
  obtain ⟨D, hD, hRun⟩ := labelH_runs (w := w) (H := H)
    (S := fun B => B < aG + 4000 ∨ B = aH ∨ B = aH + 13 ∨ (aH + 100 ≤ B ∧ B < aH + 104))
    (u := u + 7 * (n * n + n + 1)) hW hR hA hfb hκ hκW (by omega) (by omega)
    (fun B h => by omega) ht ha hmH' br hσ.branch_eq
  have hamb : br = .kernel →
      τ₁.var (tG + 200 + 1500) = Kernel.numAmbiguous (work G) (ℓ n) := fun h =>
    (keepV₁ _ (by omega)).trans (hσ.ambig h)
  refine hRun _ _ τ₁ (hQ.shift _)
    ⟨hF, B₁, hamb,
      fun h => hR.log_congr _ _ _ _ _ σ τ₁ (hσ.log h) (fun x _ _ => keepV₁ x (by omega))
        (fun B _ _ => keepA₁ B (by omega))⟩
    (fun hd => ⟨by beta_reduce; omega, _, decision_reject (hD hd), by rw [g₁.out]; rfl⟩)
    fun hnd τ₂ ⟨⟨πH, hπH, hPiH⟩, g₂⟩ => ?_
  have B₂ := B₁.grow g₂
  have hu₂ := B₂.used
  obtain ⟨esH, hesH, hEH⟩ := hF.edges
  have hlenH : (vals esH).length = edgeCount G := by
    rw [show (vals esH).length = esH.length by simp [vals], hesH.length_eq, hmH']
  have v₂ : ∀ x, x < tH + 60 → τ₂.var x = τ₁.var x := fun x hx => g₂.var x (by omega)
  -- 3. the canonical edge list of `H`
  refine sortEdges_runs w tH aH n (vals esH) (Parse.vals_lt esH) _ _ τ₂ ((hQ.shift _).shift _)
    ⟨by rw [v₂ _ (by omega), hF.var_n], by rw [v₂ _ (by omega), hF.var_m2, hlenH, hmH'],
      by rw [v₂ _ (by omega), hF.one], by rw [g₂.arr _ (by omega), hEH],
      by rw [hPiH, length_permWords], fun x hx => lt_of_mem_permWords (by rwa [hPiH] at hx),
      B₂.not_live (by omega), fun i h1 h2 => B₂.not_live (by omega),
      by rw [hlenH]; omega, by rw [hlenH]; exact hwl⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃, i₃, e₃⟩ => ?_
  have g₃ := e₃.grows i₃ (fun B hB => by simp at hB; omega) le_rfl
  have B₃ := B₂.grow g₃
  have hu₃ := B₃.used
  have v₃ : ∀ x, x < tH + 120 → τ₃.var x = τ₂.var x := fun x hx =>
    e₃.var x (by simp only [win]; omega)
  have keepA : ∀ B, B < aH → τ₃.arr B = σ.arr B := fun B hB => by
    rw [e₃.arr B (by omega), g₂.arr B (by omega), keepA₁ B hB]
  have hLG : τ₃.arr (aG + 11) ++ [n] = edgeWords (πG • G) := by
    rw [keepA _ (by omega)]; exact hσ.L
  have hLH : τ₃.arr (aH + 11) ++ [n] = edgeWords (πH • H) := by
    rw [a₃, hPiH, flat_canonPairs hesH πH]
  have hlen11H : (τ₃.arr (aH + 11)).length = 2 * edgeCount G := by
    rw [a₃, length_flat, length_canonPairs, hlenH]
  have hlen11G : (τ₃.arr (aG + 11)).length = 2 * edgeCount G := by
    rw [keepA _ (by omega)]; exact hσ.lenL
  have v₃1 : τ₃.var (tH + 1) = 2 * edgeCount G := by
    rw [v₃ _ (by omega), v₂ _ (by omega), hF.var_m2, hmH']
  -- 4. the decision
  refine (decide_wp w aG tH aH n πG πH τ₃ (by omega)
    (by rw [v₃ _ (by omega), v₂ _ (by omega), hF.var_n]) (by rw [v₃1, hlen11G])
    (by rw [v₃ _ (by omega), v₂ _ (by omega), hF.one]) (by rw [hlen11H, hlen11G])
    (by rw [keepA _ (by omega)]; exact hσ.pi) (by rw [e₃.arr _ (by omega), hPiH])
    (B₃.not_live (by omega)) (by rw [hlenH] at hu₃; omega) (by rw [v₃1]; omega)).mono
    fun c τ' ⟨hc, hout⟩ => ?_
  refine ⟨?_, _, decision_of_algRel _ hσ.rel
    (show algRel kernelSide denseSide _ H πH from hπH) hLG hLH, ?_⟩
  · rw [v₃1] at hc
    beta_reduce
    rw [hlenH]
    omega
  · rw [hout, e₃.out, g₂.out, g₁.out]
    rfl

end GraphLinear.Driver
