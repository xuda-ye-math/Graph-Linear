import GraphLinear.DriverV2.Short
import GraphLinear.DriverV2.Label

/-!
# The driver of the new algorithm on the first graph

`phaseG` is the run on the first graph `G` (`linear def::algorithm`, `Order(G)` and the output):
the shortcut stage; if the colours after two rounds are distinct, the numbering by colour;
otherwise the orientation, the incidence lists of the working graph and the labelling phase;
then the canonical edge list of the ORIGINAL graph in the numbering and the output of the
canonical part (`tailG`).

`phaseG_wp`: the continuation of the branch `br` starts in a state described by `GDone` (the
numbering, the canonical edge words, the output, the check log, the data that the run on the
second graph compares with), after at most `LinearV2.labelCost K A' j G + 2600 (n + m + 1)`
operations.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

section PhaseG

variable {w : ℕ} {Sec : LinearV2.SecondSide}

/-- The canonical edge list of the ORIGINAL graph in the numbering and the output of the
canonical part. -/
def tailG (t a : ℕ) (k : Stmt) : Stmt := sortEdges t a (.seq (outCanon t a) k)


/-- **The canonical edge list and the output of the canonical part** (`Pilot.sortEdges`,
`Pilot.outCanon`), for a numbering `π` of `G` in `a + 4`. Cost `320 (n + m + 1)`. -/
theorem tailG_wp {t a n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (π : Equiv.Perm (Fin n)) {k : Stmt} {Q : ℕ → List ℕ → Prop} (hQ : CostAntitone Q)
    {σ : HState} (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 2 * edgeCount G)
    (h4 : σ.var (t + 4) = 1) (ha : σ.arr a = flat (vals es))
    (hpi : σ.arr (a + 4) = permWords π) (hl11 : a + 11 ∉ σ.live)
    (hl80 : ∀ i, 80 ≤ i → i < 100 → a + i ∉ σ.live)
    (hcap : σ.used + 128 * (n + edgeCount G + 1) < 2 ^ w)
    (hw : 4096 * (n + edgeCount G + 1) < 2 ^ w)
    (hk : ∀ τ, τ.arr (a + 11) ++ [n] = edgeWords (π • G) →
      (τ.arr (a + 11)).length = 2 * edgeCount G →
      τ.out = σ.out ++ (edgeWords (π • G) ++ permWords π) → τ.inp = σ.inp →
      (∀ x, ¬ win t 40 180 x → τ.var x = σ.var x) →
      (∀ B, B ≠ a + 11 → ¬ (a + 80 ≤ B ∧ B < a + 100) → τ.arr B = σ.arr B) →
      (∀ (S : ℕ → Prop) (u : ℕ), Driver.Base S u σ →
        Driver.Base (fun B => S B ∨ (B = a + 11 ∨ (a + 80 ≤ B ∧ B < a + 100)))
          (u + 2 * edgeCount G) τ) →
      WP w k (fun c τ' => Q (320 * (n + edgeCount G + 1) + c) τ'.out) τ) :
    WP w (tailG t a k) (fun c τ' => Q c τ'.out) σ := by
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq]
  unfold tailG
  refine sortEdges_runs w t a n (vals es) (Parse.vals_lt es) _ Q σ hQ
    ⟨h0, by rw [h1, hlen], h4, ha, by rw [hpi, length_permWords],
      fun x hx => lt_of_mem_permWords (by rwa [hpi] at hx), hl11, hl80,
      by rw [hlen]; omega, by rw [hlen]; exact hw⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃, i₃, e₃⟩ => ?_
  have hL3 : (τ₃.arr (a + 11)).length = 2 * edgeCount G := by
    rw [a₃, length_flat, length_canonPairs, hlen]
  have a₃4 : τ₃.arr (a + 4) = permWords π := by rw [e₃.arr _ (by omega), hpi]
  have hLG : τ₃.arr (a + 11) ++ [n] = edgeWords (π • G) := by
    rw [a₃, hpi, flat_canonPairs hes π]
  have v₃ : ∀ x, x < t + 120 ∨ t + 180 ≤ x → τ₃.var x = σ.var x := fun x hx =>
    e₃.var x (by simp only [win]; omega)
  have g₃ := e₃.grows i₃ (fun B hB => by simp at hB; omega) le_rfl
  rw [wp_seq]
  refine (outCanon_wp t a n τ₃ (by rw [v₃ _ (by omega), h0]) (by rw [v₃ _ (by omega), h4])
    (by rw [hL3, v₃ _ (by omega), h1]) (by rw [a₃4, length_permWords])
    (by rw [v₃ _ (by omega), h1]; omega)).mono
    fun c₄ τ₄ ⟨hc₄, hout, hinp, hvar, harr, hlive, htape, hhead⟩ => ?_
  have hu₄ : τ₄.used = τ₃.used := by simp only [HState.used, harr, hlive]
  refine (hk τ₄ (by rw [harr]; exact hLG) (by rw [harr]; exact hL3)
    (by rw [hout, e₃.out, ← hLG, a₃4]; simp) (by rw [hinp, i₃])
    (fun x hx => by
      simp only [win] at hx
      rw [hvar x (by simp only [win]; omega), v₃ x (by omega)])
    (fun B h1 h2 => by rw [harr, e₃.arr B (by omega)])
    (fun S u hB => by
      have B₃ := hB.grow g₃
      exact ⟨fun B hB' => by rw [hlive, harr]; exact B₃.fresh B hB',
        by rw [hu₄]; have := B₃.used; omega,
        by rw [htape]; exact B₃.tape, by rw [hhead]; exact B₃.head⟩)).mono
    fun c τ' h => hQ _ _ _ ?_ h
  rw [v₃ _ (by omega), h1] at hc₄
  beta_reduce
  rw [hlen]
  omega

/-- The state after the driver on the first graph `G`, when the branch `br` was taken and `πG`
is the numbering: the data that the run on the second graph uses. -/
structure GDone (Sec : LinearV2.SecondSide) (C : Relations.GraphCanonizer)
    (Log : Driver.LogPred) (w tG aG n : ℕ) (G : Graph n) (br : LinearV2.Branch)
    (πG : Equiv.Perm (Fin n)) (u : ℕ) (σ : HState) : Prop where
  /-- The numbering is admissible for the new algorithm. -/
  rel : LinearV2.algRel Linear.kernelSide Sec C G πG
  /-- The branch taken. -/
  branch_eq : LinearV2.branch Linear.kernelSide Sec G = br
  /-- The order. -/
  var_n : σ.var tG = n
  /-- Twice the edge count. -/
  var_m2 : σ.var (tG + 1) = 2 * edgeCount G
  /-- The check log of the shortcut stage. -/
  log10 : σ.arr (aG + 10) = cellLog G
  /-- The words of the numbering. -/
  pi : σ.arr (aG + 4) = permWords πG
  /-- The canonical edge words. -/
  L : σ.arr (aG + 11) ++ [n] = edgeWords (πG • G)
  /-- The length of the canonical edge words. -/
  lenL : (σ.arr (aG + 11)).length = 2 * edgeCount G
  /-- The output of the canonical part. -/
  out : σ.out = edgeWords (πG • G) ++ permWords πG
  /-- On the kernel branch, the number of ambiguous kernel vertices. -/
  ambig : br = .kernel → σ.var (tG + 200 + 1500) = Kernel.numAmbiguous (Linear.work G) (ℓ n)
  /-- On the branches of the second procedure, its recorded data. -/
  log : br = .second ∨ br = .whole → Log w (tG + 4000) (aG + 3000) n (Linear.work G) σ
  /-- The frame: the block of the first graph and the cells used. -/
  base : Driver.Base (fun B => B < aG + 10000) u σ

variable {R : Driver.Procs} {Log : Driver.LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u}

/-- **The driver on the first graph**: the shortcut stage; by the discreteness bit either the
numbering by colour, or the working graph and the labelling phase; then the canonical edge list
and the output, and the continuation of the branch taken. -/
def phaseG (fmt : Format) (R : Driver.Procs) (W : Program) (t a : ℕ)
    (k : LinearV2.Branch → Stmt) : Stmt :=
  shortG fmt t a <| .ite (t + 9) (shortNum t a (tailG t a (k .shortcut)))
    (Driver.workRows t a (labelG R W t a fun br => tailG t a (k br)))

set_option maxRecDepth 20000 in
/-- **The driver on the first graph.** From the start state, `k br` starts in a state described
by `GDone` for the branch `br` taken, after at most `labelCost + 2600 (n + m + 1)` operations. -/
theorem phaseG_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {tG aG n : ℕ} {G : Graph n} {x : List ℕ} (hx : Presents fmt n G x)
    (y : List ℕ) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (hcap : 4 * (n + 2) ^ e₀ + 8192 * (n * n + n + 1) < 2 ^ w)
    (k : LinearV2.Branch → Stmt) (Q : ℕ → List ℕ → Prop) (hQ : CostAntitone Q)
    (hk : ∀ br τ πG, τ.inp = y →
      GDone Sec (hW.canonizerAt w) Log w tG aG n G br πG
        (2 * (n + 2) ^ e₀ + 16 * (n * n + n + 1)) τ →
      WP w (k br) (fun c τ' => Q (LinearV2.labelCost Linear.kernelSide Sec K A' j G +
        2600 * (n + edgeCount G + 1) + c) τ'.out) τ) :
    WP w (phaseG fmt R W tG aG k) (fun c τ' => Q c τ'.out) (HState.start (x ++ y)) := by
  have hmn := two_mul_edgeCount_add_le G
  have hwl : 4096 * (n + edgeCount G + 1) < 2 ^ w := by omega
  have hlc := LinearV2.linear_le_labelCost Linear.kernelSide Sec K A' j G
  unfold phaseG
  -- 1. the shortcut stage
  refine shortG_runs fmt tG aG hx y _ Q _ hQ ⟨by simp, fun B _ _ => by simp, by simp; omega,
    by omega⟩ (fun h => h.elim) fun _ τ₁ ⟨es, hes, hS₁, g₁⟩ => ?_
  have B₁ : Driver.Base (fun B => B = aG ∨ (aG + 1 ≤ B ∧ B ≤ aG + 3) ∨
      (aG + 7 ≤ B ∧ B ≤ aG + 10) ∨ (aG + 20 ≤ B ∧ B < aG + 80)) (8 * (n * n + n + 1)) τ₁ :=
    (Driver.Base.start y).grow' g₁ (fun B h => h.resolve_left id) (by omega)
  have hu₁ := B₁.used
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq]
  have r₁ := hS₁.rows
  have hQ₁ : CostAntitone fun c o => Q (2100 * (n + edgeCount G + 1) + (c + 1)) o :=
    fun c c' o h hq => hQ _ _ _ (by omega) hq
  rw [wp_ite]
  by_cases hsc : LinearV2.Shortcut G
  · -- 2. the shortcut succeeds: the numbering by colour
    have hb : τ₁.var (tG + 9) ≠ 0 := by
      rw [hS₁.bit, (discBit_eq_one_iff G).2 hsc]; omega
    simp only [hb, ↓reduceIte]
    refine shortNum_runs tG aG hsc _ _ τ₁ hQ₁
      ⟨r₁.var_n, r₁.var_one, hS₁.col2, B₁.not_live (by omega), by omega, by omega⟩
      (fun h => h.elim) fun _ τ₂ ⟨a₂4, i₂, e₂⟩ => ?_
    have g₂ := e₂.grows i₂ (fun B hB => by simp at hB; exact hB) le_rfl
    have B₂ := B₁.grow g₂
    have hu₂ := B₂.used
    refine tailG_wp hes (LinearV2.shortcutLabel G) (k := k .shortcut) (hQ₁.shift _)
      (by rw [e₂.var _ (by simp [win]), r₁.var_n])
      (by rw [e₂.var _ (by simp [win]), r₁.var_m2, hlen])
      (by rw [e₂.var _ (by simp [win]), r₁.var_one]) (by rw [e₂.arr _ (by omega), hS₁.edges])
      a₂4
      (B₂.not_live (by omega)) (fun i h1 h2 => B₂.not_live (by omega)) (by omega) hwl
      fun τ₃ hL hlenL hout hinp hv ha hBase => ?_
    have B₃ := hBase _ _ B₂
    have hu₃ := B₃.used
    refine (hk .shortcut τ₃ (LinearV2.shortcutLabel G) (by rw [hinp, i₂, g₁.inp]; rfl)
      { rel := Or.inl ⟨hsc, rfl⟩
        branch_eq := (LinearV2.branch_eq_shortcut_iff Linear.kernelSide Sec G).2 hsc
        var_n := by rw [hv _ (by simp [win]), e₂.var _ (by simp [win]), r₁.var_n]
        var_m2 := by rw [hv _ (by simp [win]), e₂.var _ (by simp [win]), r₁.var_m2, hlen]
        log10 := by rw [ha _ (by omega) (by omega), e₂.arr _ (by omega), hS₁.log]
        pi := by rw [ha _ (by omega) (by omega), a₂4]
        L := hL
        lenL := hlenL
        out := by rw [hout, e₂.out, g₁.out]; simp
        ambig := fun h => by cases h
        log := fun h => by rcases h with h | h <;> cases h
        base := B₃.mono (fun B hB => by omega) (by omega) }).mono
      fun c τ' h => hQ _ _ _ ?_ h
    beta_reduce
    omega
  · -- 3. the shortcut fails: the working graph and the labelling phase
    have hb : τ₁.var (tG + 9) = 0 := by rw [hS₁.bit, (discBit_eq_zero_iff G).2 hsc]
    simp only [hb, ↓reduceIte]
    refine Driver.workRows_runs tG aG hes _ _ τ₁ hQ₁
      ⟨r₁.var_n, by rw [r₁.var_m2, length_vals], hS₁.edges,
        fun B h1 h2 => hS₁.dead B (by omega) h2, by omega⟩ (fun h => h.elim)
      fun _ τ₂ ⟨hrows, h4, g₂⟩ => ?_
    have B₂ := B₁.grow g₂
    have hu₂ := B₂.used
    have hF : Driver.Fronted tG aG n G τ₂ :=
      { var_n := by rw [g₂.var _ (by simp [win]), r₁.var_n]
        var_m2 := by rw [g₂.var _ (by simp [win]), r₁.var_m2, hlen]
        one := h4
        edges := ⟨es, hes, by rw [g₂.arr _ (by omega), hS₁.edges]⟩
        rows := hrows }
    refine labelG_wp hW hR hA hfb hsc hκ hκW (by omega) (by omega) (fun B h => by omega) _ _
      (hQ₁.shift _) hF B₂ fun br τ₃ hbr L => ?_
    obtain ⟨πG, hπG, hPi⟩ := L.pi
    have g₃ := L.grows
    have B₃ := B₂.grow g₃
    have hu₃ := B₃.used
    have v₃ : ∀ x, x < tG + 60 → τ₃.var x = τ₂.var x := fun x hx => g₃.var x (by omega)
    refine tailG_wp hes πG (k := k br) ((hQ₁.shift _).shift _)
      (by rw [v₃ _ (by omega), hF.var_n]) (by rw [v₃ _ (by omega), hF.var_m2])
      (by rw [v₃ _ (by omega), hF.one]) (by rw [g₃.arr _ (by omega), g₂.arr _ (by omega),
        hS₁.edges]) hPi
      (B₃.not_live (by omega)) (fun i h1 h2 => B₃.not_live (by omega)) (by omega) hwl
      fun τ₄ hL hlenL hout hinp hv ha hBase => ?_
    have B₄ := hBase _ _ B₃
    have hu₄ := B₄.used
    refine (hk br τ₄ πG (by rw [hinp, g₃.inp, g₂.inp, g₁.inp]; rfl)
      { rel := Or.inr ⟨hsc, hπG⟩
        branch_eq := hbr
        var_n := by rw [hv _ (by simp [win]), v₃ _ (by omega), hF.var_n]
        var_m2 := by rw [hv _ (by simp [win]), v₃ _ (by omega), hF.var_m2]
        log10 := by
          rw [ha _ (by omega) (by omega), g₃.arr _ (by omega), g₂.arr _ (by omega), hS₁.log]
        pi := by rw [ha _ (by omega) (by omega), hPi]
        L := hL
        lenL := hlenL
        out := by rw [hout, g₃.out, g₂.out, g₁.out]; simp
        ambig := fun h => by rw [hv _ (by simp only [win]; omega)]; exact L.ambig h
        log := fun h => hR.log_congr _ _ _ _ _ τ₃ τ₄
          (L.log (by rcases h with h | h <;> rw [h] <;> simp))
          (fun x h1 h2 => hv x (by simp only [win]; omega))
          (fun B h1 h2 => ha B (by omega) (by omega))
        base := B₄.mono (fun B hB => by omega) (by omega) }).mono
      fun c τ' h => hQ _ _ _ ?_ h
    beta_reduce
    omega

end PhaseG

end GraphLinear.DriverV2
