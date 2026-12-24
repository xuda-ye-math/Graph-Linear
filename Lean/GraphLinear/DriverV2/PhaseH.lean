import GraphLinear.DriverV2.PhaseG
import GraphLinear.DriverV2.LabelH

/-!
# The driver of the new algorithm on the second graph

`phaseH` is the run on the second graph `H` after the run on `G` (`linear def::algorithm`, the
comparison): the shortcut stage with the cutoff at the edge count of `G` and the check of the
check logs; then the branch taken on `G`, in the comparison mode (the numbering by colour, or the
working graph and the labelling phase `labelH`); then the canonical edge list of `H` in its
numbering, its comparison with the list of `G` and the decision (`tailH`). The branch of `G` is
chosen in the program text: `phaseH` is a function of the branch.

`phaseH_wp`: the run writes a decision `d` with `Pilot.Decision G H d`, after at most
`LinearV2.labelCost K A' j G + 2800 (n + m + 1)` operations, a bound in terms of the first graph
only. Every rejection on the way refutes isomorphism: different edge counts or check logs, the
tests of the kernel procedure, the condition of the comparison mode of the second procedure, or
different canonical edge lists.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

section PhaseH

variable {w : ℕ} {Sec : LinearV2.SecondSide}

/-- The end of the run on the second graph: its canonical edge list and the decision. -/
def tailH (aG t a : ℕ) : Stmt := sortEdges t a (Pilot.decide aG t a)

/-- **The canonical edge list of the second graph and the decision** (`Pilot.sortEdges`,
`Pilot.decide`), for a numbering `πH` of `H` in `a + 4` and the data of the first graph in
`aG + 4`, `aG + 11`. Cost `340 (n + m + 1)`. -/
theorem tailH_wp {aG t a n : ℕ} {H : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList H es) (πG πH : Equiv.Perm (Fin n)) {σ : HState} (hga : aG + 13 ≤ a)
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 2 * edgeCount H) (h4 : σ.var (t + 4) = 1)
    (ha : σ.arr a = flat (vals es)) (hpi : σ.arr (a + 4) = permWords πH)
    (hpiG : σ.arr (aG + 4) = permWords πG)
    (hLG : (σ.arr (aG + 11)).length = 2 * edgeCount H) (hl11 : a + 11 ∉ σ.live)
    (hl12 : a + 12 ∉ σ.live) (hl80 : ∀ i, 80 ≤ i → i < 100 → a + i ∉ σ.live)
    (hcap : σ.used + 128 * (n + edgeCount H + 1) + n < 2 ^ w)
    (hw : 4096 * (n + edgeCount H + 1) < 2 ^ w) :
    WP w (tailH aG t a) (fun c τ => c ≤ 340 * (n + edgeCount H + 1) ∧
      ∃ LH : List ℕ, LH ++ [n] = edgeWords (πH • H) ∧
        τ.out = σ.out ++ (if σ.arr (aG + 11) = LH then
          1 :: permWords (Compare.witness πG πH) else [0])) σ := by
  have hlen : (vals es).length = edgeCount H := by rw [length_vals, hes.length_eq]
  unfold tailH
  refine sortEdges_runs w t a n (vals es) (Parse.vals_lt es) _
    (fun c o => c ≤ 340 * (n + edgeCount H + 1) ∧ ∃ LH : List ℕ, LH ++ [n] = edgeWords (πH • H) ∧
      o = σ.out ++ (if σ.arr (aG + 11) = LH then 1 :: permWords (Compare.witness πG πH) else [0]))
    σ (fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩)
    ⟨h0, by rw [h1, hlen], h4, ha, by rw [hpi, length_permWords],
      fun x hx => lt_of_mem_permWords (by rwa [hpi] at hx), hl11, hl80,
      by rw [hlen]; omega, by rw [hlen]; exact hw⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃, i₃, e₃⟩ => ?_
  have v₃ : ∀ x, x < t + 120 ∨ t + 180 ≤ x → τ₃.var x = σ.var x := fun x hx =>
    e₃.var x (by simp only [win]; omega)
  have hLH : τ₃.arr (a + 11) ++ [n] = edgeWords (πH • H) := by
    rw [a₃, hpi, flat_canonPairs hes πH]
  have hlen11 : (τ₃.arr (a + 11)).length = 2 * edgeCount H := by
    rw [a₃, length_flat, length_canonPairs, hlen]
  have kG11 : τ₃.arr (aG + 11) = σ.arr (aG + 11) := e₃.arr _ (by omega)
  refine (decide_wp w aG t a n πG πH τ₃ hga (by rw [v₃ _ (by omega), h0])
    (by rw [v₃ _ (by omega), h1, kG11, hLG]) (by rw [v₃ _ (by omega), h4])
    (by rw [hlen11, kG11, hLG]) (by rw [e₃.arr _ (by omega), hpiG])
    (by rw [e₃.arr _ (by omega), hpi]) (by
      rw [e₃.live]; simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨by omega, hl12⟩)
    (by rw [e₃.used, hlen]; omega) (by rw [v₃ _ (by omega), h1]; omega)).mono
    fun c τ' ⟨hc, hout⟩ => ⟨?_, _, hLH, by rw [hout, e₃.out, kG11]⟩
  rw [v₃ _ (by omega), h1] at hc
  beta_reduce
  rw [hlen]
  omega

variable {R : Driver.Procs} {Log : Driver.LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u}

/-- **The driver on the second graph**, for the branch `br` taken on the first graph: the
shortcut stage with the check of the check logs, the branch `br` in the comparison mode, the
canonical edge list and the decision. -/
def phaseH (fmt : Format) (R : Driver.Procs) (W : Program) (tG aG t a : ℕ)
    (br : LinearV2.Branch) : Stmt :=
  shortH fmt tG aG t a <|
    if br = .shortcut then shortNum t a (tailH aG t a)
    else Driver.workRows t a (labelH R W tG aG t a br (tailH aG t a))

set_option maxRecDepth 20000 in
/-- **The driver on the second graph.** From a state described by `GDone`, the run writes a
decision `d` with `Pilot.Decision G H d`, after at most `labelCost + 2800 (n + m + 1)`
operations, a bound in terms of the first graph only. -/
theorem phaseH_wp (hW : WiebkingSpec A₀ j W κW F)
    (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    (fmt : Format) {tG aG tH aH n : ℕ} {G H : Graph n} {y : List ℕ}
    (hy : Presents fmt n H y) (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w)
    (ht : tG + 10000 ≤ tH) (ha : aG + 10000 ≤ aH) {br : LinearV2.Branch}
    {πG : Equiv.Perm (Fin n)} {u : ℕ} {σ : HState}
    (hσ : GDone Sec (hW.canonizerAt w) Log w tG aG n G br πG u σ)
    (hinp : σ.inp = y) (hcap : u + 2 * (n + 2) ^ e₀ + 4096 * (n * n + n + 1) < 2 ^ w) :
    WP w (phaseH fmt R W tG aG tH aH br)
      (fun c τ => c ≤ LinearV2.labelCost Linear.kernelSide Sec K A' j G +
          2800 * (n + edgeCount G + 1) ∧
        ∃ d, Decision G H d ∧ τ.out = σ.out ++ d) σ := by
  set Q : ℕ → List ℕ → Prop := fun c o =>
    c ≤ LinearV2.labelCost Linear.kernelSide Sec K A' j G + 2800 * (n + edgeCount G + 1) ∧
      ∃ d, Decision G H d ∧ o = σ.out ++ d with hQdef
  have hQ : CostAntitone Q := fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩
  have hmn := two_mul_edgeCount_add_le G
  have hwl : 4096 * (n + edgeCount G + 1) < 2 ^ w := by omega
  have hus := hσ.base.used
  have hlc := LinearV2.linear_le_labelCost Linear.kernelSide Sec K A' j G
  unfold phaseH
  -- 1. the shortcut stage on `H`, with the cutoff at `m(G)` and the check of the logs
  refine shortH_runs fmt tG aG tH aH hy [] (edgeCount G) (cellLog G) (by omega) (by omega) _ Q σ
    hQ ⟨by simp [hinp], hσ.var_m2, edgeCount_le_sq G, hσ.log10, length_cellLog G,
      fun B h1 h2 => hσ.base.not_live (by omega), by omega, by omega⟩
    (fun hne => ⟨by beta_reduce; omega, _, decision_reject fun ⟨φ⟩ => by
      rcases hne with h | h
      · exact h (edgeCount_iso φ).symm
      · exact h (cellLog_iso φ).symm, rfl⟩)
    fun hne τ₁ ⟨es, hes, hS₁, g₁⟩ => ?_
  have hmH : edgeCount H = edgeCount G := by by_contra h; exact hne (Or.inl h)
  have hcl : cellLog H = cellLog G := by by_contra h; exact hne (Or.inr h)
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq, hmH]
  have r₁ := hS₁.rows
  have B₀ : Driver.Base (fun B => B < aG + 10000) u (σ.setInp []) :=
    ⟨hσ.base.fresh, hσ.base.used, hσ.base.tape, hσ.base.head⟩
  have B₁ := B₀.grow g₁
  have hu₁ := B₁.used
  have keepV₁ : ∀ x, x < tH → τ₁.var x = σ.var x := fun x hx =>
    g₁.var x (by simp only [win]; omega)
  have keepA₁ : ∀ B, B < aH → τ₁.arr B = σ.arr B := fun B hB => g₁.arr B (by omega)
  have hiff := shortcut_iff_of_cellLog hcl.symm
  by_cases hbr : br = .shortcut
  · -- 2. the first graph took the shortcut: so does `H`
    subst hbr
    have hsc : LinearV2.Shortcut G :=
      (LinearV2.branch_eq_shortcut_iff Linear.kernelSide Sec G).1 hσ.branch_eq
    have hsH : LinearV2.Shortcut H := hiff.2 hsc
    simp only [↓reduceIte]
    refine shortNum_runs tH aH hsH _ _ τ₁ (hQ.shift _)
      ⟨r₁.var_n, r₁.var_one, hS₁.col2, B₁.not_live (by omega), by omega, by omega⟩
      (fun h => h.elim) fun _ τ₂ ⟨a₂4, i₂, e₂⟩ => ?_
    have hu₂ : τ₂.used = τ₁.used + n := e₂.used
    refine (tailH_wp hes πG (LinearV2.shortcutLabel H) (by omega)
      (by rw [e₂.var _ (by simp [win]), r₁.var_n])
      (by rw [e₂.var _ (by simp [win]), r₁.var_m2, length_vals, hes.length_eq])
      (by rw [e₂.var _ (by simp [win]), r₁.var_one]) (by rw [e₂.arr _ (by omega), hS₁.edges])
      a₂4 (by rw [e₂.arr _ (by omega), keepA₁ _ (by omega)]; exact hσ.pi)
      (by rw [e₂.arr _ (by omega), keepA₁ _ (by omega), hσ.lenL, hmH])
      (by rw [e₂.live]; simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
          exact ⟨by omega, B₁.not_live (by omega)⟩)
      (by rw [e₂.live]; simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
          exact ⟨by omega, B₁.not_live (by omega)⟩)
      (fun i h1 h2 => by
        rw [e₂.live]; simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
        exact ⟨by omega, B₁.not_live (by omega)⟩)
      (by rw [hu₂, hmH]; omega) (by rw [hmH]; exact hwl)).mono
      fun c τ' ⟨hc, LH, hLH, hout⟩ => ⟨?_, _, decision_of_algRel Linear.kernelSide Sec _
        hσ.rel (Or.inl ⟨hsH, rfl⟩) (LG := τ₂.arr (aG + 11))
        (by rw [e₂.arr _ (by omega), keepA₁ _ (by omega)]; exact hσ.L) hLH, ?_⟩
    · rw [hmH] at hc
      beta_reduce
      omega
    · rw [hout, e₂.out, g₁.out]
      rfl
  · -- 3. the first graph did not take the shortcut: neither does `H`
    have hsc : ¬ LinearV2.Shortcut G := fun h =>
      hbr (hσ.branch_eq.symm.trans
        ((LinearV2.branch_eq_shortcut_iff Linear.kernelSide Sec G).2 h))
    have hsH : ¬ LinearV2.Shortcut H := fun h => hsc (hiff.1 h)
    simp only [hbr, ↓reduceIte]
    refine Driver.workRows_runs tH aH hes _ _ τ₁ (hQ.shift _)
      ⟨r₁.var_n, by rw [r₁.var_m2, length_vals], hS₁.edges,
        fun B h1 h2 => hS₁.dead B (by omega) h2, by omega⟩ (fun h => h.elim)
      fun _ τ₂ ⟨hrows, h4, g₂⟩ => ?_
    have B₂ := B₁.grow g₂
    have hu₂ := B₂.used
    have hF : Driver.Fronted tH aH n H τ₂ :=
      { var_n := by rw [g₂.var _ (by simp [win]), r₁.var_n]
        var_m2 := by rw [g₂.var _ (by simp [win]), r₁.var_m2, hlen, hmH]
        one := h4
        edges := ⟨es, hes, by rw [g₂.arr _ (by omega), hS₁.edges]⟩
        rows := hrows }
    have keepV₂ : ∀ x, x < tH → τ₂.var x = σ.var x := fun x hx => by
      rw [g₂.var x (by simp only [win]; omega), keepV₁ x hx]
    have keepA₂ : ∀ B, B < aH → τ₂.arr B = σ.arr B := fun B hB => by
      rw [g₂.arr B (by omega), keepA₁ B hB]
    -- the labelling in the comparison mode
    have B₂' : Driver.Base (fun B => B < aH + 4 ∨ (aH + 7 ≤ B ∧ B ≤ aH + 10) ∨
        (aH + 20 ≤ B ∧ B < aH + 80) ∨ B = aH + 13 ∨ (aH + 100 ≤ B ∧ B < aH + 104))
        (u + 13 * (n * n + n + 1)) τ₂ := B₂.mono (fun B h => by omega) (by omega)
    obtain ⟨D, hD, hRun⟩ := labelH_runs (w := w) (H := H) (u := u + 13 * (n * n + n + 1)) hW hR
      hA hfb hκ hκW (by omega) (by omega) (fun B h => h) ht ha hmH hsc br hσ.branch_eq
    refine hRun _ _ τ₂ ((hQ.shift _).shift _)
      ⟨hF, B₂', fun h => (keepV₂ _ (by omega)).trans (hσ.ambig h),
        fun h => hR.log_congr _ _ _ _ _ σ τ₂ (hσ.log (by
          rcases br with _ | _ | _ | _
          · exact absurd rfl hbr
          · exact absurd rfl h
          · exact Or.inl rfl
          · exact Or.inr rfl)) (fun x _ _ => keepV₂ x (by omega))
          (fun B _ _ => keepA₂ B (by omega))⟩
      (fun hd => ⟨by beta_reduce; omega, _, decision_reject (hD hd),
        by rw [g₂.out, g₁.out]; rfl⟩)
      fun hnd τ₃ ⟨⟨πH, hπH, hPiH⟩, g₃⟩ => ?_
    have B₃ := B₂'.grow g₃
    have hu₃ := B₃.used
    have v₃ : ∀ x, x < tH + 60 → τ₃.var x = τ₂.var x := fun x hx => g₃.var x (by omega)
    have keepA₃ : ∀ B, B < aH → τ₃.arr B = σ.arr B := fun B hB => by
      rw [g₃.arr B (by omega), keepA₂ B hB]
    refine (tailH_wp hes πG πH (by omega) (by rw [v₃ _ (by omega), hF.var_n])
      (by rw [v₃ _ (by omega), hF.var_m2, hmH]) (by rw [v₃ _ (by omega), hF.one])
      (by rw [g₃.arr _ (by omega), g₂.arr _ (by omega), hS₁.edges]) hPiH
      (by rw [keepA₃ _ (by omega)]; exact hσ.pi)
      (by rw [keepA₃ _ (by omega), hσ.lenL, hmH]) (B₃.not_live (by omega))
      (B₃.not_live (by omega)) (fun i h1 h2 => B₃.not_live (by omega))
      (by rw [hmH]; omega) (by rw [hmH]; exact hwl)).mono
      fun c τ' ⟨hc, LH, hLH, hout⟩ => ⟨?_, _, decision_of_algRel Linear.kernelSide Sec _
        hσ.rel (Or.inr ⟨hsH, hπH⟩) (LG := τ₃.arr (aG + 11))
        (by rw [keepA₃ _ (by omega)]; exact hσ.L) hLH, ?_⟩
    · rw [hmH] at hc
      beta_reduce
      omega
    · rw [hout, g₃.out, g₂.out, g₁.out]
      rfl

end PhaseH

end GraphLinear.DriverV2
