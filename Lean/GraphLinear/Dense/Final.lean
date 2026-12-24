import GraphLinear.Dense.Glue
import GraphLinear.Dense.Steps

/-!
# The part of the dense branch after the propagation steps

`finalPart_wp`: from the contracts of the final naming, the components, the check of the
histogram and the completion, the part of the branch after the `b` steps ends with `ok = 0`
exactly when the run differs from the compared data in the last size or in the histogram, and
otherwise with the labelling array of an admissible output of the residual completion and the
compared data of the run. Its cost is charged to the compared data.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

variable {w M t a v d vref dref : ℕ}

/-! ### Helpers -/

/-- `b n ≤ n + 1`. -/
theorem b_le_succ (n : ℕ) : b n ≤ n + 1 :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

theorem length_vals {n : ℕ} (es : List (Fin n × Fin n)) :
    (Incidence.vals es).length = es.length := by
  simp [Incidence.vals]

theorem le_refCostK {n K : ℕ} {Fc : ℕ → ℕ} {R : RefData} {m x : ℕ}
    (h : x ≤ K * (n * ℓ n + m + b n + 1)) : x ≤ refCostK K Fc R n m :=
  h.trans (Nat.le_add_right _ _)

theorem refCostK_of_flag {n K : ℕ} {Fc : ℕ → ℕ} {R : RefData} {m : ℕ} (hfl : R.flag = true) :
    refCostK K Fc R n m = K * (n * ℓ n + m + b n + 1) +
      (700 * (∑ k ∈ range (b n), R.size k + R.size (b n)) +
        ∑ i ∈ range (n + 1), R.hist i * Fc i) := by
  simp [refCostK, hfl, sum_range_succ]

/-- When both selections succeed and the sizes of the active sets agree before the `b` steps,
the run differs from the compared data exactly in the last size or in the histogram. -/
theorem differ_iff_of_agree {n : ℕ} {X : Graph n} {R : RefData} {c : Fin n → ℕ}
    (hsel : selection X = some c) (hfl : R.flag = true)
    (hag : ∀ k < b n, #(Sset X c k) = R.size k) :
    Differ X R ↔ #(Sset X c (b n)) ≠ R.size (b n) ∨
      ∃ i ≤ n, (Residual.histogram X (residualInput X c)).count i ≠ R.hist i := by
  constructor
  · rintro (h | ⟨c', hc', h⟩)
    · exact absurd (by rw [hsel, hfl]; rfl) h
    · obtain rfl : c = c' := Option.some.inj (hsel.symm.trans hc')
      rcases h with ⟨k, hk, hne⟩ | h
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact absurd (hag k hlt) hne
        · exact Or.inl hne
      · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr ⟨c, hsel, Or.inl ⟨b n, le_rfl, h⟩⟩
    · exact Or.inr ⟨c, hsel, Or.inr h⟩

/-! ### The part after the steps -/

/-- **The part after the steps.** With both selections successful and the sizes of the active
sets before the `b` steps in agreement, the last size is stored and checked, then the final
naming, the components, the check of the histogram and the completion run; the part ends with
`ok = 0` exactly when the run differs from the compared data, and it costs at most
`2200 (n + m + 1)`, `100` times the compared last size and the cost of the compared
components. -/
theorem finalPart_wp {Pr : Procs} (hC : Contracts Pr) {n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} {R : RefData} {c : Fin n → ℕ} {σ : HState}
    (hL : LocalSpec w n C Fl M loc) (hes : IsEdgeList X es)
    (hsel : selection X = some c) (hfl : R.flag = true)
    (hE : Env w M t a v d n (Incidence.vals es) σ) (hM : RefMode v d vref dref X R σ)
    (hP : PropAt v d X c (b n) σ)
    (hlog : ∀ k < b n, (σ.arr (d + 7))[k]? = some #(Sset X c k))
    (hag : ∀ k < b n, #(Sset X c k) = R.size k) :
    WP w (Pr.finalPart loc t a v d dref) (fun cost τ =>
      cost ≤ 2200 * (n + es.length + 1) + 100 * R.size (b n) +
        ∑ i ∈ range (n + 1), R.hist i * compCost Fl i ∧
      Fr 5 True v d σ τ ∧ (Differ X R → τ.var (v + 5) = 0) ∧
      (¬ Differ X R → τ.var (v + 5) = 1 ∧
        (∃ π : Equiv.Perm (Fin n),
          Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X (residualInput X c) π ∧
            τ.arr (d + 9) = permWords π) ∧
        (∀ k ≤ b n, (τ.arr (d + 7))[k]? = some #(Sset X c k)) ∧
        τ.arr (d + 8) =
          tab (n + 1) fun i => (Residual.histogram X (residualInput X c)).count i)) σ := by
  have hc : ∀ x, c x < n := selection_lt hsel
  have h1w : 1 < 2 ^ w := by have := hE.cap; omega
  have hD := differ_iff_of_agree hsel hfl hag
  have hna := hP.na
  have hk8 := hP.step
  have hlen7 := hE.lenLog
  rw [Procs.finalPart, wp_seq, wp_store]
  refine ⟨by rw [hk8, hlen7]; omega, ?_⟩
  set σ₁ := σ.setArr (d + 7) ((σ.arr (d + 7)).set (σ.var (v + 8)) (σ.var (v + 7))) with hσ₁
  have hlog₁ : ∀ k ≤ b n, (σ₁.arr (d + 7))[k]? = some #(Sset X c k) := by
    intro k hk
    simp only [hσ₁, HState.setArr_arr, ↓reduceIte, hk8, hna]
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · rw [List.getElem?_set_ne (by omega)]
      exact hlog k h
    · rw [List.getElem?_set_self (by rw [hlen7]; omega)]
  have hread : (σ₁.arr (dref + 7))[σ₁.var (v + 8)]? = some (R.size (b n)) := by
    have hv : σ₁.var (v + 8) = b n := hk8
    rw [hv]
    rcases hM.sizeRef hsel hfl with ⟨rfl, hR⟩ | ⟨hsep, hR⟩
    · rw [hlog₁ _ le_rfl, hR]
    · have ha : σ₁.arr (dref + 7) = σ.arr (dref + 7) := by
        simp only [hσ₁, HState.setArr_arr, show dref + 7 ≠ d + 7 by omega, ↓reduceIte]
      rw [ha]
      exact hR _ le_rfl
  rw [wp_seq]
  refine chkSize_wp h1w hread ?_
  set σ₂ := (σ₁.setVar (v + 14) (R.size (b n))).setVar (v + 5)
    (if R.size (b n) = σ₁.var (v + 7) then 1 else 0) with hσ₂
  have he₂ : Ext (fun z => z = v + 14 ∨ z = v + 5) (· = d + 7) [] 0 σ σ₂ :=
    ext_log σ _ _ (by simp) _ _ _ _
  have hf₂ : Fr 5 True v d σ σ₂ :=
    Fr.of_ext he₂ (by rintro x (rfl | rfl) <;> simp only [win] <;> omega)
      (by rintro B rfl; exact ⟨by omega, by omega, Or.inl trivial⟩) rfl
      (fun B => by
        simp only [hσ₂, hσ₁, HState.setVar_arr, HState.setArr_arr]
        split_ifs with e
        · rw [e]; simp
        · rfl)
  have hv5 : σ₂.var (v + 5) = if R.size (b n) = #(Sset X c (b n)) then 1 else 0 := by
    simp [hσ₂, hσ₁, hna]
  by_cases hsz : R.size (b n) = #(Sset X c (b n))
  · have hv5' : σ₂.var (v + 5) = 1 := by rw [hv5]; simp [hsz]
    refine wp_ite_of_ne (by rw [hv5']; exact one_ne_zero) ?_
    have hE₂ := hE.of_fr hf₂ (by omega)
    have hP₂ : PropAt v d X c (b n) σ₂ :=
      hP.of_ext he₂ (fun i h1 h2 => by frame_tac) (fun i h1 h2 => by frame_tac)
    rw [wp_seq]
    refine (hC.finalStage w M t a v d n X _ c _ hc hE₂ hP₂).mono fun c₃ σ₃ ⟨hc₃, hN₃, hf₃⟩ => ?_
    have hE₃ := hE₂.of_fr hf₃ (by omega)
    rw [wp_seq]
    refine (hC.compStage w M t a v d n X es _ _ hes (names_nodup X c)
      (coloursIn_residualInput X c) hE₃ hN₃).mono
      fun c₄ σ₄ ⟨hc₄, hC₄, hf₄⟩ => ?_
    have hE₄ := hE₃.of_fr hf₄ (by omega)
    have hM₄ : RefMode v d vref dref X R σ₄ := ((hM.of_fr hf₂).of_fr hf₃).of_fr hf₄
    have hh₄ := hM₄.hist hsel hfl hC₄
    rw [wp_seq]
    refine (chkHist_spec w t v d dref n _ hE₄.rows.var_n hE₄.rows.var_one hE₄.sep.1 hE₄.lenHist
      (by rw [hh₄]; simp) (by have := hE₄.cap; omega)).mono
      fun c₅ σ₅ ⟨hc₅, hv₅, hi₅, he₅⟩ => ?_
    have hf₅ : Fr 5 False v d σ₄ σ₅ :=
      Fr.of_ext he₅ (by rintro x (rfl | hx) <;> simp only [win] at * <;> omega)
        (fun B hB => hB.elim) hi₅ (fun B => by rw [he₅.arr B not_false])
    have hE₅ := hE₄.of_fr hf₅ (by omega)
    have hC₅ : Comps v d X (residualInput X c) σ₅ :=
      hC₄.of_ext he₅ (fun i h1 h2 => by frame_tac) (fun i _ => not_false)
    rw [hC₄.hist, hh₄] at hv₅
    have hfr₅ : Fr 5 True v d σ σ₅ :=
      ((hf₂.trans (hf₃.mono (by omega) (fun h => h.elim))).trans
        (hf₄.mono (by omega) (fun h => h.elim))).trans (hf₅.mono le_rfl (fun h => h.elim))
    by_cases hh : ∀ i ≤ n, (Residual.histogram X (residualInput X c)).count i = R.hist i
    · have ht : (tab (n + 1) fun i => (Residual.histogram X (residualInput X c)).count i) =
          tab (n + 1) R.hist := tab_congr fun i hi => hh i (by omega)
      have hv₅' : σ₅.var (v + 5) = 1 := by rw [hv₅, ht]; simp
      refine wp_ite_of_ne (by rw [hv₅']; exact one_ne_zero) ?_
      refine (hC.complete w M t a v d n X es C Fl loc _ _ hL hes (names_nodup X c) hE₅ hC₅).mono
        fun c₆ σ₆ ⟨hc₆, hπ, hh₆, hf₆⟩ => ?_
      have hD' : ¬ Differ X R := fun h =>
        (hD.1 h).elim (fun h1 => h1 hsz.symm) (fun ⟨i, hi, hne⟩ => hne (hh i hi))
      have e1 : Residual.componentCost (compCost Fl) X (residualInput X c) =
          ∑ i ∈ range (n + 1), R.hist i * compCost Fl i := by
        rw [componentCost_eq_sum_count]
        exact sum_congr rfl fun i hi => by rw [hh i (by have := mem_range.1 hi; omega)]
      rw [e1] at hc₆
      rw [← hsz] at hc₃
      have hlog₆ : σ₆.arr (d + 7) = σ₁.arr (d + 7) := by
        rw [hf₆.ext.arr _ (by simp), he₅.arr _ not_false, hf₄.ext.arr _ (by simp),
          hf₃.ext.arr _ (by simp)]
        rfl
      refine ⟨by omega, hfr₅.trans (hf₆.mono (by omega) (fun h => h.elim)),
        fun h => absurd h hD', fun _ => ⟨?_, hπ, fun k hk => ?_, ?_⟩⟩
      · rw [hf₆.ext.var _ (by simp only [win]; omega)]
        exact hv₅'
      · rw [hlog₆]
        exact hlog₁ k hk
      · rw [hh₆, he₅.arr _ not_false]
        exact hC₄.hist
    · have ht : (tab (n + 1) fun i => (Residual.histogram X (residualInput X c)).count i) ≠
          tab (n + 1) R.hist := fun e => hh fun i hi => by
        have h := congrArg (fun l : List ℕ => l[i]?.getD 0) e
        simpa only [getD_tab _ (show i < n + 1 by omega)] using h
      have hv₅' : σ₅.var (v + 5) = 0 := by rw [hv₅]; simp [ht]
      refine wp_ite_of_eq hv₅' ?_
      rw [wp_skip]
      have hex : ∃ i ≤ n, (Residual.histogram X (residualInput X c)).count i ≠ R.hist i := by
        by_contra h'
        exact hh fun i hi => by
          by_contra h''
          exact h' ⟨i, hi, h''⟩
      rw [← hsz] at hc₃
      exact ⟨by omega, hfr₅, fun _ => hv₅', fun h => absurd (hD.2 (Or.inr hex)) h⟩
  · have hv5' : σ₂.var (v + 5) = 0 := by rw [hv5]; simp [hsz]
    refine wp_ite_of_eq hv5' ?_
    rw [wp_skip]
    exact ⟨by omega, hf₂, fun _ => hv5', fun h => absurd (hD.2 (Or.inl (Ne.symm hsz))) h⟩

end GraphLinear.Dense
