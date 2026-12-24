import GraphLinear.KernelMachine.ColPasses

/-!
# The kernel procedure on the machine: the arrays given by the stage of the colours

* `outP`: at every kernel vertex `v` (branch flag `br v ≠ 0`) its rank `ch v` (array `1016`), the
  flag of a rank with at least two vertices (array `1017`), the position `np (ch v)` (array
  `1018`), and the number of flagged vertices in `1800` (`out_wp`);
* `fill19P`: every named vertex at its position in the array `1019` (`fill19_wp`): the array
  becomes the list `L` of the named vertices when every named vertex is the entry of `L` at its
  position;
* `fill20P`: the flagged vertices in increasing order, pushed onto the array `1020`
  (`fill20_wp`).
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine

variable {w : ℕ}

/-! ### The ranks, the flags and the positions -/

/-- **The pass of the ranks, the flags and the positions.** -/
def outP (t a : ℕ) : Stmt :=
  .seq (.const (t + 1800) 0) <|
  forLoop (t + 1840) t (t + 1841) (t + 4) <|
    .seq (.load (t + 1842) (a + 1001) (t + 1840)) <|
    .ite (t + 1842)
      (.seq (.load (t + 1843) (a + 1108) (t + 1840)) <|
       .seq (.store (a + 1016) (t + 1840) (t + 1843)) <|
       .seq (.load (t + 1844) (a + 1109) (t + 1843)) <|
       .seq (.alu .lt (t + 1845) (t + 4) (t + 1844)) <|
       .seq (.store (a + 1017) (t + 1840) (t + 1845)) <|
       .seq (.alu .add (t + 1800) (t + 1800) (t + 1845)) <|
       .seq (.load (t + 1846) (a + 1110) (t + 1843)) (.store (a + 1018) (t + 1840) (t + 1846)))
      .skip

/-- The value of the flag of a vertex. -/
def flagOf (cnt ch : ℕ → ℕ) (v : ℕ) : ℕ := if 1 < cnt (ch v) then 1 else 0

/-- The number of flagged vertices among the first `k`. -/
def numF (br cnt ch : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun v => br v ≠ 0 ∧ 1 < cnt (ch v)).card

theorem numF_succ (br cnt ch : ℕ → ℕ) (k : ℕ) :
    numF br cnt ch (k + 1) = numF br cnt ch k + if br k ≠ 0 ∧ 1 < cnt (ch k) then 1 else 0 := by
  simp only [numF, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem numF_le (br cnt ch : ℕ → ℕ) (k : ℕ) : numF br cnt ch k ≤ k :=
  (Finset.card_filter_le _ _).trans (Finset.card_range k).le

/-- The state of the pass after `k` vertices. -/
structure OutAt (t a n : ℕ) (br ch cnt np : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  var_u : ρ.var (t + 1800) = numF br cnt ch k
  arr_br : ρ.arr (a + 1001) = tab n br
  arr_ch : ρ.arr (a + 1108) = tab n ch
  arr_cnt : ρ.arr (a + 1109) = tab n cnt
  arr_np : ρ.arr (a + 1110) = tab n np
  arr_c : ρ.arr (a + 1016) = tab n fun v => if v < k ∧ br v ≠ 0 then ch v else 0
  arr_f : ρ.arr (a + 1017) = tab n fun v => if v < k ∧ br v ≠ 0 then flagOf cnt ch v else 0
  arr_p : ρ.arr (a + 1018) = tab n fun v => if v < k ∧ br v ≠ 0 then np (ch v) else 0

theorem OutAt.setVar {t a n : ℕ} {br ch cnt np : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : OutAt t a n br ch cnt np k ρ) {x : ℕ} (hx : x = t + 1840 ∨ x = t + 1841) (v : ℕ) :
    OutAt t a n br ch cnt np k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
    by simp [h7], by simp [h8], by simp [h9], by simp [h10]⟩

theorem outP_assigns {t a x : ℕ} (h : (outP t a).Assigns x) :
    x = t + 1800 ∨ t + 1840 ≤ x ∧ x ≤ t + 1846 := by
  simp only [outP, forLoop, Stmt.Assigns, false_or, or_false] at h
  omega

theorem outP_writes {t a B : ℕ} (h : (outP t a).Writes B) :
    B = a + 1016 ∨ B = a + 1017 ∨ B = a + 1018 := by
  simp only [outP, forLoop, Stmt.Writes, false_or, or_false] at h
  omega

theorem tab_step {n k : ℕ} {f : ℕ → ℕ} (P : ℕ → Prop) [DecidablePred P] (hk : k < n)
    (hP : P k) :
    tab n (Function.update (fun v => if v < k ∧ P v then f v else 0) k (f k)) =
      tab n fun v => if v < k + 1 ∧ P v then f v else 0 := by
  refine tab_congr fun v _ => ?_
  by_cases hv : v = k
  · subst hv
    simp [hP]
  · rw [Function.update_of_ne hv]
    simp only [show v < k + 1 ↔ v < k by omega]

theorem tab_skip {n k : ℕ} {f : ℕ → ℕ} (P : ℕ → Prop) [DecidablePred P] (hP : ¬ P k) :
    (tab n fun v => if v < k ∧ P v then f v else 0) =
      tab n fun v => if v < k + 1 ∧ P v then f v else 0 := by
  refine tab_congr fun v _ => ?_
  by_cases hv : v = k
  · subst hv
    simp [hP]
  · simp only [show v < k + 1 ↔ v < k by omega]

/-- **The pass of the ranks, the flags and the positions.** -/
theorem out_wp {t a n : ℕ} {br ch cnt np : ℕ → ℕ} {ρ : HState} (h0 : ρ.var t = n)
    (hone : ρ.var (t + 4) = 1) (hbr : ρ.arr (a + 1001) = tab n br)
    (hch : ρ.arr (a + 1108) = tab n ch) (hcnt : ρ.arr (a + 1109) = tab n cnt)
    (hnp : ρ.arr (a + 1110) = tab n np) (hc : ρ.arr (a + 1016) = tab n fun _ => 0)
    (hf : ρ.arr (a + 1017) = tab n fun _ => 0) (hp : ρ.arr (a + 1018) = tab n fun _ => 0)
    (hchn : ∀ v < n, br v ≠ 0 → ch v < n) (hw : n + 1 < 2 ^ w) :
    WP w (outP t a) (fun c ρ' => c ≤ 14 * n + 4 ∧ OutAt t a n br ch cnt np n ρ') ρ := by
  wp_simp [outP]
  refine forLoop_wp_const n (fun k ρ => OutAt t a n br ch cnt np k ρ) 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [h0]) (by simp [hone]) (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨by simp [h0], by simp [hone], by simp [numF], by simp [hbr], by simp [hch], by simp [hcnt],
      by simp [hnp], by simp [hc], by simp [hf], by simp [hp]⟩
    (fun k ρ hk hP hi _ _ => ?_) fun c ρ hc hP _ _ _ _ => ⟨by omega, hP⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  have ebr : (tab n br)[k]?.getD 0 = br k := getD_tab _ hk
  have hle := numF_le br cnt ch k
  by_cases hb : br k = 0
  · wp_simp [hi, h4, ebr, hb, length_tab]
    refine ⟨hk, by omega, ⟨by simp [h1], by simp [h2], by simp [h3, numF_succ, hb],
      by simp [h4], by simp [h5], by simp [h6], by simp [h7], ?_, ?_, ?_⟩⟩
    · simp only [HState.setVar_arr, h8]
      exact tab_skip (fun v => br v ≠ 0) (by simp [hb])
    · simp only [HState.setVar_arr, h9]
      exact tab_skip (fun v => br v ≠ 0) (by simp [hb])
    · simp only [HState.setVar_arr, h10]
      exact tab_skip (fun v => br v ≠ 0) (by simp [hb])
  · have hc := hchn k hk hb
    have ech : (tab n ch)[k]?.getD 0 = ch k := getD_tab _ hk
    have ecn : (tab n cnt)[ch k]?.getD 0 = cnt (ch k) := getD_tab _ hc
    have enp : (tab n np)[ch k]?.getD 0 = np (ch k) := getD_tab _ hc
    have hfl : (if 1 < cnt (ch k) then 1 else 0) = flagOf cnt ch k := rfl
    wp_simp [hi, h4, ebr, hb, h5, ech, h8, h6, ecn, h2, h9, h3, h7, enp, h10, length_tab,
      set_tab, hfl]
    and_intros
    all_goals try omega
    · unfold flagOf
      split_ifs <;> omega
    · unfold flagOf
      split_ifs <;> omega
    refine ⟨by simp [h1], by simp [h2], ?_, by simp [h4], by simp [h5], by simp [h6], by simp [h7],
      ?_, ?_, ?_⟩
    · simp only [HState.setArr_var, HState.setVar_var]
      simp [numF_succ, hb, flagOf]
    · simp only [HState.setArr_arr, HState.setVar_arr]
      simp only [show a + 1016 ≠ a + 1018 by omega, show a + 1016 ≠ a + 1017 by omega,
        ↓reduceIte]
      exact tab_step (fun v => br v ≠ 0) hk hb
    · simp only [HState.setArr_arr, HState.setVar_arr]
      simp only [show a + 1017 ≠ a + 1018 by omega, ↓reduceIte]
      exact tab_step (f := flagOf cnt ch) (fun v => br v ≠ 0) hk hb
    · simp only [HState.setArr_arr, ↓reduceIte]
      exact tab_step (f := fun v => np (ch v)) (fun v => br v ≠ 0) hk hb

end GraphLinear.KernelMachine.ColPasses
