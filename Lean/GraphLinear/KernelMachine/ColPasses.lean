import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Arrays
import GraphLinear.Structured.StageTests

/-!
# The kernel procedure on the machine: the passes over the ranks of the colours

From the branch flags `br` (array `1001`) and the ranks `ch` of the keys of the colours (array
`1108`):

* `countP`: the number `cntK n r` of kernel vertices of each rank `r` (array `1109`,
  `count_wp`);
* `prefP`: for every rank the number `pc r` of ranks below it with one vertex (array `1110`),
  and their total in `1835` (`pref_wp`);
* `outP`: the ranks at the kernel vertices (array `1016`), the flags of the vertices whose rank
  has at least two vertices (array `1017`), the positions `pc (ch v)` (array `1018`) and the
  number of flagged vertices in `1800` (`out_wp`).
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine

variable {w : ℕ}

/-- The number of the first `k` vertices that are kernel vertices of rank `r`. -/
def cntK (br ch : ℕ → ℕ) (k r : ℕ) : ℕ :=
  ((Finset.range k).filter fun v => br v ≠ 0 ∧ ch v = r).card

/-- The number of ranks below `r` with one vertex. -/
def pc (cnt : ℕ → ℕ) (r : ℕ) : ℕ := ((Finset.range r).filter fun s => cnt s = 1).card

theorem cntK_succ (br ch : ℕ → ℕ) (k r : ℕ) :
    cntK br ch (k + 1) r = cntK br ch k r + if br k ≠ 0 ∧ ch k = r then 1 else 0 := by
  simp only [cntK, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem pc_succ (cnt : ℕ → ℕ) (r : ℕ) :
    pc cnt (r + 1) = pc cnt r + if cnt r = 1 then 1 else 0 := by
  simp only [pc, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cntK_le (br ch : ℕ → ℕ) (k r : ℕ) : cntK br ch k r ≤ k :=
  (Finset.card_filter_le _ _).trans (Finset.card_range k).le

theorem pc_le (cnt : ℕ → ℕ) (r : ℕ) : pc cnt r ≤ r :=
  (Finset.card_filter_le _ _).trans (Finset.card_range r).le

/-! ### The counts -/

/-- **The counts of the ranks.** -/
def countP (t a : ℕ) : Stmt :=
  forLoop (t + 1830) t (t + 1831) (t + 4) <|
    .seq (.load (t + 1832) (a + 1001) (t + 1830)) <|
    .ite (t + 1832)
      (.seq (.load (t + 1833) (a + 1108) (t + 1830)) <|
        .seq (.load (t + 1834) (a + 1109) (t + 1833)) <|
        .seq (.alu .add (t + 1834) (t + 1834) (t + 4)) (.store (a + 1109) (t + 1833) (t + 1834)))
      .skip

/-- The state of the pass of the counts after `k` vertices. -/
structure CountAt (t a n : ℕ) (br ch : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  arr_br : ρ.arr (a + 1001) = tab n br
  arr_ch : ρ.arr (a + 1108) = tab n ch
  arr_cnt : ρ.arr (a + 1109) = tab n (cntK br ch k)

theorem CountAt.setVar {t a n : ℕ} {br ch : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : CountAt t a n br ch k ρ) {x : ℕ} (hx : x = t + 1830 ∨ x = t + 1831) (v : ℕ) :
    CountAt t a n br ch k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩

theorem countP_assigns {t a x : ℕ} (h : (countP t a).Assigns x) : t + 1830 ≤ x ∧ x ≤ t + 1834 := by
  simp only [countP, forLoop, Stmt.Assigns, or_false] at h
  omega

theorem countP_writes {t a B : ℕ} (h : (countP t a).Writes B) : B = a + 1109 := by
  simp only [countP, forLoop, Stmt.Writes, or_false, false_or] at h
  exact h

/-- **The pass of the counts.** -/
theorem count_wp {t a n : ℕ} {br ch : ℕ → ℕ} {ρ : HState} (h0 : ρ.var t = n)
    (hone : ρ.var (t + 4) = 1) (hbr : ρ.arr (a + 1001) = tab n br)
    (hch : ρ.arr (a + 1108) = tab n ch) (hcnt : ρ.arr (a + 1109) = tab n fun _ => 0)
    (hchn : ∀ v < n, br v ≠ 0 → ch v < n) (hw : n + 1 < 2 ^ w) :
    WP w (countP t a) (fun c ρ' => c ≤ 9 * n + 3 ∧
      ρ'.arr (a + 1109) = tab n (cntK br ch n)) ρ := by
  refine forLoop_wp_const n (fun k ρ => CountAt t a n br ch k ρ) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨h0, hone, hbr, hch, by rw [hcnt]; exact tab_congr fun r _ => by simp [cntK]⟩
    (fun k ρ hk hP hi _ _ => ?_) fun c ρ hc hP _ _ _ _ => ⟨by omega, hP.arr_cnt⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  have ebr : (tab n br)[k]?.getD 0 = br k := getD_tab _ hk
  by_cases hb : br k = 0
  · wp_simp [countP, hi, h3, ebr, hb, length_tab]
    refine ⟨hk, by omega, ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_⟩⟩
    simp only [HState.setVar_arr, h5]
    exact tab_congr fun r _ => by simp [cntK_succ, hb]
  · have hc := hchn k hk hb
    have ech : (tab n ch)[k]?.getD 0 = ch k := getD_tab _ hk
    have ecn : (tab n (cntK br ch k))[ch k]?.getD 0 = cntK br ch k (ch k) := getD_tab _ hc
    have hle := cntK_le br ch k (ch k)
    wp_simp [countP, hi, h3, ebr, hb, h4, ech, h5, ecn, h2, length_tab, set_tab]
    refine ⟨hk, hk, hc, by omega, hc, by omega, ?_⟩
    refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_⟩
    simp only [HState.setArr_arr, ↓reduceIte]
    refine tab_congr fun r _ => ?_
    by_cases hr : r = ch k
    · subst hr
      simp [cntK_succ, hb]
    · rw [Function.update_of_ne hr, cntK_succ]
      simp [Ne.symm hr]

/-! ### The positions -/

/-- **The positions of the ranks**: `NP[r]` is the number of ranks below `r` with one vertex;
the total is left in `1835`. -/
def prefP (t a : ℕ) : Stmt :=
  .seq (.const (t + 1835) 0) <|
  forLoop (t + 1836) t (t + 1837) (t + 4) <|
    .seq (.store (a + 1110) (t + 1836) (t + 1835)) <|
    .seq (.load (t + 1838) (a + 1109) (t + 1836)) <|
    .seq (.alu .eq (t + 1839) (t + 1838) (t + 4)) (.alu .add (t + 1835) (t + 1835) (t + 1839))

/-- The state of the pass of the positions after `k` ranks. -/
structure PrefAt (t a n : ℕ) (cnt : ℕ → ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  var_acc : ρ.var (t + 1835) = pc cnt k
  arr_cnt : ρ.arr (a + 1109) = tab n cnt
  arr_np : ρ.arr (a + 1110) = tab n fun r => if r < k then pc cnt r else 0

theorem PrefAt.setVar {t a n : ℕ} {cnt : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : PrefAt t a n cnt k ρ) {x : ℕ} (hx : x = t + 1836 ∨ x = t + 1837) (v : ℕ) :
    PrefAt t a n cnt k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5]⟩

theorem prefP_assigns {t a x : ℕ} (h : (prefP t a).Assigns x) : t + 1835 ≤ x ∧ x ≤ t + 1839 := by
  simp only [prefP, forLoop, Stmt.Assigns, false_or] at h
  omega

theorem prefP_writes {t a B : ℕ} (h : (prefP t a).Writes B) : B = a + 1110 := by
  simp only [prefP, forLoop, Stmt.Writes, or_false, false_or] at h
  exact h

/-- **The pass of the positions.** -/
theorem pref_wp {t a n : ℕ} {cnt : ℕ → ℕ} {ρ : HState} (h0 : ρ.var t = n)
    (hone : ρ.var (t + 4) = 1) (hcnt : ρ.arr (a + 1109) = tab n cnt)
    (hnp : ρ.arr (a + 1110) = tab n fun _ => 0) (hw : n + 1 < 2 ^ w) :
    WP w (prefP t a) (fun c ρ' => c ≤ 7 * n + 4 ∧ ρ'.var (t + 1835) = pc cnt n ∧
      ρ'.arr (a + 1110) = tab n (pc cnt)) ρ := by
  wp_simp [prefP]
  refine forLoop_wp_const n (fun k ρ => PrefAt t a n cnt k ρ) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [h0]) (by simp [hone]) (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨by simp [h0], by simp [hone], by simp [pc], by simp [hcnt],
      by simp only [HState.setVar_arr, hnp]; exact tab_congr fun r _ => by simp⟩
    (fun k ρ hk hP hi _ _ => ?_) fun c ρ hc hP _ _ _ _ => ⟨by omega, hP.var_acc, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    have ecn : (tab n cnt)[k]?.getD 0 = cnt k := getD_tab _ hk
    have hle := pc_le cnt k
    by_cases h1k : cnt k = 1
    · wp_simp [hi, h3, h5, h4, ecn, h2, h1k, length_tab, set_tab]
      and_intros
      all_goals try omega
      refine ⟨by simp [h1], by simp [h2], by simp [pc_succ, h1k], by simp [h4], ?_⟩
      simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      refine tab_congr fun r _ => ?_
      by_cases hr : r = k
      · subst hr
        simp
      · rw [Function.update_of_ne hr]
        simp only [show r < k + 1 ↔ r < k by omega]
    · wp_simp [hi, h3, h5, h4, ecn, h2, h1k, length_tab, set_tab]
      and_intros
      all_goals try omega
      refine ⟨by simp [h1], by simp [h2], by simp [pc_succ, h1k], by simp [h4], ?_⟩
      simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      refine tab_congr fun r _ => ?_
      by_cases hr : r = k
      · subst hr
        simp
      · rw [Function.update_of_ne hr]
        simp only [show r < k + 1 ↔ r < k by omega]
  · rw [hP.arr_np]
    exact tab_congr fun r hr => by simp [hr]

end GraphLinear.KernelMachine.ColPasses
