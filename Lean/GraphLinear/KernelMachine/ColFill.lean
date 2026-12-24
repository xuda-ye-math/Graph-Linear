import GraphLinear.KernelMachine.ColPasses
import GraphLinear.Structured.Loops

/-!
# The kernel procedure on the machine: the lists and the second test of the stage of the colours

* `fill19P`: every named vertex `v` (branch flag `br v ≠ 0`, flag `fl v = 0`) is stored at its
  position `np v` in the array `1019`, which becomes the list `L` when every named vertex is the
  entry of `L` at its position (`fill19_wp`);
* `fill20P`: the vertices with `fl v ≠ 0`, in increasing order, are pushed onto the array `1020`
  (`fill20_wp`);
* `testP`: the bit of the second test `u ≤ 2 ^ ℓ ^ 10` in `1801`, with `u` in `1800` and `ℓ` in
  `999`, by doubling a power of two from `1` while it is below `u`, at most `ℓ ^ 10` times
  (`test_wp`).
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine

variable {w : ℕ}

/-! ### The named list -/

/-- **The named vertices at their positions.** -/
def fill19P (t a : ℕ) : Stmt :=
  forLoop (t + 1850) t (t + 1851) (t + 4) <|
    .seq (.load (t + 1852) (a + 1001) (t + 1850)) <|
    .ite (t + 1852)
      (.seq (.load (t + 1853) (a + 1017) (t + 1850)) <|
        .ite (t + 1853) .skip
          (.seq (.load (t + 1854) (a + 1018) (t + 1850)) (.store (a + 1019) (t + 1854) (t + 1850))))
      .skip

/-- The state of the pass after `k` vertices. -/
structure Fill19At (t a n : ℕ) (br fl np : ℕ → ℕ) (L : List ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  arr_br : ρ.arr (a + 1001) = tab n br
  arr_f : ρ.arr (a + 1017) = tab n fl
  arr_p : ρ.arr (a + 1018) = tab n np
  arr_L : ρ.arr (a + 1019) = tab L.length fun i => if L.getD i 0 < k then L.getD i 0 else 0

theorem Fill19At.setVar {t a n : ℕ} {br fl np : ℕ → ℕ} {L : List ℕ} {k : ℕ} {ρ : HState}
    (h : Fill19At t a n br fl np L k ρ) {x : ℕ} (hx : x = t + 1850 ∨ x = t + 1851) (v : ℕ) :
    Fill19At t a n br fl np L k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩

theorem fill19P_assigns {t a x : ℕ} (h : (fill19P t a).Assigns x) :
    t + 1850 ≤ x ∧ x ≤ t + 1854 := by
  simp only [fill19P, forLoop, Stmt.Assigns, false_or, or_false] at h
  omega

theorem fill19P_writes {t a B : ℕ} (h : (fill19P t a).Writes B) : B = a + 1019 := by
  simp only [fill19P, forLoop, Stmt.Writes, false_or, or_false] at h
  exact h

/-- **The named list.** -/
theorem fill19_wp {t a n : ℕ} {br fl np : ℕ → ℕ} {L : List ℕ} {ρ : HState} (h0 : ρ.var t = n)
    (hone : ρ.var (t + 4) = 1) (hbr : ρ.arr (a + 1001) = tab n br)
    (hfl : ρ.arr (a + 1017) = tab n fl) (hnp : ρ.arr (a + 1018) = tab n np)
    (hL : ρ.arr (a + 1019) = tab L.length fun _ => 0)
    (hnamed : ∀ v < n, br v ≠ 0 → fl v = 0 → np v < L.length ∧ L.getD (np v) 0 = v)
    (hmem : ∀ i < L.length, L.getD i 0 < n ∧ br (L.getD i 0) ≠ 0 ∧ fl (L.getD i 0) = 0)
    (hnd : L.Nodup) (hw : n + 1 < 2 ^ w) :
    WP w (fill19P t a) (fun c ρ' => c ≤ 9 * n + 3 ∧ ρ'.arr (a + 1019) = L) ρ := by
  refine forLoop_wp_const n (fun k ρ => Fill19At t a n br fl np L k ρ) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨h0, hone, hbr, hfl, hnp, by rw [hL]; exact tab_congr fun i _ => by simp⟩
    (fun k ρ hk hP hi _ _ => ?_) fun c ρ hc hP _ _ _ _ => ⟨by omega, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
    have ebr : (tab n br)[k]?.getD 0 = br k := getD_tab _ hk
    have efl : (tab n fl)[k]?.getD 0 = fl k := getD_tab _ hk
    have enp : (tab n np)[k]?.getD 0 = np k := getD_tab _ hk
    -- the entries other than `k` do not change
    have hskip : ¬ (br k ≠ 0 ∧ fl k = 0) →
        (tab L.length fun i => if L.getD i 0 < k then L.getD i 0 else 0) =
          tab L.length fun i => if L.getD i 0 < k + 1 then L.getD i 0 else 0 := by
      intro hn
      refine tab_congr fun i hi => ?_
      have hm := hmem i hi
      have hik : L.getD i 0 ≠ k := fun e => hn (e ▸ hm.2)
      simp only [show L.getD i 0 < k + 1 ↔ L.getD i 0 < k by omega]
    by_cases hb : br k = 0
    · wp_simp [fill19P, hi, h3, ebr, hb, length_tab]
      refine ⟨hk, by omega, ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], ?_⟩⟩
      simp only [HState.setVar_arr, h6]
      exact hskip (by simp [hb])
    by_cases hf : fl k ≠ 0
    · wp_simp [fill19P, hi, h3, ebr, hb, h4, efl, hf, length_tab]
      refine ⟨hk, hk, by omega, ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], ?_⟩⟩
      simp only [HState.setVar_arr, h6]
      exact hskip (by simp [hf])
    · have hf0 : fl k = 0 := not_not.1 hf
      obtain ⟨hp, hLp⟩ := hnamed k hk hb hf0
      wp_simp [fill19P, hi, h3, ebr, hb, h4, efl, hf0, h5, enp, h6, length_tab, set_tab]
      refine ⟨hk, hk, hk, hp, by omega, ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], ?_⟩⟩
      simp only [HState.setArr_arr, ↓reduceIte]
      refine tab_congr fun i hi => ?_
      by_cases hip : i = np k
      · subst hip
        simp only [Function.update_self, hLp, lt_add_one, ↓reduceIte]
      · rw [Function.update_of_ne hip]
        have hik : L.getD i 0 ≠ k := by
          intro e
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some] at e
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
            Option.getD_some] at hLp
          exact hip ((hnd.getElem_inj_iff).1 (e.trans hLp.symm))
        simp only [show L.getD i 0 < k + 1 ↔ L.getD i 0 < k by omega]
  · rw [hP.arr_L]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < L.length := by simpa using h1
    have hn := (hmem i hi).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hn
    simp only [tab, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, hn, ↓reduceIte]

/-! ### The list of `Q` -/

/-- **The flagged vertices**, pushed in increasing order. -/
def fill20P (t a : ℕ) : Stmt :=
  forLoop (t + 1855) t (t + 1856) (t + 4) <|
    .seq (.load (t + 1857) (a + 1017) (t + 1855)) <|
    .ite (t + 1857) (.push (a + 1020) (t + 1855)) .skip

/-- The flagged vertices among the first `k`. -/
def flagged (fl : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range k).filter fun v => fl v ≠ 0

theorem flagged_succ (fl : ℕ → ℕ) (k : ℕ) :
    flagged fl (k + 1) = flagged fl k ++ if fl k ≠ 0 then [k] else [] := by
  simp only [flagged, List.range_succ, List.filter_append]
  by_cases h : fl k = 0 <;> simp [h]

theorem length_flagged_le (fl : ℕ → ℕ) (k : ℕ) : (flagged fl k).length ≤ k :=
  (List.length_filter_le _ _).trans (List.length_range).le

/-- The state of the pass after `k` vertices. -/
structure Fill20At (t a n U : ℕ) (fl : ℕ → ℕ) (lv : List ℕ) (k : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  arr_f : ρ.arr (a + 1017) = tab n fl
  arr_q : ρ.arr (a + 1020) = flagged fl k
  live : ρ.live = lv
  used : ρ.used = U + (flagged fl k).length

theorem Fill20At.setVar {t a n U : ℕ} {fl : ℕ → ℕ} {lv : List ℕ} {k : ℕ} {ρ : HState}
    (h : Fill20At t a n U fl lv k ρ) {x : ℕ} (hx : x = t + 1855 ∨ x = t + 1856) (v : ℕ) :
    Fill20At t a n U fl lv k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hx with rfl | rfl <;>
  exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6]⟩

theorem fill20P_assigns {t a x : ℕ} (h : (fill20P t a).Assigns x) :
    t + 1855 ≤ x ∧ x ≤ t + 1857 := by
  simp only [fill20P, forLoop, Stmt.Assigns, or_false] at h
  omega

theorem fill20P_writes {t a B : ℕ} (h : (fill20P t a).Writes B) : B = a + 1020 := by
  simp only [fill20P, forLoop, Stmt.Writes, false_or, or_false] at h
  exact h

/-- **The list of the flagged vertices.** -/
theorem fill20_wp {t a n : ℕ} {fl : ℕ → ℕ} {ρ : HState} (h0 : ρ.var t = n)
    (hone : ρ.var (t + 4) = 1) (hfl : ρ.arr (a + 1017) = tab n fl) (hq : ρ.arr (a + 1020) = [])
    (hhd : ρ.live.head? = some (a + 1020)) (htl : a + 1020 ∉ ρ.live.tail)
    (hw : ρ.used + n + 1 < 2 ^ w) :
    WP w (fill20P t a) (fun c ρ' => c ≤ 7 * n + 3 ∧ ρ'.arr (a + 1020) = flagged fl n ∧
      ρ'.live = ρ.live ∧ ρ'.used = ρ.used + (flagged fl n).length) ρ := by
  refine forLoop_wp_const n (fun k ρ' => Fill20At t a n ρ.used fl ρ.live k ρ') 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 hone (by omega) (fun k ρ v h => h.setVar (Or.inl rfl) v)
    (fun k ρ v h => h.setVar (Or.inr rfl) v)
    ⟨h0, hone, hfl, by simp [hq, flagged], rfl, by simp [flagged]⟩
    (fun k ρ' hk hP hi _ _ => ?_)
    fun c ρ' hc hP _ _ _ _ => ⟨by omega, hP.arr_q, hP.live, hP.used⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  have efl : (tab n fl)[k]?.getD 0 = fl k := getD_tab _ hk
  have hle := length_flagged_le fl k
  by_cases hf : fl k = 0
  · wp_simp [fill20P, hi, h3, efl, hf, length_tab]
    refine ⟨hk, by omega, ⟨by simp [h1], by simp [h2], by simp [h3], ?_, by simp [h5], ?_⟩⟩
    · simp [h4, flagged_succ, hf]
    · simp [h6, flagged_succ, hf]
  · wp_simp [fill20P, hi, h3, efl, hf, h5, hhd, h6, length_tab]
    refine ⟨hk, by omega, ?_, ⟨by simp [h1], by simp [h2], by simp [h3], ?_, by simp [h5], ?_⟩⟩
    · omega
    · simp [h4, flagged_succ, hf]
    · rw [HState.used_setArr_top _ (by simp [h5, hhd]) (by simp [h5, htl]),
        HState.used_setVar, h6]
      simp only [HState.setVar_arr, h4]
      simp [flagged_succ, hf]

end GraphLinear.KernelMachine.ColPasses
