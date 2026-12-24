import GraphLinear.KernelMachine.FreeData
import GraphLinear.KernelMachine.FreeProg

/-!
# The block of the free trees: the count, the copies and the sorts

The contracts of three phases of `freeBlockP`: the count of the free vertices (`freeCount_wp`),
the order of the trees by a radix sort of the keys (`freeSort_wp`) and the children lists by a
radix sort of the parents and the level ranks (`freeKids_wp`), with the copy loop `freeCopyP`
(`FreePasses.copy_wp`). The frame of every phase (the variables and arrays it leaves alone, its
live arrays and its used cells) follows from its syntax (`FreePasses.wp_keeps`).
-/

namespace GraphLinear.KernelMachine

open Structured Structured.Incidence Routines

variable {w : ℕ}

namespace FreePasses

/-- A statement that assigns only variables of `V`, writes only arrays of `A`, neither reads,
prints, moves the tape nor pushes keeps everything else, its live arrays and its used cells. -/
theorem wp_keeps {s : Stmt} {V A : ℕ → Prop} {Q : ℕ → HState → Prop} {σ : HState}
    (h : WP w s Q σ) (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → A B)
    (hr : ¬ s.Reads) (hp : ¬ s.Prints) (hm : ¬ s.Moves) (hu : ∀ B, ¬ s.Pushes B) :
    WP w s (fun c τ => Q c τ ∧ Keeps V A σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  ((h.frame').used_frame fun B _ => hu B).mono fun _ _ ⟨⟨hq, hf⟩, hus⟩ =>
    ⟨hq, hf.keeps hV hA hr hp hm, hf.live, hus⟩

theorem freeCount_succ (kd : ℕ → ℕ) (k : ℕ) :
    freeCount (k + 1) kd = freeCount k kd + if kd k = 1 then 1 else 0 := by
  unfold freeCount
  rw [List.range_succ, List.filter_append]
  by_cases h : kd k = 1 <;> simp [h]

/-- The invariant of the copy loop after `k` cells. -/
def CopyInv (i f x dst N : ℕ) (L : List ℕ) (σ : HState) (k : ℕ) (ρ : HState) : Prop :=
  ρ.arr dst = tab N (fun j => if j < k then L[j]?.getD 0 else (σ.arr dst)[j]?.getD 0) ∧
    (∀ B, B ≠ dst → ρ.arr B = σ.arr B) ∧ (∀ y, y ≠ i → y ≠ f → y ≠ x → ρ.var y = σ.var y) ∧
    ρ.live = σ.live

/-- **The copy loop**: `freeCopyP` copies the `N` cells of `src` into `dst`, in `5 N + 3`
operations. -/
theorem copy_wp {i lim f one x src dst N : ℕ} {L : List ℕ} {σ : HState}
    (hsrc : σ.arr src = L) (hL : L.length = N) (hdst : (σ.arr dst).length = N)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (hsd : src ≠ dst)
    (hd : [i, f, x].Nodup) (hl : lim ∉ [i, f, x]) (ho : one ∉ [i, f, x])
    (hw : N + 1 < 2 ^ w) :
    WP w (freeCopyP i lim f one x src dst) (fun c τ => c ≤ 5 * N + 3 ∧ τ.arr dst = L ∧
      (∀ B, B ≠ dst → τ.arr B = σ.arr B) ∧ (∀ y, y ≠ i → y ≠ f → y ≠ x → τ.var y = σ.var y) ∧
      τ.live = σ.live) σ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd hl ho
  obtain ⟨⟨hif, hix⟩, hfx⟩ := hd
  unfold freeCopyP
  refine forLoop_wp_const N (CopyInv i f x dst N L σ) 2 (Ne.symm hl.1) hif (Ne.symm ho.1)
    (fun h => hl.2.1 h.symm) (Ne.symm ho.2.1) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega) hN h1 hw ?_ ?_ ?_ ?_ ?_
  · rintro k ρ v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, fun y a b c => ?_, by simpa using h4⟩
    simp [a, h3 y a b c]
  · rintro k ρ v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, fun y a b c => ?_, by simpa using h4⟩
    simp [b, h3 y a b c]
  · exact ⟨(eq_tab hdst).trans (tab_congr fun j _ => by simp), fun _ _ => rfl,
      fun _ _ _ _ => rfl, rfl⟩
  · rintro k ρ hk ⟨h1, h2, h3, h4⟩ hi _ _
    have hs : ρ.arr src = L := by rw [h2 src hsd, hsrc]
    wp_simp [hi, hs, h1, hix]
    refine ⟨by omega, by simp; omega, le_refl _, ?_, fun B hB => ?_, fun y a b c => ?_, h4⟩
    · simp only [HState.setArr_arr, ↓reduceIte]
      rw [set_tab]
      refine tab_congr fun j _ => ?_
      rw [Function.update_apply]
      by_cases hj : j = k
      · subst hj; simp
      · simp only [hj, ↓reduceIte]
        by_cases hjk : j < k
        · simp [hjk, show j < k + 1 by omega]
        · simp [hjk, show ¬ j < k + 1 by omega]
    · simp only [HState.setArr_arr, HState.setVar_arr, hB, ↓reduceIte]
      exact h2 B hB
    · simp only [HState.setArr_var, HState.setVar_apply, c, ↓reduceIte]
      exact h3 y a b c
  · rintro c ρ hc ⟨h1, h2, h3, h4⟩ _ _ _ _
    refine ⟨by omega, ?_, h2, h3, h4⟩
    rw [h1]
    conv_rhs => rw [eq_tab hL]
    exact tab_congr fun j hj => by simp [hj]

end FreePasses

open FreePasses

variable {n t a : ℕ} {σ : HState}

/-- The count of the free vertices: its cost and its result. -/
theorem FreePasses.countFreeP_core {kd : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hK : σ.arr (a + 1003) = tab n kd) (hw : n + 2 < 2 ^ w) :
    WP w (countFreeP t a) (fun c τ => c ≤ 8 * n + 8 ∧ τ.var (t + 3200) = freeCount n kd) σ := by
  unfold countFreeP
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const n (fun k ρ => ρ.var (t + 3200) = freeCount k kd ∧ ρ.arr = σ.arr) 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [Stmt.Assigns])
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [hn]) (by simp [h1]) (by omega)
    (fun k ρ v h => ⟨by simp [h.1], by simp [h.2]⟩) (fun k ρ v h => ⟨by simp [h.1], by simp [h.2]⟩)
    ⟨by simp [freeCount], by simp⟩ ?_ ?_
  · rintro k ρ hk ⟨hc, ha⟩ hi _ h1'
    have hk' : (ρ.arr (a + 1003))[k]?.getD 0 = kd k := by rw [ha, hK, getD_tab kd hk]
    wp_simp [hi, h1', hc, hk', ha, hK]
    have hle : freeCount k kd ≤ k :=
      (List.length_filter_le _ _).trans (by simp)
    refine ⟨by simpa using hk, by split_ifs <;> omega, by split_ifs <;> omega, le_refl _, ?_⟩
    rw [getD_tab kd hk, freeCount_succ]
  · rintro c ρ hc ⟨hv, -⟩ _ _ _ _
    exact ⟨by omega, hv⟩

/-- **[machine] The count of the free vertices.** -/
theorem freeCount_wp {kd : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hK : σ.arr (a + 1003) = tab n kd) (hw : n + 2 < 2 ^ w) :
    WP w (countFreeP t a) (fun c τ => c ≤ 8 * n + 8 ∧ τ.var (t + 3200) = freeCount n kd ∧
      Keeps (freeCountV t) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨⟨r, p, m, u⟩, -⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (A := fun _ => False) (FreePasses.countFreeP_core hn h1 hK hw)
    (fun x hx => countFreeP_assigns hx) (fun B hB => absurd hB countFreeP_writes) r p m u).mono ?_
  rintro c τ ⟨⟨hc, hv⟩, hk, hl, hu⟩
  exact ⟨hc, hv, hk, hl, hu⟩

/-- The order of the trees: its cost and its result. -/
theorem FreePasses.freeSort_core {k₁ k₂ : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hv1 : σ.var (t + 3203) = 2 * n + 1) (hv2 : σ.var (t + 3202) = n + 1)
    (hk1 : σ.arr (a + 1107) = tab n k₁) (hk2 : σ.arr (a + 1108) = tab n k₂)
    (hb : ∀ i < n, k₁ i < 2 * n + 1 ∧ k₂ i < n + 1) (hORD : (σ.arr (a + 1109)).length = n)
    (hl : ∀ i < 5, a + 1120 + i ∉ σ.live) (hcap : σ.used + 6 * n + 2 < 2 ^ w)
    (hw : 4 * n + 3 < 2 ^ w) :
    WP w (freeSortPhase t a) (fun c τ => c ≤ 70 * n + 60 ∧
      τ.arr (a + 1109) = sortIdx (fun i => k₁ i * (n + 1) + k₂ i) ((2 * n + 1) * (n + 1)) n)
      σ := by
  have l0 : a + 1120 ∉ σ.live := by simpa using hl 0 (by norm_num)
  have l1 : a + 1121 ∉ σ.live := by simpa using hl 1 (by norm_num)
  have l2 : a + 1122 ∉ σ.live := by simpa using hl 2 (by norm_num)
  have l3 : a + 1123 ∉ σ.live := by simpa using hl 3 (by norm_num)
  have l4 : a + 1124 ∉ σ.live := by simpa using hl 4 (by norm_num)
  unfold freeSortPhase
  refine radix2Prog_wp (m := n) (N := n) (K₁ := 2 * n + 1) (K₂ := n + 1) (k₁ := k₁) (k₂ := k₂)
    (fun i hi => ⟨hi, hb i hi⟩) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (by simp) (by simp) (by simp) (by omega) (by simp [l0, l1, l2, l3, l4])
    hn hv1 hv2 hk1 hk2 fun τ hτ => ?_
  have nS : ∀ x, x < t + 3300 → ¬ Scratch (t + 3300) x := fun x hx h => by
    unfold Scratch at h; omega
  have tn : τ.var t = n := by rw [hτ.keeps.var _ (nS _ (by omega)), hn]
  have t1 : τ.var (t + 4) = 1 := by rw [hτ.keeps.var _ (nS _ (by omega)), h1]
  have tO : (τ.arr (a + 1109)).length = n := by
    rw [hτ.keeps.arr _ (by simp only [not_or]; omega), hORD]
  refine (copy_wp hτ.out (length_sortIdx fun i hi => ?_) tO tn t1 (by omega) (by simp)
    (by simp) (by simp) (by omega)).mono fun c ρ ⟨hc, hd, _⟩ => ⟨by omega, by simp [hd]⟩
  have h := hb i hi
  calc k₁ i * (n + 1) + k₂ i < k₁ i * (n + 1) + (n + 1) := by omega
    _ = (k₁ i + 1) * (n + 1) := by ring
    _ ≤ (2 * n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)

/-- **[machine] The order of the trees.** -/
theorem freeSort_wp {k₁ k₂ : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hv1 : σ.var (t + 3203) = 2 * n + 1) (hv2 : σ.var (t + 3202) = n + 1)
    (hk1 : σ.arr (a + 1107) = tab n k₁) (hk2 : σ.arr (a + 1108) = tab n k₂)
    (hb : ∀ i < n, k₁ i < 2 * n + 1 ∧ k₂ i < n + 1) (hORD : (σ.arr (a + 1109)).length = n)
    (hl : ∀ i < 5, a + 1120 + i ∉ σ.live) (hcap : σ.used + 6 * n + 2 < 2 ^ w)
    (hw : 4 * n + 3 < 2 ^ w) :
    WP w (freeSortPhase t a) (fun c τ => c ≤ 70 * n + 60 ∧
      τ.arr (a + 1109) = sortIdx (fun i => k₁ i * (n + 1) + k₂ i) ((2 * n + 1) * (n + 1)) n ∧
      Keeps (freeSortV t) (fun B => B = a + 1109 ∨ a + 1120 ≤ B ∧ B < a + 1125) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨-, -, -, -, ⟨r, p, m, u⟩, -⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (FreePasses.freeSort_core hn h1 hv1 hv2 hk1 hk2 hb hORD hl hcap hw)
    (fun x hx => freeSortPhase_assigns hx) (fun B hB => freeSortPhase_writes hB) r p m u).mono ?_
  rintro c τ ⟨⟨hc, hv⟩, hk, hl, hu⟩
  exact ⟨hc, hv, hk, hl, hu⟩

/-- The children lists: their cost and their result. -/
theorem FreePasses.freeKids_core {par rk : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hv : σ.var (t + 3202) = n + 1) (hP : σ.arr (a + 1103) = tab n par)
    (hR : σ.arr (a + 1105) = tab n rk) (hb : ∀ i < n, par i < n + 1 ∧ rk i < n)
    (hCH : (σ.arr (a + 1110)).length = n) (hEN : (σ.arr (a + 1111)).length = n + 1)
    (hl : ∀ i < 5, a + 1130 + i ∉ σ.live) (hcap : σ.used + 5 * n + 1 < 2 ^ w)
    (hw : 3 * n + 2 < 2 ^ w) :
    WP w (freeKidsPhase t a) (fun c τ => c ≤ 70 * n + 70 ∧
      τ.arr (a + 1110) = csort par (n + 1) (sortIdx rk n n) ∧
      τ.arr (a + 1111) = tab (n + 1) (fun c => off (keyed par (sortIdx rk n n)) (c + 1))) σ := by
  have l0 : a + 1130 ∉ σ.live := by simpa using hl 0 (by norm_num)
  have l1 : a + 1131 ∉ σ.live := by simpa using hl 1 (by norm_num)
  have l2 : a + 1132 ∉ σ.live := by simpa using hl 2 (by norm_num)
  have l3 : a + 1133 ∉ σ.live := by simpa using hl 3 (by norm_num)
  have l4 : a + 1134 ∉ σ.live := by simpa using hl 4 (by norm_num)
  unfold freeKidsPhase
  refine radix2Prog_wp (m := n) (N := n) (K₁ := n + 1) (K₂ := n) (k₁ := par) (k₂ := rk)
    (fun i hi => ⟨hi, hb i hi⟩) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (by simp) (by simp) (by simp) (by omega) (by simp [l0, l1, l2, l3, l4])
    hn hv hn hP hR fun τ hτ => ?_
  have nS : ∀ x, x < t + 3310 → ¬ Scratch (t + 3310) x := fun x hx h => by
    unfold Scratch at h; omega
  have tn : τ.var t = n := by rw [hτ.keeps.var _ (nS _ (by omega)), hn]
  have t1 : τ.var (t + 4) = 1 := by rw [hτ.keeps.var _ (nS _ (by omega)), h1]
  have tv : τ.var (t + 3202) = n + 1 := by rw [hτ.keeps.var _ (nS _ (by omega)), hv]
  have tC : (τ.arr (a + 1110)).length = n := by
    rw [hτ.keeps.arr _ (by simp only [not_or]; omega), hCH]
  have tE : (τ.arr (a + 1111)).length = n + 1 := by
    rw [hτ.keeps.arr _ (by simp only [not_or]; omega), hEN]
  have hp := sortIdx_perm (key := rk) (K := n) (N := n) fun i hi => (hb i hi).2
  have hlen : (csort par (n + 1) (sortIdx rk n n)).length = n := by
    rw [length_csort fun x hx => (hb x (List.mem_range.1 (hp.mem_iff.1 hx))).1, hp.length_eq,
      List.length_range]
  rw [wp_seq]
  refine (copy_wp hτ.out₂ hlen tC tn t1 (by omega) (by simp) (by simp) (by simp)
    (by omega)).mono fun c ρ ⟨hc, hd, ha, hvr, hlv⟩ => ?_
  refine (copy_wp (L := tab (n + 1) fun c => off (keyed par (sortIdx rk n n)) (c + 1))
    (by rw [ha _ (by omega), hτ.ends₂]) (length_tab _ _) (by rw [ha _ (by omega), tE])
    (by rw [hvr _ (by omega) (by omega) (by omega), tv])
    (by rw [hvr _ (by omega) (by omega) (by omega), t1]) (by omega) (by simp) (by simp)
    (by simp) (by omega)).mono fun c' ρ' ⟨hc', hd', ha', _⟩ => ⟨by omega, ?_, by simp [hd']⟩
  simp [ha' (a + 1110) (by omega), hd]

/-- **[machine] The children lists.** -/
theorem freeKids_wp {par rk : ℕ → ℕ} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hv : σ.var (t + 3202) = n + 1) (hP : σ.arr (a + 1103) = tab n par)
    (hR : σ.arr (a + 1105) = tab n rk) (hb : ∀ i < n, par i < n + 1 ∧ rk i < n)
    (hCH : (σ.arr (a + 1110)).length = n) (hEN : (σ.arr (a + 1111)).length = n + 1)
    (hl : ∀ i < 5, a + 1130 + i ∉ σ.live) (hcap : σ.used + 5 * n + 1 < 2 ^ w)
    (hw : 3 * n + 2 < 2 ^ w) :
    WP w (freeKidsPhase t a) (fun c τ => c ≤ 70 * n + 70 ∧
      τ.arr (a + 1110) = csort par (n + 1) (sortIdx rk n n) ∧
      τ.arr (a + 1111) = tab (n + 1) (fun c => off (keyed par (sortIdx rk n n)) (c + 1)) ∧
      Keeps (freeKidsV t) (fun B => B = a + 1110 ∨ B = a + 1111 ∨ a + 1130 ≤ B ∧ B < a + 1135)
        σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨-, -, -, -, -, ⟨r, p, m, u⟩, -⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (FreePasses.freeKids_core hn h1 hv hP hR hb hCH hEN hl hcap hw)
    (fun x hx => freeKidsPhase_assigns hx) (fun B hB => freeKidsPhase_writes hB) r p m u).mono ?_
  rintro c τ ⟨⟨hc, hv1, hv2⟩, hk, hl, hu⟩
  exact ⟨hc, hv1, hv2, hk, hl, hu⟩

end GraphLinear.KernelMachine
