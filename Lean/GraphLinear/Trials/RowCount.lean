import GraphLinear.Trials.RowGood

/-!
# The count vector of a good row

With fixed bits `base`, the count vector of a row (`Row.cnt`) gives in each cell the number of
positions where the fixed bit and the trial differ. For a good row with `k` ones, the cells
whose count differs from the count of the fixed row are exactly the `k` cells that contain a one
(`good_cnt_cells`). Hence, given the trials outside the row, a good row has a prescribed count
vector with conditional weight at most `(B hi)^k` when every cell has at most `B` positions
(`Row.good_cnt_condLE`, propagation lem::renew step R4).
-/

namespace GraphLinear

open Finset
open scoped Classical

namespace Trials

namespace Row

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The count vector of the row: in the cell `i`, the number of positions where the fixed bit
and the trial differ (for a receiver: its number of neighbours in the sender cell `i` in the
graph `F ∆ X`). -/
def cnt (R : Finset ι) (cell : ι → ℕ) (base : ι → Bool) (x : ι → Bool) (i : ℕ) : ℕ :=
  #(R.filter fun e => cell e = i ∧ (base e != x e) = true)

omit [Fintype ι] [DecidableEq ι] in
/-- The count vector depends only on the trials of the row. -/
theorem cnt_detBy (R : Finset ι) (cell : ι → ℕ) (base : ι → Bool) :
    DetBy (↑R : Set ι) (cnt R cell base) := by
  intro x y h
  funext i
  unfold cnt
  congr 1
  exact Finset.filter_congr fun e he => by rw [h e (Finset.mem_coe.2 he)]

/-- lem::renew, step R4 (the positions): inside an event that does not depend on the row, the
event that each cell of a set `D` of cells contains a one of the row has conditional weight at
most `(B hi)^|D|` (one cell at a time; at most `B` positions in each). -/
theorem hit_cells_le {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    (hhi : 0 ≤ hi) {R : Finset ι} (hR : ↑R ⊆ s) (cell : ι → ℕ) (B : ℕ)
    (hB : ∀ i, #(R.filter fun e => cell e = i) ≤ B) (D : Finset ℕ) {A : Set (ι → Bool)}
    (hA : DetBy (↑R : Set ι)ᶜ (· ∈ A)) :
    wprob w ({x | ∀ i ∈ D, ∃ e ∈ R, cell e = i ∧ x e = true} ∩ A) ≤
      ((B : ℝ) * hi) ^ #D * wprob w A := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hiD ih =>
    have hset : {x : ι → Bool | ∀ j ∈ insert i D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A =
        {x | ∃ e ∈ R.filter (fun e => cell e = i), x e = true} ∩
          ({x | ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A) := by
      ext x
      constructor
      · rintro ⟨hx, hxA⟩
        obtain ⟨e, he, hce, hxe⟩ := hx i (Finset.mem_insert_self i D)
        exact ⟨⟨e, Finset.mem_filter.2 ⟨he, hce⟩, hxe⟩,
          fun j hj => hx j (Finset.mem_insert_of_mem hj), hxA⟩
      · rintro ⟨⟨e, he, hxe⟩, hx, hxA⟩
        refine ⟨fun j hj => ?_, hxA⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2, hxe⟩
        · exact hx j hj
    have hdet : DetBy (↑(R.filter fun e => cell e = i) : Set ι)ᶜ
        (· ∈ {x : ι → Bool | ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A) := by
      intro x y hxy
      have hA' : (x ∈ A) = (y ∈ A) := hA x y fun e he => hxy e fun he' =>
        he (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1)
      have hD : ∀ x y : ι → Bool,
          (∀ e ∈ (↑(R.filter fun e => cell e = i) : Set ι)ᶜ, x e = y e) →
          (∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true) →
            ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ y e = true := by
        intro x y hxy hx j hj
        obtain ⟨e, he, hce, hxe⟩ := hx j hj
        refine ⟨e, he, hce, ?_⟩
        rw [← hxy e ?_]
        · exact hxe
        · intro he'
          have h7 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
          exact hiD (by rw [← h7, hce]; exact hj)
      exact propext ⟨fun h => ⟨hD x y hxy h.1, hA'.mp h.2⟩,
        fun h => ⟨hD y x (fun e he => (hxy e he).symm) h.1, hA'.mpr h.2⟩⟩
    rw [hset, Finset.card_insert_of_notMem hiD, pow_succ]
    have hRi : (↑(R.filter fun e => cell e = i) : Set ι) ⊆ s := fun e he =>
      hR (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1)
    have h1 := h.exists_one_le (R.filter fun e => cell e = i) hRi hdet
    have hB' : (#(R.filter fun e => cell e = i) : ℝ) ≤ B := by exact_mod_cast hB i
    have hw0 := wprob_nonneg h.1
      ({x : ι → Bool | ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A)
    refine h1.trans ?_
    calc (#(R.filter fun e => cell e = i) : ℝ) * hi *
          wprob w ({x : ι → Bool | ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A)
        ≤ B * hi * wprob w ({x : ι → Bool | ∀ j ∈ D, ∃ e ∈ R, cell e = j ∧ x e = true} ∩ A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hhi) hw0
      _ ≤ B * hi * (((B : ℝ) * hi) ^ #D * wprob w A) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg B) hhi)
      _ = ((B : ℝ) * hi) ^ #D * ((B : ℝ) * hi) * wprob w A := by ring

omit [Fintype ι] in
/-- lem::renew, step R4 ("the counts changed from their fixed values specify the `k`
affected cells"): for a good row with count vector `v`, the cells whose count differs from
the count of the fixed row are exactly the `k` cells that contain a one. -/
theorem good_cnt_cells {R : Finset ι} {cell : ι → ℕ} {base : ι → Bool} {k : ℕ} {x : ι → Bool}
    (hg : x ∈ Good R cell k) {v : ℕ → ℕ} (hv : cnt R cell base x = v) :
    #((R.image cell).filter fun i => v i ≠ cnt R cell base (fun _ => false) i) = k ∧
      ∀ i ∈ (R.image cell).filter fun i => v i ≠ cnt R cell base (fun _ => false) i,
        ∃ e ∈ R, cell e = i ∧ x e = true := by
  obtain ⟨hk, hinj⟩ := hg
  subst hv
  have hb : ∀ i, (∀ e ∈ R, cell e = i → x e = false) →
      cnt R cell base x i = cnt R cell base (fun _ => false) i := by
    intro i hi
    unfold cnt
    congr 1
    refine Finset.filter_congr fun e he => ?_
    constructor
    · rintro ⟨hc, hd⟩
      refine ⟨hc, ?_⟩
      rw [hi e he hc] at hd
      exact hd
    · rintro ⟨hc, hd⟩
      refine ⟨hc, ?_⟩
      rw [hi e he hc]
      exact hd
  have ha : ∀ e₀ ∈ ones R x,
      cnt R cell base x (cell e₀) ≠ cnt R cell base (fun _ => false) (cell e₀) := by
    intro e₀ he₀
    have he₀R : e₀ ∈ R := (Finset.mem_filter.1 he₀).1
    have hx₀ : x e₀ = true := (Finset.mem_filter.1 he₀).2
    have hother : ∀ e ∈ R, cell e = cell e₀ → e ≠ e₀ → x e = false := by
      intro e he hc hne
      by_contra hxe
      have hxe' : x e = true := by simpa using hxe
      exact hne (hinj (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨he, hxe'⟩))
        (Finset.mem_coe.2 he₀) hc)
    unfold cnt
    beta_reduce
    cases hb₀ : base e₀
    · have h8 : R.filter (fun e => cell e = cell e₀ ∧ (base e != x e) = true) =
          insert e₀ (R.filter fun e => cell e = cell e₀ ∧ (base e != false) = true) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hee : e = e₀
        · subst hee
          simp [he₀R, hb₀, hx₀]
        · constructor
          · rintro ⟨he, hc, hd⟩
            right
            refine ⟨he, hc, ?_⟩
            rw [hother e he hc hee] at hd
            exact hd
          · rintro (h9 | ⟨he, hc, hd⟩)
            · exact absurd h9 hee
            · refine ⟨he, hc, ?_⟩
              rw [hother e he hc hee]
              exact hd
      rw [h8, Finset.card_insert_of_notMem]
      · omega
      · simp [hb₀]
    · have h8 : R.filter (fun e => cell e = cell e₀ ∧ (base e != x e) = true) =
          (R.filter fun e => cell e = cell e₀ ∧ (base e != false) = true).erase e₀ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hee : e = e₀
        · subst hee
          simp [hb₀, hx₀]
        · constructor
          · rintro ⟨he, hc, hd⟩
            refine ⟨hee, he, hc, ?_⟩
            rw [hother e he hc hee] at hd
            exact hd
          · rintro ⟨-, he, hc, hd⟩
            refine ⟨he, hc, ?_⟩
            rw [hother e he hc hee]
            exact hd
      have hmem : e₀ ∈ R.filter fun e => cell e = cell e₀ ∧ (base e != false) = true := by
        simp [he₀R, hb₀]
      rw [h8, Finset.card_erase_of_mem hmem]
      have h9 := Finset.card_pos.2 ⟨e₀, hmem⟩
      omega
  have hD : (R.image cell).filter
      (fun i => cnt R cell base x i ≠ cnt R cell base (fun _ => false) i) =
        (ones R x).image cell := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨-, hne⟩
      by_contra hno
      apply hne
      apply hb
      intro e he hc
      by_contra hxe
      exact hno ⟨e, Finset.mem_filter.2 ⟨he, by simpa using hxe⟩, hc⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, (Finset.mem_filter.1 he).1, rfl⟩, ha e he⟩
  rw [hD]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨e, (Finset.mem_filter.1 he).1, rfl, (Finset.mem_filter.1 he).2⟩

/-- **lem::renew, step R4** for an abstract row: given the trials outside the row, a good row
has a prescribed count vector (a function of the trials outside the row) with conditional
weight at most `(B hi)^k`. -/
theorem good_cnt_condLE {s : Set ι} {w : (ι → Bool) → ℝ} {lo hi : ℝ} (h : CondBdd s w lo hi)
    (hhi : 0 ≤ hi) {R : Finset ι} (hR : ↑R ⊆ s) (cell : ι → ℕ) (base : ι → Bool) (B : ℕ)
    (hB : ∀ i, #(R.filter fun e => cell e = i) ≤ B) (k : ℕ) (tgt : (ι → Bool) → ℕ → ℕ)
    (htgt : DetBy (↑R : Set ι)ᶜ tgt) :
    CondLE R w {x | x ∈ Good R cell k ∧ cnt R cell base x = tgt x} (((B : ℝ) * hi) ^ k) := by
  intro x₀
  by_cases hD : #((R.image cell).filter fun i =>
      tgt x₀ i ≠ cnt R cell base (fun _ => false) i) = k
  · have hsub : {x | x ∈ Good R cell k ∧ cnt R cell base x = tgt x} ∩ fib R x₀ ⊆
        {x | ∀ i ∈ (R.image cell).filter fun i =>
          tgt x₀ i ≠ cnt R cell base (fun _ => false) i,
            ∃ e ∈ R, cell e = i ∧ x e = true} ∩ fib R x₀ := by
      rintro x ⟨⟨hg, hc⟩, hf⟩
      have ht : tgt x = tgt x₀ := htgt x x₀ fun i hi => hf i (by simpa using hi)
      exact ⟨(good_cnt_cells hg (hc.trans ht)).2, hf⟩
    refine (wprob_mono h.1 hsub).trans ?_
    rw [← hD]
    exact hit_cells_le h hhi hR cell B hB _ (detBy_fib R x₀)
  · have hempty : {x | x ∈ Good R cell k ∧ cnt R cell base x = tgt x} ∩ fib R x₀ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hg, hc⟩, hf⟩
      have ht : tgt x = tgt x₀ := htgt x x₀ fun i hi => hf i (by simpa using hi)
      exact hD (good_cnt_cells hg (hc.trans ht)).1
    rw [hempty, wprob_empty]
    exact mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg B) hhi) k) (wprob_nonneg h.1 _)

end Row

end Trials

end GraphLinear
