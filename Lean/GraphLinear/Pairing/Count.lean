import GraphLinear.Pairing.Expect
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Counting pairings

The pairings of a finite set `α` that match two given distinct elements `x` and `y` correspond
to the pairings of the other elements (`card_filter_extendPair`): restrict, or add the pair
`{x, y}`. Hence `|Pairing α| = (M - 1) |Pairing (α ∖ {x, y})|` for `M = |α|`, the number of
pairings is the double factorial `(M - 1)!!` for even `M` and zero for odd `M` (`card_pairing`),
and the pairings that contain `w` given disjoint pairs number `|Pairing α| / ∏_{i < w} (M - 2i - 1)`
(`pairCount`, the counting step of `pairing lem::simple`).
-/

universe u

namespace GraphLinear.Pairing

open Finset

section Rest

variable {α : Type*} [DecidableEq α]

/-- The elements other than `x` and `y`. -/
abbrev Rest (x y : α) := {z : α // z ≠ x ∧ z ≠ y}

/-- The permutation that exchanges `x` and `y` and acts by `τ` on the other elements. -/
def extendPerm (x y : α) (τ : Equiv.Perm (Rest x y)) : Equiv.Perm α :=
  Equiv.swap x y * Equiv.Perm.ofSubtype τ

/-- On the other elements, the extended permutation acts by `τ`. -/
theorem extendPerm_apply_rest (x y : α) (τ : Equiv.Perm (Rest x y)) (z : Rest x y) :
    extendPerm x y τ z.1 = (τ z).1 := by
  rw [extendPerm, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_coe]
  exact Equiv.swap_apply_of_ne_of_ne (τ z).2.1 (τ z).2.2

/-- The extended permutation maps `x` to `y`. -/
theorem extendPerm_apply_left (x y : α) (τ : Equiv.Perm (Rest x y)) :
    extendPerm x y τ x = y := by
  rw [extendPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_not_mem τ (fun h : x ≠ x ∧ x ≠ y => h.1 rfl),
    Equiv.swap_apply_left]

/-- The extended permutation maps `y` to `x`. -/
theorem extendPerm_apply_right (x y : α) (τ : Equiv.Perm (Rest x y)) :
    extendPerm x y τ y = x := by
  rw [extendPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.ofSubtype_apply_of_not_mem τ (fun h : y ≠ x ∧ y ≠ y => h.2 rfl),
    Equiv.swap_apply_right]

/-- Adding the pair `{x, y}` to a pairing of the other elements. -/
def extendPair {x y : α} (hxy : x ≠ y) (τ : Pairing (Rest x y)) : Pairing α :=
  ⟨extendPerm x y τ.1, fun z => by
    by_cases hzx : z = x
    · subst hzx
      rw [extendPerm_apply_left, extendPerm_apply_right]
      exact ⟨rfl, hxy.symm⟩
    by_cases hzy : z = y
    · subst hzy
      rw [extendPerm_apply_right, extendPerm_apply_left]
      exact ⟨rfl, hxy⟩
    have h1 := extendPerm_apply_rest x y τ.1 ⟨z, hzx, hzy⟩
    have h2 := extendPerm_apply_rest x y τ.1 (τ.1 ⟨z, hzx, hzy⟩)
    refine ⟨?_, fun h => (τ.2 ⟨z, hzx, hzy⟩).2 (Subtype.ext ?_)⟩
    · rw [h1, h2, (τ.2 _).1]
    · rw [← h1, h]⟩

/-- On the other elements, the extended pairing acts by `τ`. -/
theorem extendPair_apply_rest {x y : α} (hxy : x ≠ y) (τ : Pairing (Rest x y)) (z : Rest x y) :
    (extendPair hxy τ).1 z.1 = (τ.1 z).1 :=
  extendPerm_apply_rest x y τ.1 z

/-- The extended pairing matches `x` with `y`. -/
theorem extendPair_apply_left {x y : α} (hxy : x ≠ y) (τ : Pairing (Rest x y)) :
    (extendPair hxy τ).1 x = y :=
  extendPerm_apply_left x y τ.1

/-- Different pairings of the other elements have different extensions. -/
theorem extendPair_injective {x y : α} (hxy : x ≠ y) : Function.Injective (extendPair hxy) := by
  intro τ₁ τ₂ h
  refine Subtype.ext (Equiv.ext fun z => Subtype.ext ?_)
  rw [← extendPair_apply_rest hxy, ← extendPair_apply_rest hxy, h]

omit [DecidableEq α] in
/-- A pairing that matches `x` with `y` maps the other elements among themselves. -/
theorem rest_apply_iff {σ : Pairing α} {x y : α} (h : σ.1 x = y) (z : α) :
    σ.1 z ≠ x ∧ σ.1 z ≠ y ↔ z ≠ x ∧ z ≠ y := by
  have hy : σ.1 y = x := by rw [← h, (σ.2 x).1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h2 (by rw [e, h]), fun e => h1 (by rw [e, hy])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h2 (σ.1.injective (e.trans hy.symm)),
      fun e => h1 (σ.1.injective (e.trans h.symm))⟩

/-- The restriction of a pairing that matches `x` with `y` to the other elements. -/
def restrictPair (σ : Pairing α) {x y : α} (h : σ.1 x = y) : Pairing (Rest x y) :=
  ⟨σ.1.subtypePerm (rest_apply_iff h), fun z =>
    ⟨Subtype.ext (σ.2 z.1).1, fun e => (σ.2 z.1).2 (congrArg Subtype.val e)⟩⟩

omit [DecidableEq α] in
/-- The restricted pairing acts as the original one. -/
theorem restrictPair_apply (σ : Pairing α) {x y : α} (h : σ.1 x = y) (z : Rest x y) :
    ((restrictPair σ h).1 z).1 = σ.1 z.1 := rfl

/-- Extending the restriction of a pairing that matches `x` with `y` gives the pairing back. -/
theorem extendPair_restrictPair (σ : Pairing α) {x y : α} (hxy : x ≠ y) (h : σ.1 x = y) :
    extendPair hxy (restrictPair σ h) = σ := by
  refine Subtype.ext (Equiv.ext fun z => ?_)
  by_cases hzx : z = x
  · subst hzx
    rw [extendPair_apply_left, h]
  by_cases hzy : z = y
  · subst hzy
    show extendPerm x z _ z = σ.1 z
    rw [extendPerm_apply_right, ← h, (σ.2 x).1]
  exact (extendPair_apply_rest hxy _ ⟨z, hzx, hzy⟩).trans (restrictPair_apply σ h _)

variable [Fintype α]

/-- The pairings that match `x` with `y` and satisfy `Q` correspond to the pairings of the other
elements whose extension satisfies `Q`. -/
theorem card_filter_extendPair {x y : α} (hxy : x ≠ y) (Q : Pairing α → Prop)
    [DecidablePred Q] :
    #(univ.filter fun σ : Pairing α => σ.1 x = y ∧ Q σ) =
      #(univ.filter fun τ : Pairing (Rest x y) => Q (extendPair hxy τ)) := by
  symm
  refine card_bij (fun τ _ => extendPair hxy τ) (fun τ hτ => ?_)
    (fun τ₁ _ τ₂ _ h => extendPair_injective hxy h) (fun σ hσ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    exact ⟨extendPair_apply_left hxy τ, hτ⟩
  · simp only [mem_filter, mem_univ, true_and] at hσ
    refine ⟨restrictPair σ hσ.1, ?_, extendPair_restrictPair σ hxy hσ.1⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [extendPair_restrictPair σ hxy hσ.1]
    exact hσ.2

/-- There are `M - 2` elements other than two distinct elements. -/
theorem card_rest {x y : α} (hxy : x ≠ y) : Fintype.card (Rest x y) = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have e : univ.filter (fun z : α => z ≠ x ∧ z ≠ y) = (univ.erase x).erase y := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact and_comm
  rw [e, card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩),
    card_erase_of_mem (mem_univ x), card_univ]
  omega

end Rest

section Congr

/-- Transporting a pairing along a bijection gives a pairing. -/
theorem isPairing_permCongr {β γ : Type*} (e : β ≃ γ) (σ : Pairing β) (z : γ) :
    e.permCongr σ.1 (e.permCongr σ.1 z) = z ∧ e.permCongr σ.1 z ≠ z := by
  refine ⟨by simp [Equiv.permCongr_apply, (σ.2 _).1], fun h => ?_⟩
  rw [Equiv.permCongr_apply] at h
  exact (σ.2 (e.symm z)).2 (e.injective (h.trans (e.apply_symm_apply z).symm))

/-- Equivalent types have equally many pairings. -/
theorem card_pairing_congr {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (e : β ≃ γ) : Fintype.card (Pairing β) = Fintype.card (Pairing γ) :=
  Fintype.card_congr
    { toFun := fun σ => ⟨e.permCongr σ.1, isPairing_permCongr e σ⟩
      invFun := fun σ => ⟨e.symm.permCongr σ.1, isPairing_permCongr e.symm σ⟩
      left_inv := fun σ => Subtype.ext (Equiv.ext fun z => by simp [Equiv.permCongr_apply])
      right_inv := fun σ => Subtype.ext (Equiv.ext fun z => by simp [Equiv.permCongr_apply]) }

end Congr

section Card

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Choosing the partner of `x`: `|Pairing α| = (M - 1) |Pairing (α ∖ {x, y})|` for `x ≠ y`. -/
theorem card_pairing_eq_mul {x y : α} (hxy : x ≠ y) :
    Fintype.card (Pairing α) = (Fintype.card α - 1) * Fintype.card (Pairing (Rest x y)) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun σ : Pairing α => σ.1 x)
    (t := univ.erase x) fun σ _ => mem_coe.mpr (mem_erase.mpr ⟨(σ.2 x).2, mem_univ _⟩)]
  have hterm : ∀ y' ∈ univ.erase x,
      #(univ.filter fun σ : Pairing α => σ.1 x = y') = Fintype.card (Pairing (Rest x y)) := by
    intro y' hy'
    have hxy' : x ≠ y' := (ne_of_mem_erase hy').symm
    have h1 := card_filter_extendPair hxy' fun _ => True
    simp only [and_true, filter_true, card_univ] at h1
    rw [h1]
    refine card_pairing_congr (Fintype.equivOfCardEq ?_)
    rw [card_rest hxy', card_rest hxy]
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ x), card_univ]

/-- A type with an odd number `n` of elements has no pairing. -/
theorem card_pairing_eq_zero_aux (n : ℕ) :
    ∀ {β : Type u} [Fintype β] [DecidableEq β], Fintype.card β = n → Odd n →
      Fintype.card (Pairing β) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β _ _ hn h
    obtain ⟨x⟩ : Nonempty β := Fintype.card_pos_iff.mp (by rw [hn]; exact h.pos)
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun σ => (σ.2 x).2 ?_⟩
      have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    · obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
      have hr : Fintype.card (Rest x y) = n - 2 := by rw [card_rest hy.symm, hn]
      have hodd : Odd (n - 2) := (Nat.odd_sub hn2).mpr ⟨fun _ => even_two, fun _ => h⟩
      rw [card_pairing_eq_mul hy.symm, ih (n - 2) (by omega) hr hodd, mul_zero]

/-- A type with an odd number of elements has no pairing. -/
theorem card_pairing_eq_zero (h : Odd (Fintype.card α)) : Fintype.card (Pairing α) = 0 :=
  card_pairing_eq_zero_aux _ rfl h

/-- A type with an even number `n` of elements has `(n - 1)!!` pairings. -/
theorem card_pairing_aux (n : ℕ) :
    ∀ {β : Type u} [Fintype β] [DecidableEq β], Fintype.card β = n → Even n →
      Fintype.card (Pairing β) = Nat.doubleFactorial (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β _ _ hn h
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have h0 : n = 0 := by
        rcases h with ⟨k, hk⟩
        omega
      subst h0
      have : IsEmpty β := Fintype.card_eq_zero_iff.mp hn
      have hσ : ∀ z : β, (1 : Equiv.Perm β) ((1 : Equiv.Perm β) z) = z ∧
          (1 : Equiv.Perm β) z ≠ z := fun z => isEmptyElim z
      have h1 : Fintype.card (Pairing β) = 1 := Fintype.card_eq_one_iff.mpr
        ⟨⟨1, hσ⟩, fun σ => Subtype.ext (Equiv.ext fun z => isEmptyElim z)⟩
      rw [h1]
      rfl
    · obtain ⟨x⟩ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
      have hr : Fintype.card (Rest x y) = n - 2 := by rw [card_rest hy.symm, hn]
      have hev : Even (n - 2) := (Nat.even_sub hn2).mpr ⟨fun _ => even_two, fun _ => h⟩
      rw [card_pairing_eq_mul hy.symm, ih (n - 2) (by omega) hr hev, hn]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rcases m with _ | k
      · rfl
      · rw [show k + 1 + 2 - 1 = k + 2 by omega, Nat.doubleFactorial_add_two,
          show k + 1 + 2 - 2 - 1 = k by omega]

/-- The number of pairings of a set with an even number `M` of elements is `(M - 1)!!`. -/
theorem card_pairing (h : Even (Fintype.card α)) :
    Fintype.card (Pairing α) = Nat.doubleFactorial (Fintype.card α - 1) :=
  card_pairing_aux _ rfl h

end Card

section PairCount

/-- The pairing count for `w` pairs, on every finite type. -/
theorem pairCount_aux (w : ℕ) :
    ∀ {β : Type u} [Fintype β] [DecidableEq β] (a c : Fin w → β),
      Function.Injective (Sum.elim a c) →
        #(univ.filter fun σ : Pairing β => ∀ i, σ.1 (a i) = c i) *
          ∏ i ∈ range w, (Fintype.card β - 2 * i - 1) = Fintype.card (Pairing β) := by
  induction w with
  | zero =>
    intro β _ _ a c _
    simp
  | succ w ih =>
    intro β _ _ a c hinj
    have hxy : a 0 ≠ c 0 := fun e => Sum.inl_ne_inr (hinj e)
    have ha : ∀ i : Fin w, a i.succ ≠ a 0 ∧ a i.succ ≠ c 0 := fun i =>
      ⟨fun e => Fin.succ_ne_zero i (Sum.inl_injective (hinj e)),
        fun e => Sum.inl_ne_inr (hinj e)⟩
    have hc : ∀ i : Fin w, c i.succ ≠ a 0 ∧ c i.succ ≠ c 0 := fun i =>
      ⟨fun e => Sum.inr_ne_inl (hinj e),
        fun e => Fin.succ_ne_zero i (Sum.inr_injective (hinj e))⟩
    set a' : Fin w → Rest (a 0) (c 0) := fun i => ⟨a i.succ, ha i⟩ with ha'
    set c' : Fin w → Rest (a 0) (c 0) := fun i => ⟨c i.succ, hc i⟩ with hc'
    have hinj' : Function.Injective (Sum.elim a' c') := by
      intro s t hst
      have h1 : Sum.elim a c (Sum.map Fin.succ Fin.succ s) =
          Sum.elim a c (Sum.map Fin.succ Fin.succ t) := by
        cases s <;> cases t <;> exact congrArg Subtype.val hst
      exact Sum.map_injective.mpr ⟨Fin.succ_injective _, Fin.succ_injective _⟩ (hinj h1)
    have hfilter : univ.filter (fun σ : Pairing β => ∀ i, σ.1 (a i) = c i) =
        univ.filter fun σ : Pairing β =>
          σ.1 (a 0) = c 0 ∧ ∀ i : Fin w, σ.1 (a i.succ) = c i.succ :=
      filter_congr fun σ _ => Fin.forall_fin_succ
    have hfilter' : univ.filter (fun τ : Pairing (Rest (a 0) (c 0)) =>
        ∀ i : Fin w, (extendPair hxy τ).1 (a i.succ) = c i.succ) =
          univ.filter fun τ => ∀ i, τ.1 (a' i) = c' i :=
      filter_congr fun τ _ => forall_congr' fun i => by
        rw [show a i.succ = (a' i).1 from rfl, extendPair_apply_rest, Subtype.ext_iff]
    rw [hfilter, card_filter_extendPair hxy, hfilter', prod_range_succ',
      card_pairing_eq_mul hxy, ← ih a' c' hinj', card_rest hxy]
    have e : ∀ i ∈ range w, Fintype.card β - 2 * (i + 1) - 1 =
        Fintype.card β - 2 - 2 * i - 1 := fun i _ => by omega
    rw [prod_congr rfl e]
    simp only [mul_zero, Nat.sub_zero]
    ring

/-- `SimpleSteps.pairCount`: the pairings of a finite set with `M` elements that contain `w`
given disjoint pairs number `|Pairing α| / ∏_{i < w} (M - 2i - 1)`. -/
theorem pairCount {α : Type*} [Fintype α] [DecidableEq α] : PairCount α :=
  fun a c hinj => pairCount_aux _ a c hinj

end PairCount

end GraphLinear.Pairing
