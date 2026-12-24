import GraphLinear.Pairing.Expect
import GraphLinear.Pairing.Switch

/-!
# A switching that removes a defect

The switching step of `pairing lem::simple`. Let `σ` be a pairing of the configuration model on a
degree sequence `d` and `x` a half-edge on a loop or on one of two parallel edges. A half-edge `a`
is admissible for `x` when no half-edge at the ends `x.1`, `(σ x).1` of the edge of `x` is paired
with a half-edge at `a.1` or at `(σ a).1`, and `a` is not on a loop. Switching `σ` at `x` and an
admissible `a` creates no loop and no parallel pair and removes the defect at `x`, so the weighted
number of defects drops (`defects_switch_lt`). With all degrees at most `L`, at most
`4 L² + #(loopHalves σ)` half-edges are not admissible (`exists_admissible`); this gives
`exists_switch`.
-/

namespace GraphLinear.Pairing

open Finset

section Values

variable {α : Type*} [DecidableEq α] {σ : Pairing α} {x a z : α}

/-- The switching of `σ` at `x` and `a ≠ x` matches `a` with `x`. -/
theorem switch_apply_right (hxa : x ≠ a) : (switch σ x a).1 a = x := by
  have hne : x ≠ σ.1 x := fun h => (σ.2 x).2 h.symm
  rw [switch, conj_apply, Equiv.swap_inv, Equiv.swap_apply_right, (σ.2 x).1,
    Equiv.swap_apply_of_ne_of_ne hne hxa]

/-- The switching of `σ` at `x` and `a ≠ x` matches `σ x` with `σ a`. -/
theorem switch_apply_partner (hxa : x ≠ a) : (switch σ x a).1 (σ.1 x) = σ.1 a := by
  have h1 : σ.1 a ≠ σ.1 x := fun h => hxa (σ.1.injective h).symm
  rw [switch, conj_apply, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h1 (σ.2 a).2]

/-- The switching of `σ` at `x` and `a ≠ x` matches `σ a` with `σ x`. -/
theorem switch_apply_partner_right (hxa : x ≠ a) : (switch σ x a).1 (σ.1 a) = σ.1 x := by
  have h1 : σ.1 a ≠ σ.1 x := fun h => hxa (σ.1.injective h).symm
  rw [switch, conj_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h1 (σ.2 a).2, (σ.2 a).1,
    Equiv.swap_apply_right]

/-- The switching of `σ` at `x` and `a` agrees with `σ` outside `x`, `σ x`, `a`, `σ a`. -/
theorem switch_apply_of_ne (h1 : z ≠ x) (h2 : z ≠ σ.1 x) (h3 : z ≠ a) (h4 : z ≠ σ.1 a) :
    (switch σ x a).1 z = σ.1 z := by
  have h5 : σ.1 z ≠ σ.1 x := fun h => h1 (σ.1.injective h)
  have h6 : σ.1 z ≠ a := fun h => h4 (by rw [← h, (σ.2 z).1])
  rw [switch, conj_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h2 h3,
    Equiv.swap_apply_of_ne_of_ne h5 h6]

end Values

section Admissible

variable {V : Type*} {d : V → ℕ}

/-- A half-edge `a` is admissible for a switching of `σ` at `x` when no half-edge at `x.1` or at
`(σ x).1` is paired with a half-edge at `a.1` or at `(σ a).1`, and `a` is not on a loop. -/
def Admissible (σ : Pairing (Half d)) (x a : Half d) : Prop :=
  (∀ z : Half d, (z.1 = x.1 ∨ z.1 = (σ.1 x).1) → (σ.1 z).1 ≠ a.1 ∧ (σ.1 z).1 ≠ (σ.1 a).1) ∧
    (σ.1 a).1 ≠ a.1

namespace Admissible

variable {σ : Pairing (Half d)} {x a : Half d}

/-- An admissible half-edge does not lie at `x.1`. -/
theorem fst_ne_left (h : Admissible σ x a) : a.1 ≠ x.1 := by
  have := (h.1 (σ.1 x) (Or.inr rfl)).1
  rwa [(σ.2 x).1, ne_comm] at this

/-- An admissible half-edge does not lie at `(σ x).1`. -/
theorem fst_ne_right (h : Admissible σ x a) : a.1 ≠ (σ.1 x).1 :=
  (h.1 x (Or.inl rfl)).1.symm

/-- The partner of an admissible half-edge does not lie at `x.1`. -/
theorem partner_ne_left (h : Admissible σ x a) : (σ.1 a).1 ≠ x.1 := by
  have := (h.1 (σ.1 x) (Or.inr rfl)).2
  rwa [(σ.2 x).1, ne_comm] at this

/-- The partner of an admissible half-edge does not lie at `(σ x).1`. -/
theorem partner_ne_right (h : Admissible σ x a) : (σ.1 a).1 ≠ (σ.1 x).1 :=
  (h.1 x (Or.inl rfl)).2.symm

/-- An admissible half-edge differs from `x`. -/
theorem ne (h : Admissible σ x a) : x ≠ a := fun hxa => h.fst_ne_left (by rw [hxa])

variable [DecidableEq V]

/-- After switching at `x` and an admissible `a`, a half-edge among `x`, `σ x`, `a`, `σ a` and
another half-edge at the same vertex are paired with half-edges at distinct vertices. -/
theorem switch_fst_ne (h : Admissible σ x a) {c w : Half d}
    (hc : c = x ∨ c = σ.1 x ∨ c = a ∨ c = σ.1 a) (hw : w ≠ c) (hv : w.1 = c.1) :
    ((switch σ x a).1 w).1 ≠ ((switch σ x a).1 c).1 := by
  have hxa := h.ne
  rcases hc with hc | hc | hc | hc <;> rw [hc] at hw hv ⊢
  · rw [switch_apply_self hxa]
    by_cases h2 : w = σ.1 x
    · rw [h2, switch_apply_partner hxa]
      exact h.2
    by_cases h3 : w = a
    · exact absurd (h3 ▸ hv) h.fst_ne_left
    by_cases h4 : w = σ.1 a
    · exact absurd (h4 ▸ hv) h.partner_ne_left
    rw [switch_apply_of_ne hw h2 h3 h4]
    exact (h.1 w (Or.inl hv)).1
  · rw [switch_apply_partner hxa]
    by_cases h1 : w = x
    · rw [h1, switch_apply_self hxa]
      exact h.2.symm
    by_cases h3 : w = a
    · exact absurd (h3 ▸ hv) h.fst_ne_right
    by_cases h4 : w = σ.1 a
    · exact absurd (h4 ▸ hv) h.partner_ne_right
    rw [switch_apply_of_ne h1 hw h3 h4]
    exact (h.1 w (Or.inr hv)).2
  · rw [switch_apply_right hxa]
    by_cases h1 : w = x
    · rw [h1, switch_apply_self hxa]
      exact h.fst_ne_left
    by_cases h2 : w = σ.1 x
    · rw [h2, switch_apply_partner hxa]
      exact h.partner_ne_left
    by_cases h4 : w = σ.1 a
    · exact absurd (h4 ▸ hv) h.2
    rw [switch_apply_of_ne h1 h2 hw h4]
    intro he
    have := (h.1 (σ.1 w) (Or.inl he)).1
    rw [(σ.2 w).1] at this
    exact this hv
  · rw [switch_apply_partner_right hxa]
    by_cases h1 : w = x
    · rw [h1, switch_apply_self hxa]
      exact h.fst_ne_right
    by_cases h2 : w = σ.1 x
    · rw [h2, switch_apply_partner hxa]
      exact h.partner_ne_right
    by_cases h3 : w = a
    · exact absurd (h3 ▸ hv) h.2.symm
    rw [switch_apply_of_ne h1 h2 h3 hw]
    intro he
    have := (h.1 (σ.1 w) (Or.inr he)).2
    rw [(σ.2 w).1] at this
    exact this hv

variable [Fintype V]

/-- Switching at `x` and an admissible `a` creates no loop and removes a loop at `x`. -/
theorem loopHalves_switch_subset (h : Admissible σ x a) :
    loopHalves (switch σ x a) ⊆ (loopHalves σ).erase x := by
  have hxa := h.ne
  intro z hz
  simp only [loopHalves, mem_filter, mem_univ, true_and, mem_erase] at hz ⊢
  by_cases h1 : z = x
  · rw [h1, switch_apply_self hxa] at hz
    exact absurd hz h.fst_ne_left
  by_cases h2 : z = σ.1 x
  · rw [h2, switch_apply_partner hxa] at hz
    exact absurd hz h.partner_ne_right
  by_cases h3 : z = a
  · rw [h3, switch_apply_right hxa] at hz
    exact absurd hz.symm h.fst_ne_left
  by_cases h4 : z = σ.1 a
  · rw [h4, switch_apply_partner_right hxa] at hz
    exact absurd hz.symm h.partner_ne_right
  rw [switch_apply_of_ne h1 h2 h3 h4] at hz
  exact ⟨h1, hz⟩

/-- Switching at `x` and an admissible `a` creates no parallel pair and removes those that start
at `x`. -/
theorem parallelPairs_switch_subset (h : Admissible σ x a) :
    parallelPairs (switch σ x a) ⊆ (parallelPairs σ).filter fun uw => uw.1 ≠ x := by
  rintro ⟨u, w⟩ huw
  simp only [parallelPairs, mem_filter, mem_univ, true_and] at huw ⊢
  obtain ⟨hne, hv, hp, hl⟩ := huw
  have hu : ¬(u = x ∨ u = σ.1 x ∨ u = a ∨ u = σ.1 a) := fun hc =>
    h.switch_fst_ne hc (Ne.symm hne) hv.symm hp.symm
  have hw : ¬(w = x ∨ w = σ.1 x ∨ w = a ∨ w = σ.1 a) := fun hc => h.switch_fst_ne hc hne hv hp
  simp only [not_or] at hu hw
  rw [switch_apply_of_ne hu.1 hu.2.1 hu.2.2.1 hu.2.2.2] at hp hl
  rw [switch_apply_of_ne hw.1 hw.2.1 hw.2.2.1 hw.2.2.2] at hp
  exact ⟨⟨hne, hv, hp, hl⟩, hu.1⟩

/-- Switching at a half-edge `x` on a loop or starting a parallel pair, and at an admissible `a`,
decreases the weighted number of defects. -/
theorem defects_switch_lt (h : Admissible σ x a)
    (hx : x ∈ loopHalves σ ∨ ∃ z, (x, z) ∈ parallelPairs σ) :
    defects (switch σ x a) < defects σ := by
  have h1 := card_le_card h.loopHalves_switch_subset
  have h2 := card_le_card h.parallelPairs_switch_subset
  unfold defects
  rcases hx with hx | ⟨z, hz⟩
  · have h3 := card_erase_lt_of_mem hx
    have h4 : #((parallelPairs σ).filter fun uw => uw.1 ≠ x) ≤ #(parallelPairs σ) :=
      card_filter_le _ _
    omega
  · have h3 : #((parallelPairs σ).filter fun uw => uw.1 ≠ x) < #(parallelPairs σ) :=
      card_lt_card (filter_ssubset.mpr ⟨(x, z), hz, by simp⟩)
    have h4 : #((loopHalves σ).erase x) ≤ #(loopHalves σ) := card_erase_le
    omega

end Admissible

variable [DecidableEq V] [Fintype V]

/-- With all degrees at most `L`, a half-edge admissible for a switching at `x` exists as soon
as there are more than `4 L² + #(loopHalves σ)` half-edges: the half-edges at `x.1` and `(σ x).1`
number at most `2 L`, their partners lie at a set `W` of at most `2 L` vertices, at most `2 L²`
half-edges lie at `W` and as many have their partner there. -/
theorem exists_admissible {L : ℕ} (hd : ∀ v, d v ≤ L) (σ : Pairing (Half d)) (x : Half d)
    (hM : 4 * L ^ 2 + #(loopHalves σ) < ∑ v, d v) : ∃ a, Admissible σ x a := by
  set Z := univ.filter fun z : Half d => z.1 = x.1 ∨ z.1 = (σ.1 x).1 with hZ
  set W := Z.image fun z => (σ.1 z).1 with hW
  set A := univ.filter fun a : Half d => a.1 ∈ W with hA
  set B := univ.filter fun a : Half d => (σ.1 a).1 ∈ W with hB
  have hZc : #Z ≤ 2 * L := by
    have hsub : Z ⊆ (univ.filter fun z : Half d => z.1 = x.1) ∪
        univ.filter fun z : Half d => z.1 = (σ.1 x).1 := by
      intro z hz
      simpa only [hZ, mem_filter, mem_univ, true_and, mem_union] using hz
    calc #Z ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ L + L := by
        rw [card_filter_fst_eq, card_filter_fst_eq]
        exact Nat.add_le_add (hd _) (hd _)
      _ = 2 * L := by ring
  have hWc : #W ≤ 2 * L := card_image_le.trans hZc
  have hAc : #A ≤ L * #W := by
    refine card_le_mul_card_image_of_maps_to (f := Sigma.fst)
      (fun a ha => (mem_filter.mp ha).2) L fun v _ => ?_
    calc #(A.filter fun a => a.1 = v) ≤ #(univ.filter fun z : Half d => z.1 = v) :=
          card_le_card (filter_subset_filter _ (subset_univ _))
      _ = d v := card_filter_fst_eq v
      _ ≤ L := hd v
  have hBc : #B ≤ #A := by
    refine card_le_card_of_injOn σ.1 (fun a ha => ?_) σ.1.injective.injOn
    simp only [hA, hB, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha
  have hWL : L * #W ≤ L * (2 * L) := Nat.mul_le_mul_left L hWc
  have hlt : #(A ∪ B ∪ loopHalves σ) < #(univ : Finset (Half d)) := by
    have h1 := card_union_le (A ∪ B) (loopHalves σ)
    have h2 := card_union_le A B
    have h3 : #A + #B ≤ 4 * L ^ 2 := by nlinarith
    rw [card_univ, card_half]
    omega
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at ha
  obtain ⟨⟨haA, haB⟩, hal⟩ := ha
  have hzW : ∀ z : Half d, (z.1 = x.1 ∨ z.1 = (σ.1 x).1) → (σ.1 z).1 ∈ W := fun z hz =>
    mem_image_of_mem _ (by simpa only [hZ, mem_filter, mem_univ, true_and] using hz)
  refine ⟨a, fun z hz => ⟨fun he => haA ?_, fun he => haB ?_⟩, fun he => hal ?_⟩
  · simpa only [hA, mem_filter, mem_univ, true_and, ← he] using hzW z hz
  · simpa only [hB, mem_filter, mem_univ, true_and, ← he] using hzW z hz
  · simpa only [loopHalves, mem_filter, mem_univ, true_and] using he

end Admissible

/-- `pairing lem::simple`, the switching step: with `3 ≤ L`, all degrees at most `L` and more
than `3 L⁴` half-edges, every pairing with between `1` and `6 L² + 1` defects has a switching
with fewer defects. -/
theorem exists_switch {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) {L : ℕ} :
    3 ≤ L → (∀ v, d v ≤ L) → 3 * L ^ 4 < ∑ v, d v → ∀ σ : Pairing (Half d),
      0 < defects σ → defects σ ≤ 6 * L ^ 2 + 1 → ∃ x a, defects (switch σ x a) < defects σ := by
  intro hL hd hM σ h0 hk
  have hx : ∃ x, x ∈ loopHalves σ ∨ ∃ z, (x, z) ∈ parallelPairs σ := by
    unfold defects at h0
    by_cases hl : (loopHalves σ).Nonempty
    · obtain ⟨x, hx⟩ := hl
      exact ⟨x, Or.inl hx⟩
    · rw [not_nonempty_iff_eq_empty] at hl
      rw [hl, card_empty, zero_add, card_pos] at h0
      obtain ⟨⟨x, z⟩, hxz⟩ := h0
      exact ⟨x, Or.inr ⟨z, hxz⟩⟩
  obtain ⟨x, hx⟩ := hx
  have hlh : #(loopHalves σ) ≤ 6 * L ^ 2 + 1 := (Nat.le_add_right _ _).trans hk
  have h9 : 9 ≤ L ^ 2 := by nlinarith
  have h4 : 9 * L ^ 2 ≤ L ^ 4 := by
    have := Nat.mul_le_mul_right (L ^ 2) h9
    rwa [← pow_add] at this
  obtain ⟨a, ha⟩ := exists_admissible hd σ x (by omega)
  exact ⟨x, a, ha.defects_switch_lt hx⟩

end GraphLinear.Pairing
