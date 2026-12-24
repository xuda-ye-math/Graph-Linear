import GraphLinear.Pairing.Count
import GraphLinear.Pairing.Cycles
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The induced matching of the kept half-edges

Following a kept half-edge of a pairing (a half-edge at a vertex of degree other than two)
through the vertices of degree two ends at another kept half-edge; this induces a pairing of the
`h` kept half-edges (`induced`). Two pairings of a finite set are conjugate, as both are products
of `h / 2` disjoint transpositions, and conjugating a pairing by a permutation of the kept
half-edges, extended by the identity on the other half-edges, conjugates its induced matching
(`induced_conj`). Hence every pairing of the kept half-edges is induced by equally many pairings,
and the pairing count on the kept half-edges gives the matching bound of `pairing lem::cycles`
(`matchBound`): `w` given disjoint pairs of kept half-edges are all matched by the induced
matching with probability at most `∏_{i < w} 1/(h - 2i - 1)`.
-/

namespace GraphLinear.Pairing

open Finset HEGraph

section Conjugate

variable {α : Type*}

/-- Conjugation of pairings is an action. -/
theorem conj_mul (τ₁ τ₂ : Equiv.Perm α) (σ : Pairing α) :
    conj (τ₁ * τ₂) σ = conj τ₁ (conj τ₂ σ) :=
  Subtype.ext (by simp only [conj, mul_inv_rev, mul_assoc])

/-- Conjugation by the identity is the identity. -/
theorem conj_one (σ : Pairing α) : conj 1 σ = σ :=
  Subtype.ext (by simp [conj])

variable [Fintype α] [DecidableEq α]

/-- A pairing of a set with `M` elements is a product of `M / 2` disjoint transpositions. -/
theorem cycleType_pairing (μ : Pairing α) :
    μ.1.cycleType = Multiset.replicate (Fintype.card α / 2) 2 := by
  have hsq : μ.1 ^ 2 = 1 := Equiv.ext fun z => by
    rw [sq, Equiv.Perm.mul_apply, (μ.2 z).1, Equiv.Perm.one_apply]
  have hmem : ∀ n ∈ μ.1.cycleType, n = 2 := fun n hn => by
    have h1 := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hsq)
    have h2 := Nat.le_of_dvd two_pos h1
    have h3 := Equiv.Perm.two_le_of_mem_cycleType hn
    omega
  have hsupp : μ.1.support = univ :=
    eq_univ_of_forall fun z => Equiv.Perm.mem_support.mpr (μ.2 z).2
  have hrep := Multiset.eq_replicate_of_mem hmem
  have hsum := Equiv.Perm.sum_cycleType μ.1
  rw [hsupp, card_univ, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [hrep]
  congr 1
  omega

/-- Two pairings of a finite set are conjugate. -/
theorem exists_conj_eq (μ ν : Pairing α) : ∃ τ : Equiv.Perm α, conj τ μ = ν := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_pairing μ).trans (cycleType_pairing ν).symm))
  exact ⟨τ, Subtype.ext hτ⟩

/-- The uniform pairing law as a count, for any decidability instance of the event. -/
theorem pairProb_eq (E : Pairing α → Prop) [DecidablePred E] :
    pairProb E = (#(univ.filter E) : ℝ) / Fintype.card (Pairing α) := by
  unfold pairProb
  congr

end Conjugate

section Induced

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- The kept half-edges: the half-edges at vertices of degree other than two. -/
abbrev KeptHalf (d : V → ℕ) := {x : Half d // d x.1 ≠ 2}

omit [DecidableEq V] in
/-- There are `keptMass d` kept half-edges. -/
theorem card_keptHalf : Fintype.card (KeptHalf d) = keptMass d :=
  Fintype.card_subtype _

/-- A half-edge lies at a kept vertex of the multigraph of a pairing exactly when its vertex has
degree other than two. -/
theorem kept_vtx_iff (σ : Pairing (Half d)) (x : Half d) :
    (configHE σ).Kept ((configHE σ).vtx x) ↔ d x.1 ≠ 2 := by
  have h0 : 0 < d x.1 := Fin.pos x.2
  show (configHE σ).degree x.1 ≠ 0 ∧ (configHE σ).degree x.1 ≠ 2 ↔ _
  rw [configHE_degree]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The induced matching of the kept half-edges, as a permutation. -/
noncomputable def inducedPerm (σ : Pairing (Half d)) : Equiv.Perm (KeptHalf d) where
  toFun x := ⟨(configHE σ).suppressOpp x.1,
    (kept_vtx_iff σ _).mp ((configHE σ).kept_suppressOpp ((kept_vtx_iff σ _).mpr x.2))⟩
  invFun x := ⟨(configHE σ).suppressOpp x.1,
    (kept_vtx_iff σ _).mp ((configHE σ).kept_suppressOpp ((kept_vtx_iff σ _).mpr x.2))⟩
  left_inv x :=
    Subtype.ext ((configHE σ).suppressOpp_suppressOpp ((kept_vtx_iff σ _).mpr x.2))
  right_inv x :=
    Subtype.ext ((configHE σ).suppressOpp_suppressOpp ((kept_vtx_iff σ _).mpr x.2))

/-- The induced matching of a pairing: the pairing of the kept half-edges that matches the two
ends of each path through vertices of degree two. -/
noncomputable def induced (σ : Pairing (Half d)) : Pairing (KeptHalf d) :=
  ⟨inducedPerm σ, fun x => ⟨(inducedPerm σ).left_inv x, fun e =>
    (configHE σ).suppressOpp_ne ((kept_vtx_iff σ _).mpr x.2) (congrArg Subtype.val e)⟩⟩

theorem induced_apply (σ : Pairing (Half d)) (x : KeptHalf d) :
    ((induced σ).1 x).1 = (configHE σ).suppressOpp x.1 := rfl

/-- Conjugating a pairing by a permutation of the kept half-edges, extended by the identity on
the other half-edges, conjugates its induced matching. -/
theorem induced_conj (σ : Pairing (Half d)) (τ : Equiv.Perm (KeptHalf d)) :
    induced (conj (Equiv.Perm.ofSubtype τ) σ) = conj τ (induced σ) := by
  have hfix : ∀ z : Half d, d z.1 = 2 → Equiv.Perm.ofSubtype τ z = z := fun z hz =>
    Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hz)
  refine Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)
  obtain ⟨y, rfl⟩ := τ.surjective x
  rw [induced_apply, ← Equiv.Perm.ofSubtype_apply_coe τ y,
    suppressOpp_conj σ _ hfix ((kept_vtx_iff σ _).mpr y.2)]
  show _ = (τ ((induced σ).1 (τ⁻¹ (τ y)))).1
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← Equiv.Perm.ofSubtype_apply_coe]
  rfl

/-- Every pairing of the kept half-edges is induced by equally many pairings. -/
theorem card_induced_eq (μ ν : Pairing (KeptHalf d)) :
    #(univ.filter fun σ : Pairing (Half d) => induced σ = μ) =
      #(univ.filter fun σ : Pairing (Half d) => induced σ = ν) := by
  obtain ⟨τ, hτ⟩ := exists_conj_eq μ ν
  have hinv : (Equiv.Perm.ofSubtype τ)⁻¹ = Equiv.Perm.ofSubtype τ⁻¹ :=
    (map_inv Equiv.Perm.ofSubtype τ).symm
  refine card_nbij' (conj (Equiv.Perm.ofSubtype τ)) (conj (Equiv.Perm.ofSubtype τ)⁻¹)
    (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ _ => ?_) (fun σ _ => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [induced_conj, hσ, hτ]
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [hinv, induced_conj, hσ, ← hτ, ← conj_mul, inv_mul_cancel, conj_one]
  · rw [← conj_mul, inv_mul_cancel, conj_one]
  · rw [← conj_mul, mul_inv_cancel, conj_one]

end Induced

/-- `CycleSteps.matchBound`: in the uniform pairing, `w` given disjoint pairs `(a_i, c_i)` of
kept half-edges are all matched by the induced matching with probability at most
`∏_{i < w} 1/(h - 2i - 1)`, where `h` is the number of kept half-edges. -/
theorem matchBound {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) : MatchBound d := by
  intro w a c hinj ha hc
  set a' : Fin w → KeptHalf d := fun i => ⟨a i, ha i⟩
  set c' : Fin w → KeptHalf d := fun i => ⟨c i, hc i⟩
  have hinj' : Function.Injective (Sum.elim a' c') := by
    intro s t hst
    refine hinj ?_
    cases s <;> cases t <;> exact congrArg Subtype.val hst
  have h2w : 2 * w ≤ keptMass d := by
    have := Fintype.card_le_of_injective _ hinj'
    rw [Fintype.card_sum, Fintype.card_fin, card_keptHalf] at this
    omega
  set F : Pairing (KeptHalf d) → ℕ :=
    fun μ => #(univ.filter fun σ : Pairing (Half d) => induced σ = μ)
  set S := univ.filter fun μ : Pairing (KeptHalf d) => ∀ i, μ.1 (a' i) = c' i with hS
  have hE : #(univ.filter fun σ : Pairing (Half d) =>
      ∀ i, (configHE σ).suppressOpp (a i) = c i) = ∑ μ ∈ S, F μ := by
    rw [card_eq_sum_card_fiberwise (f := induced) (t := S) fun σ hσ => ?_]
    · refine sum_congr rfl fun μ hμ => ?_
      rw [filter_filter]
      refine congrArg card (filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩)
      have := (mem_filter.mp hμ).2 i
      rw [← h] at this
      exact congrArg Subtype.val this
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hS] at hσ ⊢
      exact fun i => Subtype.ext (hσ i)
  have hP : Fintype.card (Pairing (Half d)) = ∑ μ, F μ := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := induced) (t := univ)
      fun _ _ => mem_coe.mpr (mem_univ _)]
  have hcount := pairCount (α := KeptHalf d) a' c' hinj'
  rw [card_keptHalf, ← hS] at hcount
  have hfac : ∀ i ∈ range w, ((keptMass d - 2 * i - 1 : ℕ) : ℝ) = (keptMass d : ℝ) - 2 * i - 1 :=
    fun i hi => by
      have := mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  have hpos : ∀ i ∈ range w, (0 : ℝ) < (keptMass d : ℝ) - 2 * i - 1 := fun i hi => by
    rw [← hfac i hi]
    have := mem_range.mp hi
    exact_mod_cast (by omega : 0 < keptMass d - 2 * i - 1)
  have hRHS : ∏ i ∈ range w, 1 / ((keptMass d : ℝ) - 2 * i - 1) =
      1 / ((∏ i ∈ range w, (keptMass d - 2 * i - 1) : ℕ) : ℝ) := by
    rw [prod_div_distrib, prod_const_one, Nat.cast_prod, prod_congr rfl hfac]
  have hnonneg : 0 ≤ ∏ i ∈ range w, 1 / ((keptMass d : ℝ) - 2 * i - 1) :=
    prod_nonneg fun i hi => (one_div_pos.mpr (hpos i hi)).le
  rw [pairProb_eq]
  rcases isEmpty_or_nonempty (Pairing (KeptHalf d)) with hK | hne
  · have h0 : Fintype.card (Pairing (Half d)) = 0 := by
      rw [hP, univ_eq_empty, sum_empty]
    rw [h0, Nat.cast_zero, div_zero]
    exact hnonneg
  obtain ⟨μ₀⟩ := hne
  have hconst : ∀ μ, F μ = F μ₀ := fun μ => card_induced_eq μ μ₀
  rw [sum_congr rfl fun μ _ => hconst μ, sum_const, smul_eq_mul] at hE hP
  rw [hE, hP, card_univ, ← hcount, hRHS]
  rcases Nat.eq_zero_or_pos (F μ₀) with hF0 | hF0
  · rw [hF0, mul_zero, Nat.cast_zero, zero_div]
    rw [← hRHS]
    exact hnonneg
  have hPK : 0 < Fintype.card (Pairing (KeptHalf d)) := Fintype.card_pos_iff.mpr ⟨μ₀⟩
  rw [← hcount] at hPK
  have hS0 : 0 < #S := Nat.pos_of_mul_pos_right hPK
  have hQ0 : 0 < ∏ i ∈ range w, (keptMass d - 2 * i - 1) := Nat.pos_of_mul_pos_left hPK
  refine le_of_eq ?_
  push_cast
  have h1 : (#S : ℝ) ≠ 0 := by exact_mod_cast hS0.ne'
  have h2 : (F μ₀ : ℝ) ≠ 0 := by exact_mod_cast hF0.ne'
  have h3 : ((∏ i ∈ range w, (keptMass d - 2 * i - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hQ0.ne'
  push_cast at h3
  field_simp

end GraphLinear.Pairing
