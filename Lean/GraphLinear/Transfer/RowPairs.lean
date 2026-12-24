import GraphLinear.Transfer.Rows

/-!
# Collisions of good rows along a pairing (`anchors prop::transfer`, step X7)

Given the requirements of all rows, a fixed list of vertex-disjoint pairs of active vertices
collides with good first rows with probability at most `β` per pair: the indicator factorizes
over the disjoint blocks `row v ∪ row w` of the pairs `(v, w)` and the rows of the other active
vertices (`RowPairs.expect_okOn_pairInd_le`), and for one pair the average over the row of `v`
of the event "good and colliding" is at most `β` times the probability of the requirement of
`v`, whatever the other rows (`RowPairs.expect_pair_le`). A union over the at most `n^(2 a)`
lists of `a` pairs gives `Rows.expect_paired_le`.
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials
open scoped Classical

noncomputable section

variable {n : ℕ}

namespace RowPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator that every pair of a list has a good first row colliding with the second. -/
def pairInd (R : Rows ι n) (prs : List (Fin n × Fin n)) (y : ι → Bool) : ℝ :=
  (prs.map fun p => (R.good p.1 ∩ R.coll p.1 p.2).indicator (1 : (ι → Bool) → ℝ) y).prod

/-- The indicator that the rows of the vertices of `U` meet their requirements. -/
def okOn (R : Rows ι n) (U : Finset (Fin n)) (y : ι → Bool) : ℝ :=
  ∏ v ∈ U, (R.ok v).indicator (1 : (ι → Bool) → ℝ) y

omit [Fintype ι] [DecidableEq ι] in
theorem pairInd_nonneg (R : Rows ι n) (prs : List (Fin n × Fin n)) (y : ι → Bool) :
    0 ≤ pairInd R prs y := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact indicator_one_nonneg _ _

omit [Fintype ι] [DecidableEq ι] in
theorem okOn_nonneg (R : Rows ι n) (U : Finset (Fin n)) (y : ι → Bool) : 0 ≤ okOn R U y :=
  Finset.prod_nonneg fun _ _ => indicator_one_nonneg _ _

theorem expect_nonneg {θ : ι → ℝ} (hθ : IsRates θ) {f : (ι → Bool) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ expect θ f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg hθ y) (hf y)

variable {R : Rows ι n} {θ : ι → ℝ} {δ β : ℝ}

theorem row_disjoint (hR : R.Valid θ δ β) {v w : Fin n} (hv : v ∈ R.act) (hw : w ∈ R.act)
    (h : v ≠ w) : Disjoint (R.row v : Set ι) (R.row w) :=
  hR.disj hv hw h

/-- Goodness of `v` and its collision with `w` are events of the two rows. -/
theorem detBy_goodColl (hR : R.Valid θ δ β) {v w : Fin n} (hv : v ∈ R.act) (hw : w ∈ R.act) :
    DetBy (↑(R.row v) ∪ ↑(R.row w)) (· ∈ R.good v ∩ R.coll v w) := by
  intro x x' h
  have h1 : (x ∈ R.good v) = (x' ∈ R.good v) :=
    hR.good_det v hv x x' fun i hi => h i (Or.inl hi)
  have h2 : (x ∈ R.coll v w) = (x' ∈ R.coll v w) := hR.coll_det v hv w hw x x' h
  show (x ∈ R.good v ∧ x ∈ R.coll v w) = (x' ∈ R.good v ∧ x' ∈ R.coll v w)
  rw [h1, h2]

/-- The requirements of the vertices of `U` are an event of their rows. -/
theorem detBy_okOn (hR : R.Valid θ δ β) {U : Finset (Fin n)} (hU : U ⊆ R.act) :
    DetBy {i | ∃ v ∈ U, i ∈ R.row v} (okOn R U) := by
  intro x x' h
  exact Finset.prod_congr rfl fun v hv =>
    detBy_indicator (hR.ok_det v (hU hv)) x x' fun i hi => h i ⟨v, hv, hi⟩

/-- The collisions along a list of pairs of vertices of `U` are an event of the rows of `U`. -/
theorem detBy_pairInd (hR : R.Valid θ δ β) {U : Finset (Fin n)} (hU : U ⊆ R.act)
    {prs : List (Fin n × Fin n)} (hmem : ∀ p ∈ prs, p.1 ∈ U ∧ p.2 ∈ U) :
    DetBy {i | ∃ v ∈ U, i ∈ R.row v} (pairInd R prs) := by
  intro x x' h
  unfold pairInd
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, h2⟩ := hmem p hp
  exact detBy_indicator (detBy_goodColl hR (hU h1) (hU h2)) x x' fun i hi =>
    hi.elim (fun hi => h i ⟨p.1, h1, hi⟩) (fun hi => h i ⟨p.2, h2, hi⟩)

/-- The requirements of the vertices of `U ⊆ act` are independent. -/
theorem expect_okOn (hR : R.Valid θ δ β) {U : Finset (Fin n)} (hU : U ⊆ R.act) :
    expect θ (okOn R U) = ∏ v ∈ U, prob θ (R.ok v) :=
  expect_prod_of_disjoint θ U (fun v => (R.row v : Set ι)) (hR.disj.subset (by exact_mod_cast hU))
    (fun v => (R.ok v).indicator 1) (fun v hv => detBy_indicator (hR.ok_det v (hU hv)))

/-- **One pair**: the rows of `v` and `w` meet their requirements and the row of `v` is good
and collides with the row of `w` with probability at most `β P(ok v) P(ok w)`. -/
theorem expect_pair_le (hθ : IsRates θ) (hR : R.Valid θ δ β) {v w : Fin n} (hv : v ∈ R.act)
    (hw : w ∈ R.act) (hvw : v ≠ w) :
    expect θ (fun y => (R.ok v).indicator 1 y * (R.ok w).indicator 1 y *
        (R.good v ∩ R.coll v w).indicator (1 : (ι → Bool) → ℝ) y) ≤
      β * prob θ (R.ok v) * prob θ (R.ok w) := by
  have hdet : DetBy (↑(R.row v) : Set ι)ᶜ ((R.ok w).indicator (1 : (ι → Bool) → ℝ)) :=
    detBy_indicator ((hR.ok_det w hw).mono (row_disjoint hR hw hv hvw.symm).subset_compl_right)
  have e : (fun y => (R.ok v).indicator (1 : (ι → Bool) → ℝ) y * (R.ok w).indicator 1 y *
      (R.good v ∩ R.coll v w).indicator 1 y) = fun y => (R.ok w).indicator 1 y *
        (R.ok v ∩ R.good v ∩ R.coll v w).indicator (1 : (ι → Bool) → ℝ) y := by
    funext y
    by_cases h1 : y ∈ R.ok v <;> by_cases h2 : y ∈ R.ok w <;> by_cases h3 : y ∈ R.good v <;>
      by_cases h4 : y ∈ R.coll v w <;> simp [h1, h2, h3, h4]
  rw [e, ← expect_condExpect θ (R.row v)]
  have hpt : ∀ x, condExpect θ (R.row v) (fun y => (R.ok w).indicator 1 y *
      (R.ok v ∩ R.good v ∩ R.coll v w).indicator (1 : (ι → Bool) → ℝ) y) x ≤
        (R.ok w).indicator 1 x * (β * prob θ (R.ok v)) := by
    intro x
    rw [condExpect_mul_of_detBy θ _ hdet]
    exact mul_le_mul_of_nonneg_left (hR.coll_le v hv w hw hvw x) (indicator_one_nonneg _ _)
  refine (wexpect_mono (weight_nonneg hθ) hpt).trans_eq ?_
  rw [show prob θ (R.ok w) = expect θ ((R.ok w).indicator 1) from rfl]
  unfold Trials.expect wexpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **A fixed pairing**: for a pairing of vertices of `U ⊆ act`, the requirements of the rows of
`U` hold and every pair has a good first row colliding with the second with probability at most
`β` to the number of pairs times the probability of the requirements. -/
theorem expect_okOn_pairInd_le (hθ : IsRates θ) (hβ : 0 ≤ β) (hR : R.Valid θ δ β) :
    ∀ (prs : List (Fin n × Fin n)) (U : Finset (Fin n)), U ⊆ R.act → Refine.IsPairing prs →
      (∀ p ∈ prs, p.1 ∈ U ∧ p.2 ∈ U) →
      expect θ (fun y => okOn R U y * pairInd R prs y) ≤
        β ^ prs.length * ∏ v ∈ U, prob θ (R.ok v)
  | [], U, hU, _, _ => by
    simp only [pairInd, List.map_nil, List.prod_nil, mul_one, List.length_nil, pow_zero,
      one_mul]
    exact (expect_okOn hR hU).le
  | p :: rest, U, hU, hp, hmem => by
    have hrest : Refine.IsPairing rest := by
      unfold Refine.IsPairing at hp ⊢
      rw [List.flatMap_cons] at hp
      exact hp.of_append_right
    have hp0 : p ∈ p :: rest := List.mem_cons_self
    have hne : p.1 ≠ p.2 := hp.fst_ne_snd hp0
    have hpn : p ∉ rest := (List.nodup_cons.1 hp.nodup).1
    have hfree : ∀ q ∈ rest, ∀ u, (u = q.1 ∨ u = q.2) → u ≠ p.1 ∧ u ≠ p.2 := by
      intro q hq u hu
      have hq' : q ∈ p :: rest := List.mem_cons_of_mem _ hq
      refine ⟨fun h => hpn ?_, fun h => hpn ?_⟩
      · rw [hp.eq_of_common hp0 hq' (Or.inl h) hu]
        exact hq
      · rw [hp.eq_of_common hp0 hq' (Or.inr h) hu]
        exact hq
    obtain ⟨hp1, hp2⟩ := hmem p hp0
    have hp2' : p.2 ∈ U.erase p.1 := Finset.mem_erase.2 ⟨hne.symm, hp2⟩
    have hU' : (U.erase p.1).erase p.2 ⊆ R.act := fun v hv =>
      hU (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
    have hmem' : ∀ q ∈ rest, q.1 ∈ (U.erase p.1).erase p.2 ∧ q.2 ∈ (U.erase p.1).erase p.2 := by
      intro q hq
      have hq' := hmem q (List.mem_cons_of_mem _ hq)
      obtain ⟨a1, a2⟩ := hfree q hq q.1 (Or.inl rfl)
      obtain ⟨b1, b2⟩ := hfree q hq q.2 (Or.inr rfl)
      exact ⟨Finset.mem_erase.2 ⟨a2, Finset.mem_erase.2 ⟨a1, hq'.1⟩⟩,
        Finset.mem_erase.2 ⟨b2, Finset.mem_erase.2 ⟨b1, hq'.2⟩⟩⟩
    have ih := expect_okOn_pairInd_le hθ hβ hR rest _ hU' hrest hmem'
    -- the block of the first pair and the rows of the other vertices
    have hsplit : (fun y => okOn R U y * pairInd R (p :: rest) y) = fun y =>
        ((R.ok p.1).indicator 1 y * (R.ok p.2).indicator 1 y *
          (R.good p.1 ∩ R.coll p.1 p.2).indicator (1 : (ι → Bool) → ℝ) y) *
        (okOn R ((U.erase p.1).erase p.2) y * pairInd R rest y) := by
      funext y
      unfold okOn
      rw [← Finset.mul_prod_erase U _ hp1, ← Finset.mul_prod_erase (U.erase p.1) _ hp2']
      simp only [pairInd, List.map_cons, List.prod_cons]
      ring
    have hF1 : DetBy (↑(R.row p.1) ∪ ↑(R.row p.2)) (fun y =>
        (R.ok p.1).indicator (1 : (ι → Bool) → ℝ) y * (R.ok p.2).indicator 1 y *
          (R.good p.1 ∩ R.coll p.1 p.2).indicator (1 : (ι → Bool) → ℝ) y) := by
      intro x x' h
      have e1 := detBy_indicator (hR.ok_det p.1 (hU hp1)) x x' fun i hi => h i (Or.inl hi)
      have e2 := detBy_indicator (hR.ok_det p.2 (hU hp2)) x x' fun i hi => h i (Or.inr hi)
      have e3 := detBy_indicator (detBy_goodColl hR (hU hp1) (hU hp2)) x x' h
      simp only [e1, e2, e3]
    have hF2 : DetBy {i | ∃ v ∈ (U.erase p.1).erase p.2, i ∈ R.row v} (fun y =>
        okOn R ((U.erase p.1).erase p.2) y * pairInd R rest y) := by
      intro x x' h
      show okOn R _ x * pairInd R rest x = okOn R _ x' * pairInd R rest x'
      rw [detBy_okOn hR hU' x x' h, detBy_pairInd hR hU' hmem' x x' h]
    have hdisj : Disjoint (↑(R.row p.1) ∪ ↑(R.row p.2) : Set ι)
        {i | ∃ v ∈ (U.erase p.1).erase p.2, i ∈ R.row v} := by
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      obtain ⟨v, hv, hiv⟩ := hi'
      have hv2 : v ≠ p.2 := Finset.ne_of_mem_erase hv
      have hv1 : v ≠ p.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      rcases hi with hi | hi
      · exact Set.disjoint_left.1 (row_disjoint hR (hU hp1) (hU' hv) hv1.symm) hi
          (Finset.mem_coe.2 hiv)
      · exact Set.disjoint_left.1 (row_disjoint hR (hU hp2) (hU' hv) hv2.symm) hi
          (Finset.mem_coe.2 hiv)
    have hP : ∀ v, 0 ≤ prob θ (R.ok v) := fun v => prob_nonneg hθ _
    rw [hsplit, expect_mul_of_disjoint θ hdisj hF1 hF2]
    calc _ ≤ (β * prob θ (R.ok p.1) * prob θ (R.ok p.2)) *
          (β ^ rest.length * ∏ v ∈ (U.erase p.1).erase p.2, prob θ (R.ok v)) :=
          mul_le_mul (expect_pair_le hθ hR (hU hp1) (hU hp2) hne) ih
            (expect_nonneg hθ fun y => mul_nonneg (okOn_nonneg R _ y) (pairInd_nonneg R _ y))
            (mul_nonneg (mul_nonneg hβ (hP _)) (hP _))
      _ = _ := by
        rw [List.length_cons, ← Finset.mul_prod_erase U _ hp1,
          ← Finset.mul_prod_erase (U.erase p.1) _ hp2']
        ring

end RowPairs

namespace Rows

open RowPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Rows ι n}

/-- **Step X7 (collisions of good rows)**: given the requirements of all rows, `a`
vertex-disjoint ordered pairs with a good first row collide with probability at most
`(n² + 1)^a β^a` (the choice of the pairs included). -/
theorem expect_paired_le {θ : ι → ℝ} (hθ : IsRates θ) {δ β : ℝ} (hβ : 0 ≤ β)
    (hR : R.Valid θ δ β) (a : ℕ) :
    expect θ (fun y => R.okAll y * (R.Paired a).indicator 1 y) ≤
      (((n : ℝ) ^ 2 + 1) ^ a * β ^ a) * expect θ R.okAll := by
  -- the lists of `a` pairs that are pairings of active vertices
  set F := (univ : Finset (Fin a → Fin n × Fin n)).filter fun f =>
    Refine.IsPairing (List.ofFn f) ∧ ∀ p ∈ List.ofFn f, p.1 ∈ R.act ∧ p.2 ∈ R.act with hF
  have hpt : ∀ y, R.okAll y * (R.Paired a).indicator 1 y ≤
      ∑ f ∈ F, okOn R R.act y * pairInd R (List.ofFn f) y := by
    intro y
    have hnn : ∀ f ∈ F, 0 ≤ okOn R R.act y * pairInd R (List.ofFn f) y :=
      fun f _ => mul_nonneg (okOn_nonneg R _ y) (pairInd_nonneg R _ y)
    by_cases hy : y ∈ R.Paired a
    · rw [ind_one_of_mem hy, mul_one]
      obtain ⟨prs, hlen, hpair, hall⟩ := hy
      subst hlen
      have hf : List.ofFn prs.get = prs := List.ofFn_get prs
      have hmem : prs.get ∈ F := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hf]
        exact ⟨hpair, fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hmem)
      have h1 : pairInd R (List.ofFn prs.get) y = 1 := by
        rw [hf]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact ind_one_of_mem ⟨(hall p hp).2.2.1, (hall p hp).2.2.2⟩
      rw [h1, mul_one]
      exact le_rfl
    · rw [ind_one_of_not_mem hy, mul_zero]
      exact Finset.sum_nonneg hnn
  have hterm : ∀ f ∈ F, expect θ (fun y => okOn R R.act y * pairInd R (List.ofFn f) y) ≤
      β ^ a * expect θ R.okAll := by
    intro f hf
    obtain ⟨hpair, hall⟩ := (Finset.mem_filter.1 hf).2
    have h := expect_okOn_pairInd_le hθ hβ hR (List.ofFn f) R.act subset_rfl hpair hall
    rw [List.length_ofFn] at h
    rw [expect_okAll hR]
    exact h
  have hsum : expect θ (fun y => ∑ f ∈ F, okOn R R.act y * pairInd R (List.ofFn f) y) =
      ∑ f ∈ F, expect θ (fun y => okOn R R.act y * pairInd R (List.ofFn f) y) := by
    unfold Trials.expect wexpect
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hcard : (#F : ℝ) ≤ ((n : ℝ) ^ 2 + 1) ^ a := by
    have h1 : #F ≤ (n * n) ^ a := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have h2 : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      push_cast
      nlinarith
    calc (#F : ℝ) ≤ (((n * n) ^ a : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (((n * n : ℕ) : ℝ)) ^ a := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 a
  have hE := expect_okAll_nonneg (R := R) hθ
  have hβa : 0 ≤ β ^ a := pow_nonneg hβ a
  calc expect θ (fun y => R.okAll y * (R.Paired a).indicator 1 y)
      ≤ expect θ (fun y => ∑ f ∈ F, okOn R R.act y * pairInd R (List.ofFn f) y) :=
        wexpect_mono (weight_nonneg hθ) hpt
    _ = ∑ f ∈ F, expect θ (fun y => okOn R R.act y * pairInd R (List.ofFn f) y) := hsum
    _ ≤ ∑ _f ∈ F, β ^ a * expect θ R.okAll := Finset.sum_le_sum hterm
    _ = #F * (β ^ a * expect θ R.okAll) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ 2 + 1) ^ a * (β ^ a * expect θ R.okAll) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hβa hE)
    _ = _ := by ring

end Rows

end

end Transfer

end GraphLinear
