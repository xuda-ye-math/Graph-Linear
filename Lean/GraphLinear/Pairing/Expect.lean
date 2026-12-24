import GraphLinear.Pairing.Config

/-!
# Expected loops and parallel pairs in the configuration model

The pairings of a finite set `α` with `M` elements that contain `w` given disjoint pairs number
`P / ∏_{i < w} (M - 2i - 1)`, where `P` is the number of all pairings (`PairCount α`). From this
count with `w = 1` and `w = 2`, the expected number of loop half-edges of the uniform pairing on
the half-edges of `d` is `∑_v d_v (d_v - 1) / (M - 1)` and the expected number of parallel pairs
is `∑_{u ≠ w} d_u (d_u - 1) d_w (d_w - 1) / ((M - 1)(M - 3))` (`pairing lem::simple`).
-/

namespace GraphLinear.Pairing

open Finset

/-- The count of the pairings of `α` that contain `w` given disjoint pairs `(a_i, c_i)`: their
number times `∏_{i < w} (M - 2i - 1)` is the number of all pairings, `M = |α|`. -/
def PairCount (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ {w : ℕ} (a c : Fin w → α), Function.Injective (Sum.elim a c) →
    #(univ.filter fun σ : Pairing α => ∀ i, σ.1 (a i) = c i) *
      ∏ i ∈ range w, (Fintype.card α - 2 * i - 1) = Fintype.card (Pairing α)

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One given pair `(x, y)` with `x ≠ y` is matched in a fraction `1/(M - 1)` of the pairings. -/
theorem PairCount.one (h : PairCount α) {x y : α} (hxy : x ≠ y) :
    #(univ.filter fun σ : Pairing α => σ.1 x = y) * (Fintype.card α - 1) =
      Fintype.card (Pairing α) := by
  have hinj : Function.Injective (Sum.elim ![x] ![y]) := by
    refine Function.Injective.sumElim (fun i j _ => Subsingleton.elim i j)
      (fun i j _ => Subsingleton.elim i j) fun i j => ?_
    simpa [Matrix.cons_val_fin_one] using hxy
  have := h ![x] ![y] hinj
  simpa [Fin.forall_fin_one] using this

/-- Two given disjoint pairs `(x, x')`, `(y, y')` are both matched in a fraction
`1/((M - 1)(M - 3))` of the pairings. -/
theorem PairCount.two (h : PairCount α) {x y x' y' : α} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h1 : x ≠ x') (h2 : x ≠ y') (h3 : y ≠ x') (h4 : y ≠ y') :
    #(univ.filter fun σ : Pairing α => σ.1 x = x' ∧ σ.1 y = y') *
        ((Fintype.card α - 1) * (Fintype.card α - 3)) = Fintype.card (Pairing α) := by
  have hinj : Function.Injective (Sum.elim ![x, y] ![x', y']) := by
    refine Function.Injective.sumElim ?_ ?_ fun i j => ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · fin_cases i <;> fin_cases j <;> simp_all
  have := h ![x, y] ![x', y'] hinj
  have e : Fintype.card α - 2 - 1 = Fintype.card α - 3 := by omega
  simpa [Fin.forall_fin_two, prod_range_succ, e] using this

end Count

section Config

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- There are `d v` half-edges at the vertex `v`. -/
theorem card_filter_fst_eq (v : V) : #(univ.filter fun x : Half d => x.1 = v) = d v := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype v), Fintype.card_fin]

omit [DecidableEq V] in
/-- The number of half-edges is the sum of the degrees. -/
theorem card_half : Fintype.card (Half d) = ∑ v, d v := by
  rw [Fintype.card_sigma]
  simp

omit [DecidableEq V] in
/-- A sum over the half-edges of a function of their vertex. -/
theorem sum_half (f : V → ℕ) : ∑ x : Half d, f x.1 = ∑ v, d v * f v := by
  rw [Fintype.sum_sigma]
  simp [sum_const, card_univ, Fintype.card_fin]

/-- The pairings in which the partner of `x` lies at the vertex of `x`, split by the partner. -/
theorem card_filter_loop (x : Half d) :
    #(univ.filter fun σ : Pairing (Half d) => (σ.1 x).1 = x.1) =
      ∑ y ∈ (univ.filter fun y : Half d => y.1 = x.1).erase x,
        #(univ.filter fun σ : Pairing (Half d) => σ.1 x = y) := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Pairing (Half d) => σ.1 x)
    (t := (univ.filter fun y : Half d => y.1 = x.1).erase x) fun σ hσ => ?_]
  · refine sum_congr rfl fun y hy => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (mem_filter.mp (mem_of_mem_erase hy)).2
  · have h1 := (mem_filter.mp (mem_coe.mp hσ)).2
    exact mem_coe.mpr (mem_erase.mpr ⟨(σ.2 x).2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩)

/-- Expected loops (`pairing lem::simple`): from the pairing count, a given half-edge is paired
with a given other half-edge in a fraction `1/(M - 1)` of the pairings, so
`E[#loop half-edges] = ∑_v d_v (d_v - 1)/(M - 1)`. -/
theorem sum_card_loopHalves_of (h : PairCount (Half d)) :
    (∑ σ : Pairing (Half d), #(loopHalves σ)) * (∑ v, d v - 1) =
      (∑ v, d v * (d v - 1)) * Fintype.card (Pairing (Half d)) := by
  have hswap : ∑ σ : Pairing (Half d), #(loopHalves σ) =
      ∑ x : Half d, #(univ.filter fun σ : Pairing (Half d) => (σ.1 x).1 = x.1) := by
    simp only [loopHalves, card_filter]
    exact Finset.sum_comm
  have hcount : ∀ x : Half d, #(univ.filter fun σ : Pairing (Half d) => (σ.1 x).1 = x.1) *
      (∑ v, d v - 1) = (d x.1 - 1) * Fintype.card (Pairing (Half d)) := by
    intro x
    have hone : ∀ y ∈ (univ.filter fun y : Half d => y.1 = x.1).erase x,
        #(univ.filter fun σ : Pairing (Half d) => σ.1 x = y) * (∑ v, d v - 1) =
          Fintype.card (Pairing (Half d)) := fun y hy => by
      rw [← card_half]
      exact h.one (ne_of_mem_erase hy).symm
    rw [card_filter_loop, sum_mul, sum_congr rfl hone, sum_const, smul_eq_mul,
      card_erase_of_mem (by simp), card_filter_fst_eq]
  rw [hswap, sum_mul, sum_congr rfl fun x _ => hcount x, ← sum_mul,
    sum_half (fun v => d v - 1)]

/-- A sum over the ordered pairs of distinct half-edges at a common vertex of a function of that
vertex. -/
theorem sum_pairs_same (g : V → ℕ) :
    ∑ xy : Half d × Half d, (if xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 then g xy.1.1 else 0) =
      ∑ v, d v * (d v - 1) * g v := by
  rw [Fintype.sum_prod_type]
  have hx : ∀ x : Half d, ∑ y : Half d, (if x ≠ y ∧ x.1 = y.1 then g x.1 else 0) =
      (d x.1 - 1) * g x.1 := by
    intro x
    rw [← sum_filter, sum_const, smul_eq_mul]
    have hs : univ.filter (fun y : Half d => x ≠ y ∧ x.1 = y.1) =
        (univ.filter fun y : Half d => y.1 = x.1).erase x := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨Ne.symm h.1, h.2.symm⟩, fun h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    rw [hs, card_erase_of_mem (by simp), card_filter_fst_eq]
  rw [sum_congr rfl fun x _ => hx x, sum_half fun v => (d v - 1) * g v]
  exact sum_congr rfl fun v _ => (mul_assoc _ _ _).symm

/-- The ordered pairs of distinct half-edges at a common vertex other than `u`. -/
def pairsAway (d : V → ℕ) (u : V) : Finset (Half d × Half d) :=
  univ.filter fun xy => xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ xy.1.1 ≠ u

/-- The number of ordered pairs of distinct half-edges at a common vertex other than `u`. -/
theorem card_pairsAway (u : V) : #(pairsAway d u) = ∑ w ∈ univ.erase u, d w * (d w - 1) := by
  have h := sum_pairs_same (d := d) fun w => if w ≠ u then 1 else 0
  rw [pairsAway, card_filter]
  have e1 : ∀ xy : Half d × Half d,
      (if xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ xy.1.1 ≠ u then 1 else 0) =
        (if xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 then (if xy.1.1 ≠ u then 1 else 0) else 0) := by
    intro xy
    by_cases h1 : xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1
    · simp [h1]
    · have h2 : ¬ (xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ xy.1.1 ≠ u) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, h2, ite_false]
  rw [sum_congr rfl fun xy _ => e1 xy, h]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_ne']

/-- The pairings in which two distinct half-edges `x, y` have their partners at a common vertex
other than the vertex of `x`, split by the partners. -/
theorem card_filter_parallel {x y : Half d} (hxy : x ≠ y) :
    #(univ.filter fun σ : Pairing (Half d) =>
        (σ.1 x).1 = (σ.1 y).1 ∧ (σ.1 x).1 ≠ x.1) =
      ∑ xy' ∈ pairsAway d x.1,
        #(univ.filter fun σ : Pairing (Half d) => σ.1 x = xy'.1 ∧ σ.1 y = xy'.2) := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Pairing (Half d) => (σ.1 x, σ.1 y))
    (t := pairsAway d x.1) fun σ hσ => ?_]
  · refine sum_congr rfl fun xy' hxy' => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun σ _ => ⟨fun h => by simpa [Prod.ext_iff] using h.2,
      fun h => ⟨?_, Prod.ext h.1 h.2⟩⟩
    have h' := (mem_filter.mp hxy').2
    rw [h.1, h.2]
    exact ⟨h'.2.1, h'.2.2⟩
  · have h1 := (mem_filter.mp (mem_coe.mp hσ)).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun h => hxy (σ.1.injective h), h1.1, h1.2⟩)

/-- Expected parallel pairs (`pairing lem::simple`): from the pairing count, two given disjoint
pairs of half-edges are both matched in a fraction `1/((M - 1)(M - 3))` of the pairings, so
`E[#parallelPairs] = ∑_{u ≠ w} d_u (d_u - 1) d_w (d_w - 1) / ((M - 1)(M - 3))`. -/
theorem sum_card_parallelPairs_of (h : PairCount (Half d)) :
    (∑ σ : Pairing (Half d), #(parallelPairs σ)) * ((∑ v, d v - 1) * (∑ v, d v - 3)) =
      (∑ u, ∑ w ∈ univ.erase u, d u * (d u - 1) * (d w * (d w - 1))) *
        Fintype.card (Pairing (Half d)) := by
  set P := Fintype.card (Pairing (Half d)) with hP
  have hswap : ∑ σ : Pairing (Half d), #(parallelPairs σ) =
      ∑ xy : Half d × Half d, #(univ.filter fun σ : Pairing (Half d) =>
        xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ (σ.1 xy.1).1 = (σ.1 xy.2).1 ∧
          (σ.1 xy.1).1 ≠ xy.1.1) := by
    simp only [parallelPairs, card_filter]
    exact Finset.sum_comm
  have hterm : ∀ xy : Half d × Half d,
      #(univ.filter fun σ : Pairing (Half d) =>
        xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ (σ.1 xy.1).1 = (σ.1 xy.2).1 ∧
          (σ.1 xy.1).1 ≠ xy.1.1) * ((∑ v, d v - 1) * (∑ v, d v - 3)) =
      (if xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 then #(pairsAway d xy.1.1) else 0) * P := by
    rintro ⟨x, y⟩
    dsimp only
    by_cases hc : x ≠ y ∧ x.1 = y.1
    · rw [ite_eq_left hc]
      have e : (univ.filter fun σ : Pairing (Half d) =>
          x ≠ y ∧ x.1 = y.1 ∧ (σ.1 x).1 = (σ.1 y).1 ∧ (σ.1 x).1 ≠ x.1) =
          univ.filter fun σ : Pairing (Half d) => (σ.1 x).1 = (σ.1 y).1 ∧ (σ.1 x).1 ≠ x.1 :=
        filter_congr fun σ _ => ⟨fun h => h.2.2, fun h => ⟨hc.1, hc.2, h⟩⟩
      have hone : ∀ xy' ∈ pairsAway d x.1,
          #(univ.filter fun σ : Pairing (Half d) => σ.1 x = xy'.1 ∧ σ.1 y = xy'.2) *
            ((∑ v, d v - 1) * (∑ v, d v - 3)) = P := by
        intro xy' hxy'
        have h' := (mem_filter.mp hxy').2
        rw [← card_half]
        refine h.two hc.1 h'.1 ?_ ?_ ?_ ?_
        · intro e
          exact h'.2.2 (by rw [← e])
        · intro e
          exact h'.2.2 (by rw [h'.2.1, ← e])
        · intro e
          exact h'.2.2 (by rw [← e, hc.2])
        · intro e
          exact h'.2.2 (by rw [h'.2.1, ← e, hc.2])
      rw [e, card_filter_parallel hc.1, sum_mul, sum_congr rfl hone, sum_const, smul_eq_mul]
    · rw [ite_eq_right hc, zero_mul]
      have h0 : (univ.filter fun σ : Pairing (Half d) =>
          x ≠ y ∧ x.1 = y.1 ∧ (σ.1 x).1 = (σ.1 y).1 ∧ (σ.1 x).1 ≠ x.1) = ∅ :=
        filter_false_of_mem fun σ _ hσ => hc ⟨hσ.1, hσ.2.1⟩
      rw [h0, card_empty, zero_mul]
  rw [hswap, sum_mul, sum_congr rfl fun xy _ => hterm xy, ← sum_mul,
    sum_pairs_same fun u => #(pairsAway d u)]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [card_pairsAway, mul_sum]

end Config

end GraphLinear.Pairing
