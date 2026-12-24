import GraphLinear.Refine.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact cancellation for two vertices with equal colours after two rounds

Fix distinct vertices `x`, `y` and write `G - {x, y}` for the graph on the other vertices. The
degree of a vertex `u ≠ x, y` in `G` is its degree in `G - {x, y}` plus its edges to `x` and
`y`. If `x` and `y` have the same colour after two full rounds from the constant colouring, they
have the same degree and, for every `j`, the same number of neighbours of degree `j`. The edge
`xy` and the common neighbours cancel, and a vertex of degree `k` in `G - {x, y}` adjacent to
exactly one of `x`, `y` has degree `k + 1` in `G`. Hence for every exposed degree class
`B = {u ≠ x, y : deg_{G - {x, y}} u = k}`
`∑_{u ∈ B} (1{xu ∈ E} - 1{yu ∈ E}) = 0` (refinement prop::two_rounds, step 2).
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {G : Graph n} {x y : Fin n}

/-- The vertices other than `x` and `y`. -/
def others (x y : Fin n) : Finset (Fin n) := ({x, y} : Finset (Fin n))ᶜ

@[simp] theorem mem_others {u : Fin n} : u ∈ others x y ↔ u ≠ x ∧ u ≠ y := by
  simp [others]

/-- There are `n - 2` vertices other than two distinct vertices. -/
theorem card_others (hxy : x ≠ y) : #(others x y) = n - 2 := by
  rw [others, card_compl, card_pair hxy, Fintype.card_fin]

open Classical in
/-- The edge indicator of the pair `u v` as an integer. -/
noncomputable def edgeInd (G : Graph n) (u v : Fin n) : ℤ := if G.Adj u v then 1 else 0

theorem edgeInd_comm (G : Graph n) (u v : Fin n) : edgeInd G u v = edgeInd G v u := by
  by_cases h : G.Adj u v
  · simp [edgeInd, h, h.symm]
  · have h' : ¬ G.Adj v u := fun h' => h h'.symm
    simp [edgeInd, h, h']

@[simp] theorem edgeInd_self (G : Graph n) (u : Fin n) : edgeInd G u u = 0 := by
  simp [edgeInd]

open Classical in
/-- The degree of `u` in `G - {x, y}`: the number of its neighbours other than `x` and `y`. -/
noncomputable def degOff (G : Graph n) (x y u : Fin n) : ℕ := #((others x y).filter (G.Adj u))

/-- The signed count of the class `k` of a labelling `κ` of the vertices other than `x`, `y`:
the number of its vertices adjacent to `x` minus the number adjacent to `y`. -/
noncomputable def classSum (G : Graph n) (x y : Fin n) (κ : Fin n → ℕ) (k : ℕ) : ℤ :=
  ∑ u ∈ (others x y).filter (κ · = k), (edgeInd G x u - edgeInd G y u)

/-- The degree is the sum of the edge indicators. -/
theorem deg_eq_sum (G : Graph n) (v : Fin n) : (deg G v : ℤ) = ∑ w, edgeInd G v w := by
  classical
  rw [deg, nbrs, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w <;> simp [edgeInd, h]

/-- The degree in `G - {x, y}` is the sum of the edge indicators to the other vertices. -/
theorem degOff_eq_sum (G : Graph n) (x y u : Fin n) :
    (degOff G x y u : ℤ) = ∑ w ∈ others x y, edgeInd G u w := by
  classical
  rw [degOff, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj u w <;> simp [edgeInd, h]

/-- A sum over all vertices splits into the terms of `x`, of `y` and of the other vertices. -/
theorem sum_univ_eq_add (hxy : x ≠ y) (f : Fin n → ℤ) :
    ∑ w, f w = f x + f y + ∑ w ∈ others x y, f w := by
  rw [← sum_compl_add_sum ({x, y} : Finset (Fin n)) f, sum_pair hxy, others]
  ring

/-- The degree of a vertex other than `x`, `y` is its degree in `G - {x, y}` plus its edges to
`x` and `y`. -/
theorem deg_eq_degOff_add (hxy : x ≠ y) {u : Fin n} :
    (deg G u : ℤ) = degOff G x y u + edgeInd G x u + edgeInd G y u := by
  rw [deg_eq_sum, sum_univ_eq_add hxy, degOff_eq_sum, edgeInd_comm G u x, edgeInd_comm G u y]
  ring

/-- The number of neighbours of `v` of degree `j` as a sum of edge indicators. -/
theorem card_nbrs_filter_deg (G : Graph n) (v : Fin n) (j : ℕ) :
    (#((nbrs G v).filter (deg G · = j)) : ℤ) =
      ∑ u, edgeInd G v u * (if deg G u = j then 1 else 0) := by
  classical
  rw [nbrs, filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases ha : G.Adj v u <;> by_cases hd : deg G u = j <;> simp [edgeInd, ha, hd]

/-- Equal colours after two rounds give the same number of neighbours of every degree. -/
theorem card_nbrs_filter_deg_eq (h : rounds G 2 x = rounds G 2 y) (j : ℕ) :
    #((nbrs G x).filter (deg G · = j)) = #((nbrs G y).filter (deg G · = j)) := by
  by_cases hj : ∃ w, deg G w = j
  · obtain ⟨w, hw⟩ := hj
    have hf : ∀ v, (nbrs G v).filter (deg G · = j) =
        (nbrs G v).filter (rounds G 1 · = rounds G 1 w) := fun v =>
      filter_congr fun u _ => by rw [rounds_one_eq_iff, hw]
    rw [hf, hf]
    exact card_filter_eq_of_refine_eq h (rounds G 1 w)
  · push Not at hj
    have he : ∀ v, (nbrs G v).filter (deg G · = j) = ∅ := fun v =>
      filter_eq_empty_iff.mpr fun u _ => hj u
    rw [he, he]

/-- Exact cancellation (refinement prop::two_rounds, step 2): if two distinct vertices `x`, `y`
have the same colour after two rounds, then in every degree class of `G - {x, y}` the number of
neighbours of `x` equals the number of neighbours of `y`. -/
theorem classSum_degOff_eq_zero (hxy : x ≠ y) (h : rounds G 2 x = rounds G 2 y) (k : ℕ) :
    classSum G x y (degOff G x y) k = 0 := by
  have hdeg : deg G x = deg G y := (rounds_one_eq_iff G x y).mp (eq_of_rounds_succ_eq h)
  have hc : (∑ u, edgeInd G x u * (if deg G u = k + 1 then 1 else 0)) =
      ∑ u, edgeInd G y u * (if deg G u = k + 1 then 1 else 0) := by
    rw [← card_nbrs_filter_deg, ← card_nbrs_filter_deg, card_nbrs_filter_deg_eq h]
  rw [sum_univ_eq_add hxy, sum_univ_eq_add hxy, edgeInd_self, edgeInd_self,
    edgeInd_comm G y x, hdeg] at hc
  have key : ∀ u ∈ others x y,
      (edgeInd G x u - edgeInd G y u) * (if degOff G x y u = k then 1 else 0) =
        (edgeInd G x u - edgeInd G y u) * (if deg G u = k + 1 then 1 else 0) := by
    intro u _
    have hd := deg_eq_degOff_add (G := G) (u := u) hxy
    unfold edgeInd at hd ⊢
    by_cases hx : G.Adj x u <;> by_cases hy : G.Adj y u <;> simp only [hx, hy, ite_true,
      ite_false] at hd ⊢ <;> split_ifs <;> omega
  rw [classSum, sum_filter]
  calc ∑ u ∈ others x y, (if degOff G x y u = k then edgeInd G x u - edgeInd G y u else 0)
      = ∑ u ∈ others x y,
          (edgeInd G x u - edgeInd G y u) * (if degOff G x y u = k then 1 else 0) :=
        sum_congr rfl fun u _ => by split_ifs <;> ring
    _ = ∑ u ∈ others x y,
          (edgeInd G x u - edgeInd G y u) * (if deg G u = k + 1 then 1 else 0) :=
        sum_congr rfl key
    _ = 0 := by
        simp only [sub_mul, sum_sub_distrib]
        linarith

end GraphLinear.Refine
