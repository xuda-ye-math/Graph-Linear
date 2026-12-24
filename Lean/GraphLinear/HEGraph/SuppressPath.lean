import GraphLinear.HEGraph.Suppress

/-!
# Suppressed paths

Facts about the traversals of a half-edge multigraph through vertices of degree two
(`kernel def::core`). Every traversal is periodic. Two traversals from kept half-edges that meet
within their suppressed paths are the same traversal. An internal vertex of a suppressed path
determines the path up to reversal. A traversal from a half-edge at a vertex of degree two either
reaches a kept vertex, and then it is part of the suppressed path read backwards from that kept
end, or it never does, and then its vertices have degree two and are closed under taking
neighbours.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The traversal iterates `other ∘ opp`: `k` steps after step `m` is step `k` of the traversal
from `arcSeq x m`. -/
theorem arcSeq_add (x : H) (k m : ℕ) : X.arcSeq x (k + m) = X.arcSeq (X.arcSeq x m) k := by
  induction k with
  | zero => rw [Nat.zero_add, arcSeq_zero]
  | succ k ih => rw [Nat.add_right_comm, arcSeq_succ, ih, arcSeq_succ]

/-- Two traversals that agree after one step agreed before it. -/
theorem arcSeq_succ_inj {x y : H} {i j : ℕ} (h : X.arcSeq x (i + 1) = X.arcSeq y (j + 1)) :
    X.arcSeq x i = X.arcSeq y j :=
  X.opp_injective (X.other_injective h)

/-- Every traversal is periodic: it comes back to its first half-edge. -/
theorem exists_arcSeq_eq_self (x : H) : ∃ p, 0 < p ∧ X.arcSeq x p = x := by
  obtain ⟨i, j, hij, hne⟩ :=
    Function.not_injective_iff.mp (not_injective_infinite_finite (X.arcSeq x))
  have key : ∀ i j, i < j → X.arcSeq x i = X.arcSeq x j → ∃ p, 0 < p ∧ X.arcSeq x p = x := by
    intro i
    induction i with
    | zero => exact fun j hlt h => ⟨j, hlt, h.symm⟩
    | succ i ih =>
      intro j hlt h
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact ih j' (by omega) (X.arcSeq_succ_inj h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt hij
  · exact key j i hlt hij.symm

/-- Two traversals from kept half-edges that meet within their suppressed paths start with the
same half-edge and meet at the same step. -/
theorem arcSeq_eq_arcSeq {x y : H} (hx : X.Kept (X.vtx x)) (hy : X.Kept (X.vtx y)) {i j : ℕ}
    (hi : i ≤ X.suppressLen x) (hj : j ≤ X.suppressLen y) (h : X.arcSeq x i = X.arcSeq y j) :
    x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨h, rfl⟩
    | succ j =>
      have h1 : X.Kept (X.vtx (X.arcSeq y (j + 1))) := by
        rw [← h]
        exact hx
      rw [vtx_arcSeq_succ] at h1
      exact absurd h1 ((X.suppressLen_spec (X.reaches_of_kept hy)).2 j (by omega))
  | succ i ih =>
    cases j with
    | zero =>
      have h1 : X.Kept (X.vtx (X.arcSeq x (i + 1))) := by
        rw [h]
        exact hy
      rw [vtx_arcSeq_succ] at h1
      exact absurd h1 ((X.suppressLen_spec (X.reaches_of_kept hx)).2 i (by omega))
    | succ j =>
      obtain ⟨rfl, rfl⟩ := ih (by omega) (by omega) (X.arcSeq_succ_inj h)
      exact ⟨rfl, rfl⟩

/-- At a vertex of degree two, every half-edge is `a` or `other a`. -/
theorem eq_or_eq_other {a b : H} (hd : X.degree (X.vtx a) = 2) (hv : X.vtx b = X.vtx a) :
    b = a ∨ b = X.other a := by
  by_cases hb : b = a
  · exact Or.inl hb
  · exact Or.inr ((X.other_eq_iff hd).mpr ⟨hv, hb⟩).symm

/-- An internal vertex of a suppressed path determines the path up to reversal: if it is the head
of step `i` of the path from `x` and of step `j` of the path from `y`, then `y = x` and `j = i`,
or `y` is the far end of the path from `x` and `j` is step `i` counted from that end. -/
theorem head_arcSeq_eq_head {x y : H} (hx : X.Kept (X.vtx x)) (hy : X.Kept (X.vtx y)) {i j : ℕ}
    (hi : i < X.suppressLen x) (hj : j < X.suppressLen y)
    (h : X.head (X.arcSeq y j) = X.head (X.arcSeq x i)) :
    (y = x ∧ j = i) ∨ (y = X.suppressOpp x ∧ j = X.suppressLen x - 1 - i) := by
  have hd : X.degree (X.vtx (X.opp (X.arcSeq x i))) = 2 :=
    X.degree_head_eq_two ((X.suppressLen_spec (X.reaches_of_kept hx)).2 i hi)
  rcases X.eq_or_eq_other (b := X.opp (X.arcSeq y j)) hd h with h1 | h1
  · exact Or.inl (X.arcSeq_eq_arcSeq hy hx hj.le hi.le (X.opp_injective h1))
  · right
    rw [← arcSeq_succ] at h1
    have h2 := X.arcSeq_suppressOpp (x := x) (k := X.suppressLen x - (i + 1)) (by omega)
    rw [show X.suppressLen x - (X.suppressLen x - (i + 1)) = i + 1 by omega, ← h1,
      opp_opp] at h2
    obtain ⟨e1, e2⟩ := X.arcSeq_eq_arcSeq (X.kept_suppressOpp hx) hy
      (by rw [X.suppressLen_suppressOpp hx]; omega) hj.le h2
    exact ⟨e1.symm, by omega⟩

/-- A traversal from a half-edge `e` at a vertex that is not kept, if it reaches a kept vertex, is
read backwards from the kept end: the path from `suppressOpp e` is kept at its start, passes through
`opp e` at step `suppressLen e`, and has more internal vertices than that. -/
theorem suppressOpp_of_reaches {e : H} (he : ¬ X.Kept (X.vtx e)) (hr : X.Reaches e) :
    X.Kept (X.vtx (X.suppressOpp e)) ∧ X.arcSeq (X.suppressOpp e) (X.suppressLen e) = X.opp e ∧
      X.suppressLen e < X.suppressLen (X.suppressOpp e) := by
  have hs := X.suppressLen_spec hr
  have hk : X.Kept (X.vtx (X.suppressOpp e)) := hs.1
  have hback : X.arcSeq (X.suppressOpp e) (X.suppressLen e) = X.opp e := by
    rw [X.arcSeq_suppressOpp le_rfl, Nat.sub_self, arcSeq_zero]
  refine ⟨hk, hback, lt_of_not_ge fun hle => ?_⟩
  have h1 := (X.suppressLen_spec (X.reaches_of_kept hk)).1
  rw [X.arcSeq_suppressOpp hle, head_opp] at h1
  rcases Nat.eq_zero_or_pos (X.suppressLen e - X.suppressLen (X.suppressOpp e)) with h0 | hpos
  · rw [h0, arcSeq_zero] at h1
    exact he h1
  · obtain ⟨m, hm⟩ : ∃ m, X.suppressLen e - X.suppressLen (X.suppressOpp e) = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hm, vtx_arcSeq_succ] at h1
    exact hs.2 m (by omega) h1

/-- A traversal that never reaches a kept vertex runs around a cycle of vertices of degree two:
all its vertices have degree two, and the head of every half-edge at one of its vertices is again
one of its vertices. -/
theorem closed_of_not_reaches {e : H} (hr : ¬ X.Reaches e) :
    (∀ k, X.degree (X.vtx (X.arcSeq e k)) = 2) ∧
      ∀ k a, X.vtx a = X.vtx (X.arcSeq e k) → ∃ m, X.head a = X.vtx (X.arcSeq e m) := by
  obtain ⟨p, hp, hpe⟩ := X.exists_arcSeq_eq_self e
  have hper : ∀ k, X.arcSeq e k = X.arcSeq e (k + p - 1 + 1) := fun k => by
    rw [show k + p - 1 + 1 = k + p by omega, arcSeq_add, hpe]
  have hdeg : ∀ k, X.degree (X.vtx (X.arcSeq e k)) = 2 := fun k => by
    rw [hper k, vtx_arcSeq_succ]
    exact X.degree_head_eq_two fun h => hr ⟨_, h⟩
  refine ⟨hdeg, fun k a hv => ?_⟩
  rcases X.eq_or_eq_other (hdeg k) hv with rfl | rfl
  · exact ⟨k + 1, (X.vtx_arcSeq_succ e k).symm⟩
  · refine ⟨k + p - 1, ?_⟩
    rw [hper k, arcSeq_succ, other_other, head_opp]

end GraphLinear.HEGraph
