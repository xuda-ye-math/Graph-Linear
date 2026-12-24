import GraphLinear.Refine.Canonical
import GraphLinear.Refine.SelectIso

/-!
# The rounds of refinement computed by the machine

A round of refinement on the word RAM ranks the sorted lists of neighbour colours by length
first and then lexicographically (records lem::lists), and then ranks the pairs (old colour,
list rank) lexicographically (`Refine.refineBy_eq_denseRank_listRank`): it computes the
refinement `refineBy G c univ` by the whole vertex set, whose signatures are ordered by length
first. The rounds `rounds G k` of the refinement section order the signatures lexicographically
instead, so the colours differ in general; the cells are the same.

`mrounds G k` are the rounds of the machine. They are an invariant colouring rule
(`isInvariantColouring_mrounds`), their colours are below `n`, and they have the same cells as
`rounds G k` (`mrounds_eq_iff`); in particular `mrounds G k` is discrete iff `rounds G k` is
(`isDiscrete_mrounds_iff`), so the probability bounds of the refinement section apply to them.
-/

namespace GraphLinear.Pilot

open Finset Refine

variable {n : ℕ} {G H : Graph n}

/-- The rounds of refinement of the machine: refinement by the whole vertex set, from the
constant colouring. -/
noncomputable def mrounds (G : Graph n) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | k + 1 => refineBy G (mrounds G k) univ

@[simp] theorem mrounds_zero (G : Graph n) : mrounds G 0 = fun _ => 0 := rfl

theorem mrounds_succ (G : Graph n) (k : ℕ) : mrounds G (k + 1) = refineBy G (mrounds G k) univ :=
  rfl

theorem mrounds_succ_lt (G : Graph n) (k : ℕ) (v : Fin n) : mrounds G (k + 1) v < n :=
  refineBy_lt G _ univ v

theorem mrounds_lt (G : Graph n) (k : ℕ) (v : Fin n) : mrounds G k v < n := by
  cases k with
  | zero => exact v.pos
  | succ k => exact mrounds_succ_lt G k v

/-- The rounds of the machine commute with isomorphisms. -/
theorem mrounds_iso (φ : G ≃g H) : ∀ (k : ℕ) (v : Fin n), mrounds H k (φ v) = mrounds G k v
  | 0, _ => rfl
  | k + 1, v => refineBy_iso φ (mrounds_iso φ k) (by simp) v

/-- The colouring after `k` rounds of the machine is an invariant colouring rule. -/
theorem isInvariantColouring_mrounds (k : ℕ) :
    IsInvariantColouring (fun G : Graph n => mrounds G k) :=
  fun _ _ φ v => mrounds_iso φ k v

/-- The neighbour colours in the whole vertex set are the neighbour colours. -/
theorem nbrColoursIn_univ (G : Graph n) (c : Fin n → ℕ) (v : Fin n) :
    nbrColoursIn G c univ v = nbrColours G c v := by
  simp [nbrColoursIn, nbrColours]

/-- Two colourings with the same cells have the same equalities of neighbour colours. -/
theorem nbrColours_eq_iff_of_cells {c c' : Fin n → ℕ} (h : ∀ u u', c u = c u' ↔ c' u = c' u')
    (v w : Fin n) :
    nbrColours G c v = nbrColours G c w → nbrColours G c' v = nbrColours G c' w := by
  intro hvw
  refine Multiset.ext.2 fun b => ?_
  rw [count_nbrColours, count_nbrColours]
  by_cases hb : ∃ u, c' u = b
  · obtain ⟨u, rfl⟩ := hb
    have e : ∀ x, (c' x = c' u ↔ c x = c u) := fun x => (h x u).symm
    have hc := congrArg (Multiset.count (c u)) hvw
    rw [count_nbrColours, count_nbrColours] at hc
    rw [filter_congr fun x _ => e x, filter_congr fun x _ => e x]
    exact hc
  · push Not at hb
    rw [filter_false_of_mem fun x _ => hb x, filter_false_of_mem fun x _ => hb x]

/-- **The cells of the machine rounds** are those of the rounds of the refinement section. -/
theorem mrounds_eq_iff (G : Graph n) :
    ∀ (k : ℕ) (v w : Fin n), mrounds G k v = mrounds G k w ↔ rounds G k v = rounds G k w
  | 0, _, _ => by simp
  | k + 1, v, w => by
    have ih := mrounds_eq_iff G k
    rw [mrounds_succ, rounds_succ, refineBy_eq_iff, refine_eq_iff, nbrColoursIn_univ,
      nbrColoursIn_univ, ih]
    refine and_congr_right fun _ => ⟨nbrColours_eq_iff_of_cells ih v w, ?_⟩
    exact nbrColours_eq_iff_of_cells (fun u u' => (ih u u').symm) v w

/-- The rounds of the machine are discrete iff the rounds of the refinement section are. -/
theorem isDiscrete_mrounds_iff (G : Graph n) (k : ℕ) :
    IsDiscrete (mrounds G k) ↔ IsDiscrete (rounds G k) :=
  ⟨fun h _ _ hvw => h ((mrounds_eq_iff G k _ _).2 hvw),
    fun h _ _ hvw => h ((mrounds_eq_iff G k _ _).1 hvw)⟩

end GraphLinear.Pilot
