import GraphLinear.Lists.Shortlex
import Mathlib.Data.Multiset.Sort

/-!
# Ranking multisets of integers

Lists that represent multisets are ranked by sorting their entries first (the multiset variant
of records lem::lists): two lists receive the same rank exactly when they are permutations of
each other.
-/

namespace GraphLinear.Lists

/-- The sorted list of a multiset given as a list. -/
def msetSort (l : List ℕ) : List ℕ := (l : Multiset ℕ).sort (· ≤ ·)

/-- The ranks of lists that represent multisets: sort the entries of each list first. -/
def msetRank {a : ℕ} (L : Fin a → List ℕ) (i : Fin a) : ℕ := listRank (fun j => msetSort (L j)) i

theorem msetSort_perm (l : List ℕ) : (msetSort l).Perm l :=
  Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _)

theorem msetSort_sorted (l : List ℕ) : (msetSort l).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem msetSort_eq_iff (l l' : List ℕ) : msetSort l = msetSort l' ↔ l.Perm l' := by
  constructor
  · intro h
    exact ((msetSort_perm l).symm.trans (h ▸ msetSort_perm l'))
  · intro h
    rw [msetSort, msetSort, Multiset.coe_eq_coe.2 h]

theorem msetRank_eq_iff {a : ℕ} (L : Fin a → List ℕ) (i j : Fin a) :
    msetRank L i = msetRank L j ↔ (L i).Perm (L j) := by
  rw [msetRank, msetRank, listRank_eq_iff, msetSort_eq_iff]

end GraphLinear.Lists
