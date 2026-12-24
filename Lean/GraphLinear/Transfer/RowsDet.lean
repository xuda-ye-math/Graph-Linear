import GraphLinear.Transfer.Choice
import GraphLinear.Anchors.RowParity
import GraphLinear.Anchors.Cuts

/-!
# The rows of a choice: the deterministic facts (`anchors prop::transfer`)

The row of an unnamed vertex `v` consists of the auxiliary positions on the pairs from `v` to the
tree names of the other side, which are named; hence the rows of distinct unnamed vertices are
disjoint (`disjoint_rows`), the positions of all rows on the pairs at `v` are exactly the row of
`v` (`mem_rowBits_of_mem_allRows`), and the row of `v` is `Anchors.rowAt v L` for the tree names
`L` of the other side (`rowBits_eq`). Given the outside `x`, the parity requirement at `v` is a
parity requirement on the number of ones of its row (`mem_okSet_patch`); the adjacencies of `v`
depend only on its row (`adj_patch_congr`); and a collision of `v` with another unnamed vertex
prescribes every bit of the row of `v` (`eq_of_coll`).
-/

namespace GraphLinear

open Finset

namespace Transfer

namespace RowsDet

open Random Samples Trials
open Anchors (Bits graphOf rowAt graphOf_adj_congr)
open scoped Classical

variable {n : ℕ}

theorem mem_rest {I : Residual.Input n} {v : Fin n} : v ∈ Residual.rest I ↔ v ∉ I.names := by
  simp [Residual.rest]

/-- The tree names of a side are names. -/
theorem mem_names_of_mem_lset (c : Choice n) {k i : ℕ} {u : Fin n} (hu : u ∈ c.lset k i) :
    u ∈ c.inp.names :=
  c.mem_names_of_mem_comp k (mem_inter.1 hu).1

theorem not_mem_lset (c : Choice n) {k i : ℕ} {v : Fin n} (hv : v ∈ Residual.rest c.inp) :
    v ∉ c.lset k i := fun h => (mem_rest.1 hv) (mem_names_of_mem_lset c h)

/-- The row of an unnamed vertex is its row towards the tree names of the other side. -/
theorem rowBits_eq (c : Choice n) (k : ℕ) {v : Fin n} (hv : v ∈ Residual.rest c.inp) :
    c.rowBits k v = rowAt v (c.lset k (1 - c.par v)) := by
  ext z
  rw [Choice.rowBits, mem_filter, Anchors.mem_rowAt]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨hl, -, u, hu, he⟩
    refine ⟨hl, u, hu, fun h => not_mem_lset c (k := k) (i := 1 - c.par v) hv ?_, he⟩
    rwa [h] at hu
  · rintro ⟨hl, u, hu, -, he⟩
    exact ⟨hl, hv, u, hu, he⟩

/-- A position of the row of `w` on a pair at an unnamed vertex `v` forces `v = w`: the other end
of a row pair is named. -/
theorem eq_of_mem_rowBits (c : Choice n) {k : ℕ} {v w : Fin n} {z : Layer × Pair n}
    (hz : z ∈ c.rowBits k w) (hv : v ∈ Residual.rest c.inp) (hvz : v ∈ z.2.1) : v = w := by
  obtain ⟨-, -, -, u, hu, he⟩ := mem_filter.1 hz
  rw [he] at hvz
  rcases Sym2.mem_iff.1 hvz with h | h
  · exact h
  · rw [← h] at hu
    exact absurd hu (not_mem_lset c hv)

theorem rowBits_subset (c : Choice n) (k : ℕ) {v : Fin n} (hv : v ∈ Residual.rest c.inp) :
    c.rowBits k v ⊆ c.allRows k :=
  subset_biUnion_of_mem _ hv

/-- The positions of all rows on the pairs at an unnamed vertex `v` are in the row of `v`. -/
theorem mem_rowBits_of_mem_allRows (c : Choice n) {k : ℕ} {v : Fin n} {z : Layer × Pair n}
    (hz : z ∈ c.allRows k) (hv : v ∈ Residual.rest c.inp) (hvz : v ∈ z.2.1) :
    z ∈ c.rowBits k v := by
  obtain ⟨w, -, hw⟩ := mem_biUnion.1 hz
  rw [eq_of_mem_rowBits c hw hv hvz]
  exact hw

/-- A position of the row of `v` lies on a pair at `v`. -/
theorem mem_pair_of_mem_rowBits (c : Choice n) {k : ℕ} {v : Fin n} {z : Layer × Pair n}
    (hz : z ∈ c.rowBits k v) : v ∈ z.2.1 := by
  obtain ⟨-, -, -, u, -, he⟩ := mem_filter.1 hz
  rw [he]
  exact Sym2.mem_mk_left v u

/-- The rows of distinct unnamed vertices are disjoint. -/
theorem disjoint_rows (c : Choice n) (k : ℕ) :
    ((Residual.rest c.inp : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun v => (c.rowBits k v : Set (Layer × Pair n)) := by
  intro v hv w _ hvw
  show Disjoint (c.rowBits k v : Set (Layer × Pair n)) (c.rowBits k w : Set (Layer × Pair n))
  refine Set.disjoint_left.2 fun z hz1 hz2 => hvw ?_
  exact eq_of_mem_rowBits c (Finset.mem_coe.1 hz2) hv
    (mem_pair_of_mem_rowBits c (Finset.mem_coe.1 hz1))

/-- Patching does not change the number of ones on the patched positions. -/
theorem count_patch {s s' : Finset (Layer × Pair n)} (h : s' ⊆ s) (x y : Bits n) :
    count s' (patch s x y) = count s' y := by
  unfold count
  congr 1
  exact filter_congr fun i hi => by rw [patch_of_mem x y (h hi)]

theorem iff_rot {A B C : Prop} : ((A ↔ B) ↔ C) ↔ (B ↔ (A ↔ C)) := by
  tauto

/-- The parity requirement at `v` fixed by the outside `x`. -/
def OkReq (c : Choice n) (k : ℕ) (x : Bits n) (v : Fin n) : Prop :=
  Even (Refine.nbrCount (graphOf (Trials.erase (c.allRows k) x)) univ v) ↔ c.par v = 0

/-- **The requirement of a row**: given the outside `x`, the degree parity at an unnamed vertex
`v` is the prescribed one iff the parity of the number of ones of the row of `v` is the one fixed
by `x`. -/
theorem mem_okSet_patch (c : Choice n) (k : ℕ) (x : Bits n) {v : Fin n}
    (hv : v ∈ Residual.rest c.inp) (hpar : c.par v < 2) (y : Bits n) :
    patch (c.allRows k) x y ∈ c.okSet v ↔
      (Even (count (c.rowBits k v) y) ↔ OkReq c k x v) := by
  have hrow := rowBits_eq c k hv
  have hZ : ∀ z ∈ c.allRows k, v ∈ z.2.1 → z ∈ rowAt v (c.lset k (1 - c.par v)) := by
    intro z hz hvz
    rw [← hrow]
    exact mem_rowBits_of_mem_allRows c hz hv hvz
  have hsub : rowAt v (c.lset k (1 - c.par v)) ⊆ c.allRows k := by
    rw [← hrow]
    exact rowBits_subset c k hv
  have h := Anchors.even_nbrCount_iff (not_mem_lset c hv) (subset_univ _) hZ hsub
    (patch (c.allRows k) x y)
  have e1 : Trials.erase (c.allRows k) (patch (c.allRows k) x y) =
      Trials.erase (c.allRows k) x := by
    funext z
    by_cases hz : z ∈ c.allRows k <;> simp [Trials.erase, patch, hz]
  have e2 : count (rowAt v (c.lset k (1 - c.par v))) (patch (c.allRows k) x y) =
      count (c.rowBits k v) y := by
    rw [← hrow]
    exact count_patch (rowBits_subset c k hv) x y
  rw [e1, e2] at h
  have e3 : patch (c.allRows k) x y ∈ c.okSet v ↔
      (Even (Refine.nbrCount (graphOf (patch (c.allRows k) x y)) univ v) ↔ c.par v = 0) := by
    have e : Refine.nbrCount (graphOf (patch (c.allRows k) x y)) univ v =
        Refine.deg (graphOf (patch (c.allRows k) x y)) v := rfl
    rw [e, Nat.even_iff]
    show Refine.deg (graphOf (patch (c.allRows k) x y)) v % 2 = c.par v ↔ _
    constructor <;> intro h' <;> omega
  rw [e3, h]
  exact iff_rot

/-- The adjacencies of an unnamed vertex `v` under the outside `x` depend only on the row of
`v`. -/
theorem adj_patch_congr (c : Choice n) {k : ℕ} (x : Bits n) {v : Fin n}
    (hv : v ∈ Residual.rest c.inp) {y₁ y₂ : Bits n} (h : ∀ z ∈ c.rowBits k v, y₁ z = y₂ z)
    (u : Fin n) :
    (graphOf (patch (c.allRows k) x y₁)).Adj v u ↔
      (graphOf (patch (c.allRows k) x y₂)).Adj v u := by
  refine graphOf_adj_congr fun l e he => ?_
  by_cases hz : (l, e) ∈ c.allRows k
  · rw [patch_of_mem x y₁ hz, patch_of_mem x y₂ hz]
    refine h _ (mem_rowBits_of_mem_allRows c hz hv ?_)
    show v ∈ e.1
    rw [he]
    exact Sym2.mem_mk_left v u
  · rw [patch_of_not_mem x y₁ hz, patch_of_not_mem x y₂ hz]

/-- The adjacency on a pair is the combined bit of the pair. -/
theorem adj_iff_combine (y : Bits n) {v u : Fin n} (e : Pair n) (he : e.1 = s(v, u)) :
    (graphOf y).Adj v u ↔ combine y e = true := by
  rw [← SimpleGraph.mem_edgeSet, ← he]
  exact mem_edgeSet_ofBits (combine y) e

theorem eq_of_xor_iff {a a₀ m r : Bool}
    (h : (xor (xor a m) r = true ↔ xor (xor a₀ m) r = true)) : a = a₀ := by
  cases a <;> cases a₀ <;> cases m <;> cases r <;> simp_all

/-- **A collision prescribes the row**: if `v ≠ w` are unnamed and two outcomes that agree off
the row of `v` both make `v` and `w` collide under the outside `x`, then they agree on the row
of `v`. -/
theorem eq_of_coll (c : Choice n) {k : ℕ} (x : Bits n) {v w : Fin n}
    (hv : v ∈ Residual.rest c.inp) (hw : w ∈ Residual.rest c.inp) (hvw : v ≠ w)
    {y₀ y : Bits n} (hy : ∀ z, z ∉ c.rowBits k v → y z = y₀ z)
    (h₀ : patch (c.allRows k) x y₀ ∈ c.collEv k v w)
    (h : patch (c.allRows k) x y ∈ c.collEv k v w) :
    ∀ z ∈ c.rowBits k v, y z = y₀ z := by
  intro z hz
  obtain ⟨-, hl, -, u, hu, he⟩ := mem_filter.1 hz
  have hwu := adj_patch_congr c (k := k) x hw (y₁ := y) (y₂ := y₀) (fun z' hz' => hy z' fun h' =>
    hvw (eq_of_mem_rowBits c hz' hv (mem_pair_of_mem_rowBits c h'))) u
  have hvu : (graphOf (patch (c.allRows k) x y)).Adj v u ↔
      (graphOf (patch (c.allRows k) x y₀)).Adj v u := by
    rw [h.2 u hu, h₀.2 u hu]
    exact hwu
  obtain ⟨l, e⟩ := z
  simp only at hl he
  subst hl
  have hpl : ∀ l' : Layer, l' ≠ Layer.aux →
      patch (c.allRows k) x y (l', e) = patch (c.allRows k) x y₀ (l', e) := by
    intro l' hl'
    have hy' : y (l', e) = y₀ (l', e) := hy _ fun h' => hl' (mem_filter.1 h').2.1
    simp only [patch, hy']
  have ha1 : patch (c.allRows k) x y (Layer.aux, e) = y (Layer.aux, e) :=
    patch_of_mem x y (rowBits_subset c k hv hz)
  have ha0 : patch (c.allRows k) x y₀ (Layer.aux, e) = y₀ (Layer.aux, e) :=
    patch_of_mem x y₀ (rowBits_subset c k hv hz)
  rw [adj_iff_combine _ e he, adj_iff_combine _ e he] at hvu
  simp only [combine] at hvu
  rw [ha1, ha0, hpl Layer.mask (by decide), hpl Layer.fair (by decide),
    hpl Layer.rest (by decide)] at hvu
  exact eq_of_xor_iff hvu

end RowsDet

end Transfer

end GraphLinear
