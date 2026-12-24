import GraphLinear.HEGraph.Ball

/-!
# Codes of marked unfoldings

The marked rooted unfolding of depth `d` at a vertex, read through nonbacktracking continuations,
is encoded by a natural number: the mark of the vertex and the sorted codes of the subtrees below
its arcs. On tree balls the code decides marked ball isomorphism (`kernel def::seeds`, the type
of a candidate).
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The code of the marked rooted tree of nonbacktracking continuations of depth `d` below the arc
`h`: the mark of its head and the sorted codes of the continuations. -/
def arcCode (mark : V → Bool) : ℕ → H → ℕ
  | 0, h => Encodable.encode (mark (X.head h), ([] : List ℕ))
  | d + 1, h => Encodable.encode (mark (X.head h),
      ((univ.filter fun h' => X.vtx h' = X.head h ∧ h' ≠ X.opp h).val.map
        (arcCode mark d)).sort (· ≤ ·))

/-- The code of the marked rooted unfolding of depth `a` at `v`; on tree balls it is a complete
invariant of the marked rooted ball (`rootCode_eq_iff`). -/
def rootCode (mark : V → Bool) : ℕ → V → ℕ
  | 0, v => Encodable.encode (mark v, ([] : List ℕ))
  | d + 1, v => Encodable.encode (mark v,
      ((univ.filter fun h => X.vtx h = v).val.map (X.arcCode mark d)).sort (· ≤ ·))

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Sorting is injective on multisets. -/
theorem _root_.Multiset.sort_eq_sort_iff {s t : Multiset ℕ} :
    s.sort (· ≤ ·) = t.sort (· ≤ ·) ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← Multiset.sort_eq s (· ≤ ·), h, Multiset.sort_eq]

/-- One step of the arc codes: two arcs have equal codes of depth `d + 1` exactly when their heads
have equal marks and their continuations have equal multisets of codes of depth `d`. -/
theorem arcCode_succ_eq_iff (mark : V → Bool) {d : ℕ} {h h' : H} :
    X.arcCode mark (d + 1) h = X.arcCode mark (d + 1) h' ↔
      mark (X.head h) = mark (X.head h') ∧
        (univ.filter fun k => X.vtx k = X.head h ∧ k ≠ X.opp h).val.map (X.arcCode mark d) =
          (univ.filter fun k => X.vtx k = X.head h' ∧ k ≠ X.opp h').val.map
            (X.arcCode mark d) := by
  simp only [arcCode, Encodable.encode_inj, Prod.mk.injEq, Multiset.sort_eq_sort_iff]

/-- One step of the root codes: two vertices have equal codes of depth `d + 1` exactly when they
have equal marks and their arcs have equal multisets of codes of depth `d`. -/
theorem rootCode_succ_eq_iff (mark : V → Bool) {d : ℕ} {v w : V} :
    X.rootCode mark (d + 1) v = X.rootCode mark (d + 1) w ↔
      mark v = mark w ∧
        (univ.filter fun h => X.vtx h = v).val.map (X.arcCode mark d) =
          (univ.filter fun h => X.vtx h = w).val.map (X.arcCode mark d) := by
  simp only [rootCode, Encodable.encode_inj, Prod.mk.injEq, Multiset.sort_eq_sort_iff]

/-! ### Invariance under isomorphisms -/

section Iso

variable {X} {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K] {Y : HEGraph W K}
variable (φ : X.Iso Y)
include φ

/-- Isomorphisms preserve the arc codes when they preserve the marks. -/
theorem Iso.arcCode_eq {mark : V → Bool} {mark' : W → Bool}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) (d : ℕ) (h : H) :
    Y.arcCode mark' d (φ.hmap h) = X.arcCode mark d h := by
  induction d generalizing h with
  | zero => simp only [arcCode, φ.head_hmap, hmark]
  | succ d ih =>
    simp only [arcCode, φ.head_hmap, hmark]
    rw [φ.filter_univ_eq (p := fun k => X.vtx k = X.head h ∧ k ≠ X.opp h) fun k => by
      rw [φ.vtx_hmap, φ.vmap.apply_eq_iff_eq, φ.opp_hmap, Ne, φ.hmap.apply_eq_iff_eq]]
    rw [map_val, Multiset.map_map]
    congr 3
    exact Multiset.map_congr rfl fun k _ => ih k

/-- Isomorphisms preserve the unfolding codes when they preserve the marks. -/
theorem Iso.rootCode_eq {mark : V → Bool} {mark' : W → Bool}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) (a : ℕ) (v : V) :
    Y.rootCode mark' a (φ.vmap v) = X.rootCode mark a v := by
  cases a with
  | zero => simp only [rootCode, hmark]
  | succ d =>
    simp only [rootCode, hmark]
    rw [φ.filter_univ_eq (p := fun h => X.vtx h = v) fun k => by
      rw [φ.vtx_hmap, φ.vmap.apply_eq_iff_eq]]
    rw [map_val, Multiset.map_map]
    congr 3
    exact Multiset.map_congr rfl fun k _ => φ.arcCode_eq hmark d k

end Iso

end GraphLinear.HEGraph
