import GraphLinear.HEGraph.Suppress

/-!
# The suppressed matching by walks

The suppressed path that starts with a kept half-edge `x` is a nonbacktracking walk through
vertices of degree two. Conversely, a nonbacktracking walk that starts with `x` and passes only
through vertices of degree two follows the traversal from `x`. Hence `suppressOpp x = y` exactly
when such a walk ends with the reverse of `y` at a kept vertex (`kernel def::core`).
-/

namespace GraphLinear.HEGraph

variable {V H : Type*} (X : HEGraph V H)

variable {X} in
/-- Consecutive arcs of a walk: the tail of each arc is the head of the previous one. -/
theorem WalkFromTo.vtx_getElem_succ {v x : V} {w : List H} (hw : X.WalkFromTo v w x) (i : ℕ)
    (hi : i + 1 < w.length) : X.vtx w[i + 1] = X.head w[i] := by
  induction w generalizing v i with
  | nil => simp at hi
  | cons a w ih =>
    rcases w with _ | ⟨b, w⟩
    · simp at hi
    · cases i with
      | zero => exact hw.2.1
      | succ i =>
        simp only [List.length_cons] at hi
        exact ih hw.2 i (by simp; omega)

variable [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The traversal does not backtrack at a head that is not kept. -/
theorem arcSeq_succ_ne_opp {x : H} {k : ℕ} (hk : ¬ X.Kept (X.head (X.arcSeq x k))) :
    X.arcSeq x (k + 1) ≠ X.opp (X.arcSeq x k) := by
  rw [arcSeq_succ]
  exact X.other_ne (X.degree_head_eq_two hk)

/-- The first `N + 1` arcs of the traversal from `x` form a walk from the tail of `x`. -/
theorem walkFromTo_map_arcSeq (x : H) (N : ℕ) :
    X.WalkFromTo (X.vtx x) ((List.range (N + 1)).map (X.arcSeq x)) (X.head (X.arcSeq x N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, walkFromTo_concat,
      vtx_arcSeq_succ]
    exact ⟨ih, rfl⟩

/-- A nonbacktracking walk that starts with `x` and whose arcs before the last one have heads of
degree two follows the traversal from `x`. -/
theorem getElem_eq_arcSeq {x : H} {v z : V} {w : List H} (hhead : w.head? = some x)
    (hwalk : X.WalkFromTo v w z) (hnb : X.IsNonbacktracking w)
    (hdeg : ∀ h ∈ w.dropLast, X.degree (X.head h) = 2) (k : ℕ) (hk : k < w.length) :
    w[k] = X.arcSeq x k := by
  induction k with
  | zero =>
    obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rfl
  | succ k ih =>
    have hd : X.degree (X.head w[k]) = 2 :=
      hdeg _ (List.mem_iff_getElem.mpr ⟨k, by simp; omega, List.getElem_dropLast ..⟩)
    rw [arcSeq_succ, ← ih (by omega), eq_comm, X.other_eq_iff hd]
    exact ⟨hwalk.vtx_getElem_succ k hk, hnb.getElem k hk⟩

/-- Walk description of the suppressed matching: `suppressOpp x = y` exactly when some
nonbacktracking walk starts with `x`, ends with the reverse of `y`, passes only through vertices
of degree two, and `y` sits at a kept vertex. -/
theorem suppressOpp_eq_iff_walk {x y : H} (hx : X.Kept (X.vtx x)) :
    X.suppressOpp x = y ↔
      ∃ w : List H, w.head? = some x ∧ w.getLast? = some (X.opp y) ∧
        X.WalkFromTo (X.vtx x) w (X.vtx y) ∧ X.IsNonbacktracking w ∧
        (∀ h ∈ w.dropLast, X.degree (X.head h) = 2) ∧ X.Kept (X.vtx y) := by
  constructor
  · rintro rfl
    have hs := X.suppressLen_spec (X.reaches_of_kept hx)
    refine ⟨(List.range (X.suppressLen x + 1)).map (X.arcSeq x), ?_, ?_,
      X.walkFromTo_map_arcSeq x _, ?_, ?_, X.kept_suppressOpp hx⟩
    · simp [List.head?_range]
    · simp [List.getLast?_range, suppressOpp, X.opp_opp]
    · unfold IsNonbacktracking
      rw [List.isChain_map, List.isChain_range_succ]
      exact fun m hm => X.arcSeq_succ_ne_opp (hs.2 m hm)
    · intro h hh
      rw [← List.map_dropLast, List.range_succ, List.dropLast_concat, List.mem_map] at hh
      obtain ⟨k, hk, rfl⟩ := hh
      exact X.degree_head_eq_two (hs.2 k (List.mem_range.mp hk))
  · rintro ⟨w, hhead, hlast, hwalk, hnb, hdeg, hy⟩
    have hlen : 0 < w.length := by
      rcases w with _ | ⟨a, w⟩
      · simp at hhead
      · simp
    have hw := X.getElem_eq_arcSeq hhead hwalk hnb hdeg
    refine (X.suppressOpp_eq_iff hx).mpr ⟨w.length - 1, ?_, hy, fun k hk hkept => ?_⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at hlast
      rw [← hw _ (by omega), hlast, opp_opp]
    · have hd : X.degree (X.head w[k]) = 2 :=
        hdeg _ (List.mem_iff_getElem.mpr ⟨k, by simp; omega, List.getElem_dropLast ..⟩)
      rw [hw k (by omega)] at hd
      exact hkept.2 hd

end GraphLinear.HEGraph
