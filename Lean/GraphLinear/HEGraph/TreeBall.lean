import GraphLinear.HEGraph.Ball

/-!
# Tree regions of half-edge multigraphs

A closed nonbacktracking walk always contains a cycle as a contiguous piece. Hence in a tree ball
a nonbacktracking walk whose arcs leave ball vertices visits distinct vertices, and a
nonbacktracking walk inside the ball is the unique such walk between its ends.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H)

/-! ### Vertices along a walk -/

/-- Along a walk from `y` to `x`, the tails followed by `x` are `y` followed by the heads. -/
theorem WalkFromTo.map_vtx_append {y x : V} {w : List H} (hw : X.WalkFromTo y w x) :
    w.map X.vtx ++ [x] = y :: w.map X.head := by
  induction w generalizing y with
  | nil => simpa using hw.symm
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := hw
    simp only [List.map_cons, List.cons_append, ih h2, h1]

/-- The end of a nonempty walk is the head of one of its arcs. -/
theorem WalkFromTo.mem_map_head {y x : V} {w : List H} (hw : X.WalkFromTo y w x)
    (hne : w ≠ []) : x ∈ w.map X.head := by
  induction w generalizing y with
  | nil => exact absurd rfl hne
  | cons a w ih =>
    obtain ⟨-, h2⟩ := hw
    rcases w.eq_nil_or_concat with rfl | ⟨w', b, rfl⟩
    · simp only [walkFromTo_nil] at h2
      simp [h2]
    · exact List.mem_cons_of_mem _ (ih h2 (by simp))

/-- On a closed walk, the head of every arc is the tail of some arc. -/
theorem WalkFromTo.head_mem_map_vtx {t : V} {c : List H} (hc : X.WalkFromTo t c t) {e : H}
    (he : e ∈ c) : X.head e ∈ c.map X.vtx := by
  have hmem : X.head e ∈ c.map X.vtx ++ [t] := by
    rw [hc.map_vtx_append]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)
  rcases List.mem_append.mp hmem with h | h
  · exact h
  · obtain ⟨c0, c', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem he)
    rw [List.mem_singleton.mp h, List.map_cons, ← hc.1]
    exact List.mem_cons_self

/-- The arcs of a walk of length at most `a` from `v` have both ends in the ball of radius `a`. -/
theorem mem_ball_of_mem_walk [DecidableEq V] [Fintype H] {v x : V} {w : List H} {a : ℕ}
    (hw : X.WalkFromTo v w x) (hlen : w.length ≤ a) {h : H} (hh : h ∈ w) :
    X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hh
  obtain ⟨z, hp, hq⟩ := X.walkFromTo_append.mp hw
  rw [walkFromTo_cons] at hq
  rw [← hq.1] at hp
  simp only [List.length_append, List.length_cons] at hlen
  refine ⟨X.mem_ball.mpr ⟨p, by omega, hp⟩, X.mem_ball.mpr ⟨p ++ [h], ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact X.walkFromTo_concat.mpr ⟨hp, rfl⟩

/-! ### Cycles inside closed walks -/

/-- A nonempty closed nonbacktracking walk with distinct tails is a cycle: the condition across
its end holds automatically. -/
theorem isCycle_of_closed {t : V} {c : List H} (hne : c ≠ []) (hc : X.WalkFromTo t c t)
    (hnb : X.IsNonbacktracking c) (hnd : (c.map X.vtx).Nodup) : X.IsCycle c := by
  refine ⟨hne, ⟨t, hc⟩, hnb, fun a b ha hb hab => ?_, hnd⟩
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  rcases l with _ | ⟨b0, m⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    exact X.opp_ne a hab.symm
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    obtain ⟨-, hm⟩ := hc
    rcases m with _ | ⟨c1, m⟩
    · simp only [List.cons_append, List.nil_append, IsNonbacktracking,
        List.isChain_cons_cons] at hnb
      exact hnb.1 (by rw [hab, X.opp_opp])
    · obtain ⟨hc1, -⟩ := hm
      simp only [List.cons_append, List.map_cons, List.map_append, List.nodup_cons,
        List.mem_append, not_or] at hnd
      apply hnd.2.1.2
      rw [hc1, hab, head_opp]
      exact List.mem_cons_self

/-- A nonbacktracking walk from `y` to `x` whose tails followed by `x` repeat a vertex contains a
cycle as a contiguous piece. -/
theorem exists_isCycle_infix {y x : V} {w : List H} (hw : X.WalkFromTo y w x)
    (hnb : X.IsNonbacktracking w) (hnd : ¬ (w.map X.vtx ++ [x]).Nodup) :
    ∃ c, X.IsCycle c ∧ c <:+: w := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp at hnd
  | append_singleton w' b ih =>
    obtain ⟨hw', hb⟩ := X.walkFromTo_concat.mp hw
    have hnb' : X.IsNonbacktracking w' := List.IsChain.left_of_append hnb
    by_cases h : (w'.map X.vtx ++ [X.vtx b]).Nodup
    · have hnd' : ((w' ++ [b]).map X.vtx).Nodup := by simpa using h
      have hx : x ∈ (w' ++ [b]).map X.vtx := by
        by_contra hx
        exact hnd (List.nodup_append_comm.mp (List.nodup_cons.mpr ⟨hx, hnd'⟩))
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hk
      rw [hpq] at hw hnb hnd'
      obtain ⟨z, -, hq⟩ := X.walkFromTo_append.mp hw
      have hz : X.vtx k = z := hq.1
      rw [← hz] at hq
      refine ⟨k :: q, X.isCycle_of_closed (List.cons_ne_nil _ _) hq
        (List.IsChain.right_of_append hnb) ?_, ?_⟩
      · rw [List.map_append] at hnd'
        exact hnd'.of_append_right
      · rw [hpq]
        exact (List.suffix_append p (k :: q)).isInfix
    · obtain ⟨c, hc, hcw⟩ := ih hw' hnb' h
      exact ⟨c, hc, hcw.trans (List.prefix_append w' [b]).isInfix⟩

/-! ### Tree regions -/

variable [DecidableEq V] [Fintype H]

/-- Tree regions: in a tree ball, a nonbacktracking walk whose arcs leave vertices of the ball
visits distinct vertices (it is a path). -/
theorem IsTreeBall.nodup_of_walk {v : V} {a : ℕ} (hv : X.IsTreeBall v a) {y x : V}
    {w : List H} (hw : X.WalkFromTo y w x) (hnb : X.IsNonbacktracking w)
    (hin : ∀ h ∈ w, X.vtx h ∈ X.ball v a) : (y :: w.map X.head).Nodup := by
  rw [← hw.map_vtx_append]
  by_contra hnd
  obtain ⟨c, hc, hcw⟩ := X.exists_isCycle_infix hw hnb hnd
  exact hv c hc fun h hh => hin h (hcw.subset hh)

/-- In a tree ball there is no nonempty closed nonbacktracking walk whose arcs leave vertices of
the ball. -/
theorem IsTreeBall.not_closed {v : V} {a : ℕ} (hv : X.IsTreeBall v a) {y : V} {w : List H}
    (hw : X.WalkFromTo y w y) (hnb : X.IsNonbacktracking w)
    (hin : ∀ h ∈ w, X.vtx h ∈ X.ball v a) (hne : w ≠ []) : False :=
  (List.nodup_cons.mp (hv.nodup_of_walk X hw hnb hin)).1 (WalkFromTo.mem_map_head X hw hne)

/-- Tree regions: in a tree ball, a nonbacktracking walk with all its vertices in the ball is the
unique such walk between its ends. -/
theorem IsTreeBall.walk_unique {v : V} {a : ℕ} (hv : X.IsTreeBall v a) {y x : V}
    {w w' : List H} (hw : X.WalkFromTo y w x) (hw' : X.WalkFromTo y w' x)
    (hnb : X.IsNonbacktracking w) (hnb' : X.IsNonbacktracking w')
    (hin : ∀ h ∈ w, X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a)
    (hin' : ∀ h ∈ w', X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a) : w = w' := by
  induction w generalizing y w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons b u =>
      rw [walkFromTo_nil] at hw
      subst hw
      exact (hv.not_closed X hw' hnb' (fun h hh => (hin' h hh).1) (List.cons_ne_nil _ _)).elim
  | cons b u ih =>
    cases w' with
    | nil =>
      rw [walkFromTo_nil] at hw'
      subst hw'
      exact (hv.not_closed X hw hnb (fun h hh => (hin h hh).1) (List.cons_ne_nil _ _)).elim
    | cons b' u' =>
      by_cases hbb : b = b'
      · subst hbb
        rw [ih hw.2 hw'.2 (List.IsChain.tail hnb) (List.IsChain.tail hnb')
          (fun h hh => hin h (List.mem_cons_of_mem _ hh))
          (fun h hh => hin' h (List.mem_cons_of_mem _ hh))]
      · exfalso
        have hW : X.WalkFromTo x ((b :: u).reverse.map X.opp ++ b' :: u') x :=
          X.walkFromTo_append.mpr ⟨y, hw.reverse, hw'⟩
        refine hv.not_closed X hW ?_ ?_ (by simp)
        · refine List.IsChain.append (hnb.reverse) hnb' fun p hp q hq => ?_
          simp only [List.getLast?_map, List.getLast?_reverse, List.head?_cons,
            Option.map_some, Option.mem_def, Option.some.injEq] at hp hq
          subst hp hq
          rw [X.opp_opp]
          exact Ne.symm hbb
        · intro h hh
          rcases List.mem_append.mp hh with hh | hh
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
            exact (hin k (List.mem_reverse.mp hk)).2
          · exact (hin' h hh).1

/-- In a tree ball of radius `a`, nonbacktracking walks of length at most `a` from the centre have
distinct vertices (they are paths). -/
theorem IsTreeBall.nodup_of_nonbacktracking {v x : V} {a : ℕ} (hv : X.IsTreeBall v a)
    {w : List H} (hw : X.WalkFromTo v w x) (hnb : X.IsNonbacktracking w) (hlen : w.length ≤ a) :
    (w.map X.head).Nodup ∧ v ∉ w.map X.head := by
  have h := List.nodup_cons.mp
    (hv.nodup_of_walk X hw hnb fun h hh => (X.mem_ball_of_mem_walk hw hlen hh).1)
  exact ⟨h.2, h.1⟩

end GraphLinear.HEGraph
