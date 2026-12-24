import GraphLinear.Seeds.Region

/-!
# Continuation trees as walks (`seeds lem::type`, tree-region geometry)

The continuation tree of depth `d` below an arc `h` consists of the ends of the nonbacktracking
walks of length at most `d + 1` that start with `h`. In a tree region the continuation trees of
two distinct continuations of `h` are disjoint and avoid the head of `h`; at the centre of a tree
ball the continuation trees of two distinct arcs are disjoint and avoid the centre. These are the
independence statements behind the recursion steps of `seeds lem::type` and the near centres of
`seeds lem::distinct`.
-/

namespace GraphLinear.Seeds

open Finset HEGraph

variable {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H] (X : HEGraph V H)

/-- The continuation tree of depth `d` below `h` consists of the ends of the nonbacktracking walks
of length at most `d + 1` that start with `h` (no tree hypothesis). -/
theorem mem_subtreeVerts {d : ℕ} {h : H} {x : V} :
    x ∈ subtreeVerts X d h ↔ ∃ w : List H, w.length ≤ d + 1 ∧ w.head? = some h ∧
      X.IsNonbacktracking w ∧ X.WalkFromTo (X.vtx h) w x := by
  induction d generalizing h x with
  | zero =>
    simp only [subtreeVerts, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[h], le_refl _, rfl, List.isChain_singleton _, by simp⟩
    · rintro ⟨w, hlen, hhead, -, hw⟩
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain rfl : w' = [] := by simpa using hlen
      exact (walkFromTo_nil X).mp hw.2 |>.symm
  | succ d ih =>
    simp only [subtreeVerts, mem_insert, mem_biUnion]
    constructor
    · rintro (rfl | ⟨k, hk, hx⟩)
      · exact ⟨[h], by simp, rfl, List.isChain_singleton _, by simp⟩
      · obtain ⟨w, hlen, hhead, hnb, hw⟩ := ih.mp hx
        obtain ⟨b, w', rfl⟩ :=
          List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hk' := X.mem_nextArcs.mp hk
        refine ⟨h :: b :: w', by simp at hlen ⊢; omega, rfl, ?_, ?_⟩
        · rw [IsNonbacktracking, List.isChain_cons_cons]
          exact ⟨hk'.2, hnb⟩
        · rw [walkFromTo_cons]
          exact ⟨rfl, by rw [← hk'.1]; exact hw⟩
    · rintro ⟨w, hlen, hhead, hnb, hw⟩
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rcases w' with _ | ⟨k, w''⟩
      · exact Or.inl ((walkFromTo_nil X).mp hw.2).symm
      · right
        rw [IsNonbacktracking, List.isChain_cons_cons] at hnb
        have hw2 := hw.2
        rw [walkFromTo_cons] at hw2
        refine ⟨k, X.mem_nextArcs.mpr ⟨hw2.1, hnb.1⟩, ih.mpr ⟨k :: w'', ?_, rfl, hnb.2, ?_⟩⟩
        · simp at hlen ⊢
          omega
        · rw [walkFromTo_cons]
          exact ⟨rfl, hw2.2⟩

omit [DecidableEq H] in
/-- The arcs of a walk of length at most `d + 1` from the head of an arc in a tree region of
depth `d + 1` have both ends in the tree ball. -/
theorem InTreeRegion.mem_ball_of_walk {h : H} {d : ℕ} {v : V} {a b' : ℕ}
    (hb : X.vtx h ∈ X.ball v b') (hle : b' + (d + 1) + 1 ≤ a) {w : List H} {x : V}
    (hw : X.WalkFromTo (X.head h) w x) (hlen : w.length ≤ d + 1) :
    ∀ c ∈ w, X.vtx c ∈ X.ball v a ∧ X.head c ∈ X.ball v a := by
  intro c hc
  have h1 := X.head_mem_ball_succ hb
  have h2 := X.mem_ball_of_mem_walk hw hlen hc
  exact ⟨X.ball_mono v (by omega) (X.mem_ball_trans h1 h2.1),
    X.ball_mono v (by omega) (X.mem_ball_trans h1 h2.2)⟩

/-- In a tree region the continuation trees of two distinct continuations of `h` are disjoint
(`IsTreeBall.walk_unique`). -/
theorem disjoint_subtreeVerts_of_ne {d : ℕ} {h k₁ k₂ : H} (hh : InTreeRegion X h (d + 1))
    (hk₁ : k₁ ∈ X.nextArcs h) (hk₂ : k₂ ∈ X.nextArcs h) (hne : k₁ ≠ k₂) :
    Disjoint (subtreeVerts X d k₁) (subtreeVerts X d k₂) := by
  obtain ⟨v, a, b', hv, hb, hle⟩ := hh
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨w₁, hlen₁, hhead₁, hnb₁, hw₁⟩ := (mem_subtreeVerts X).mp hx₁
  obtain ⟨w₂, hlen₂, hhead₂, hnb₂, hw₂⟩ := (mem_subtreeVerts X).mp hx₂
  rw [(X.mem_nextArcs.mp hk₁).1] at hw₁
  rw [(X.mem_nextArcs.mp hk₂).1] at hw₂
  have heq := hv.walk_unique X hw₁ hw₂ hnb₁ hnb₂
    (InTreeRegion.mem_ball_of_walk X hb hle hw₁ hlen₁)
    (InTreeRegion.mem_ball_of_walk X hb hle hw₂ hlen₂)
  rw [heq, hhead₂, Option.some.injEq] at hhead₁
  exact hne hhead₁.symm

/-- In a tree region the head of `h` is not in the continuation tree of a continuation of `h`
(`IsTreeBall.not_closed`). -/
theorem head_not_mem_subtreeVerts {d : ℕ} {h k : H} (hh : InTreeRegion X h (d + 1))
    (hk : k ∈ X.nextArcs h) : X.head h ∉ subtreeVerts X d k := by
  obtain ⟨v, a, b', hv, hb, hle⟩ := hh
  intro hx
  obtain ⟨w, hlen, hhead, hnb, hw⟩ := (mem_subtreeVerts X).mp hx
  rw [(X.mem_nextArcs.mp hk).1] at hw
  exact hv.not_closed X hw hnb (fun c hc => (InTreeRegion.mem_ball_of_walk X hb hle hw hlen c hc).1)
    (by rintro rfl; simp at hhead)

/-- At the centre of a tree ball of radius `d + 1` the continuation trees of depth `d` of two
distinct arcs are disjoint (`IsTreeBall.walk_unique`). -/
theorem disjoint_subtreeVerts_root {d : ℕ} {v : V} (hv : X.IsTreeBall v (d + 1)) {a₁ a₂ : H}
    (ha₁ : X.vtx a₁ = v) (ha₂ : X.vtx a₂ = v) (hne : a₁ ≠ a₂) :
    Disjoint (subtreeVerts X d a₁) (subtreeVerts X d a₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨w₁, hlen₁, hhead₁, hnb₁, hw₁⟩ := (mem_subtreeVerts X).mp hx₁
  obtain ⟨w₂, hlen₂, hhead₂, hnb₂, hw₂⟩ := (mem_subtreeVerts X).mp hx₂
  rw [ha₁] at hw₁
  rw [ha₂] at hw₂
  have heq := hv.walk_unique X hw₁ hw₂ hnb₁ hnb₂
    (fun c hc => X.mem_ball_of_mem_walk hw₁ hlen₁ hc)
    (fun c hc => X.mem_ball_of_mem_walk hw₂ hlen₂ hc)
  rw [heq, hhead₂, Option.some.injEq] at hhead₁
  exact hne hhead₁.symm

/-- The centre of a tree ball of radius `d + 1` is not in the continuation tree of depth `d` of
an arc leaving it (`IsTreeBall.not_closed`). -/
theorem root_not_mem_subtreeVerts {d : ℕ} {v : V} (hv : X.IsTreeBall v (d + 1)) {a : H}
    (ha : X.vtx a = v) : v ∉ subtreeVerts X d a := by
  intro hx
  obtain ⟨w, hlen, hhead, hnb, hw⟩ := (mem_subtreeVerts X).mp hx
  rw [ha] at hw
  exact hv.not_closed X hw hnb (fun c hc => (X.mem_ball_of_mem_walk hw hlen hc).1)
    (by rintro rfl; simp at hhead)

end GraphLinear.Seeds
