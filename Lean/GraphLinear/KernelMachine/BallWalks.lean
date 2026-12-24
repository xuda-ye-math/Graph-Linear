import GraphLinear.HEGraph.ShortCycle

/-!
# Nonbacktracking walks by layers, and tree balls

For a half-edge multigraph with an enumeration `outL v` of the arcs at every vertex, `walks x i`
lists the nonbacktracking walks of length `i + 1` from `x`, each once (`mem_walks`,
`nodup_walks`): the walks of length one are the arcs at `x`, and every walk is extended by every
arc at its end other than the reverse of its last arc. The ends of the walks of length at most
`d`, with `x` for the empty walk, are the vertices of the ball of radius `d`.

**Tree balls by layers** (`isTreeBall_iff_walks`): the ball of radius `d` at `x` is a tree ball
exactly when the ends of the walks of length at most `d` are distinct and no walk of length
`d + 1` ends in the ball. One direction is the uniqueness of nonbacktracking walks in tree
regions; for the other, every arc between two vertices of the ball goes one step up or one step
down the tree of the walks, and the vertex of a cycle farthest from `x` gives a contradiction.
-/

namespace GraphLinear.KernelMachine

open Finset HEGraph

namespace BallWalks

variable {V H : Type*} (X : HEGraph V H) [DecidableEq H] (outL : V → List H) (x : V)

/-- The end of a walk from `x`: the head of its last arc, `x` for the empty walk. -/
def endOf (p : List H) : V :=
  match p.getLast? with
  | none => x
  | some e => X.head e

/-- The extensions of a walk by one arc at its end that is not the reverse of its last arc. -/
def ext (p : List H) : List (List H) :=
  match p.getLast? with
  | none => []
  | some e => ((outL (X.head e)).filter fun e' => decide (e' ≠ X.opp e)).map fun e' => p ++ [e']

/-- The nonbacktracking walks of length `i + 1` from `x`. -/
def walks : ℕ → List (List H)
  | 0 => (outL x).map fun e => [e]
  | i + 1 => (walks i).flatMap (ext X outL)

/-- The walks of length at most `d`, the empty walk first. -/
def walksLE (d : ℕ) : List (List H) := [] :: (List.range d).flatMap (walks X outL x)

/-- The ends of the walks of length at most `d`. -/
def ends (d : ℕ) : List V := (walksLE X outL x d).map (endOf X x)

variable {X outL x}

omit [DecidableEq H] in
theorem endOf_concat {p : List H} {e : H} : endOf X x (p ++ [e]) = X.head e := by
  simp [endOf]

omit [DecidableEq H] in
/-- The end of a walk is the end that `endOf` computes. -/
theorem endOf_eq {p : List H} {y : V} (hp : X.WalkFromTo x p y) : endOf X x p = y := by
  rcases p.eq_nil_or_concat with rfl | ⟨q, e, rfl⟩
  · exact hp
  · rw [List.concat_eq_append, X.walkFromTo_concat] at hp
    rw [List.concat_eq_append, endOf_concat, hp.2]

theorem mem_ext {p q : List H} :
    q ∈ ext X outL p ↔ ∃ e e', p.getLast? = some e ∧ e' ∈ outL (X.head e) ∧ e' ≠ X.opp e ∧
      q = p ++ [e'] := by
  unfold ext
  split
  · simp_all
  · rename_i e he
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
      exact ⟨e, e', he, h1, h2, rfl⟩
    · rintro ⟨e₁, e', he₁, h1, h2, rfl⟩
      obtain rfl : e = e₁ := Option.some.inj (he.symm.trans he₁)
      exact ⟨e', ⟨h1, h2⟩, rfl⟩

variable (hL : ∀ v, (outL v).Nodup ∧ ∀ e, e ∈ outL v ↔ X.vtx e = v)
include hL

/-- **The layers list the nonbacktracking walks** of length `i + 1` from `x`. -/
theorem mem_walks {i : ℕ} {p : List H} :
    p ∈ walks X outL x i ↔
      p.length = i + 1 ∧ (∃ y, X.WalkFromTo x p y) ∧ X.IsNonbacktracking p := by
  induction i generalizing p with
  | zero =>
    simp only [walks, List.mem_map, zero_add]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨rfl, ⟨X.head e, ((hL x).2 e).1 he, rfl⟩, List.isChain_singleton e⟩
    · rintro ⟨hl, ⟨y, hy⟩, -⟩
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hl
      exact ⟨e, ((hL x).2 e).2 hy.1, rfl⟩
  | succ i ih =>
    simp only [walks, List.mem_flatMap, mem_ext]
    constructor
    · rintro ⟨q, hq, e, e', hlast, he', hne, rfl⟩
      obtain ⟨hl, ⟨y, hy⟩, hnb⟩ := ih.1 hq
      obtain ⟨q', hq'⟩ := List.getLast?_eq_some_iff.1 hlast
      subst hq'
      have hy' := X.walkFromTo_concat.1 hy
      refine ⟨by simp at hl ⊢; omega, ⟨X.head e', X.walkFromTo_concat.2 ⟨?_, rfl⟩⟩, ?_⟩
      · rw [((hL _).2 e').1 he', hy'.2]
        exact hy
      · refine List.IsChain.append hnb (List.isChain_singleton e') fun a ha b hb => ?_
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
        subst ha hb
        exact hne
    · rintro ⟨hl, ⟨y, hy⟩, hnb⟩
      rcases p.eq_nil_or_concat with rfl | ⟨q, e', rfl⟩
      · simp at hl
      · rw [List.concat_eq_append] at hl hy hnb ⊢
        have hy' := X.walkFromTo_concat.1 hy
        have hql : q.length = i + 1 := by simpa using hl
        rcases q.eq_nil_or_concat with rfl | ⟨q', e, rfl⟩
        · simp at hql
        · rw [List.concat_eq_append] at hql hy' hnb ⊢
          refine ⟨q' ++ [e], ih.2 ⟨hql, ⟨_, hy'.1⟩, List.IsChain.left_of_append hnb⟩, e, e',
            by simp, ((hL _).2 e').2 ?_, ?_, rfl⟩
          · exact ((X.walkFromTo_concat.1 hy'.1).2).symm
          · have := (List.isChain_append.1 hnb).2.2 e (by simp) e' (by simp)
            exact this

/-- The walks of a layer are listed once each. -/
theorem nodup_walks (i : ℕ) : (walks X outL x i).Nodup := by
  induction i with
  | zero => exact (hL x).1.map fun a b h => by simpa using h
  | succ i ih =>
    refine List.nodup_flatMap.2 ⟨fun p _ => ?_, ih.imp fun {p p'} hne => ?_⟩
    · unfold ext
      split
      · exact List.nodup_nil
      · exact ((hL _).1.filter _).map fun a b h => by
          simpa using List.append_cancel_left h
    · refine List.disjoint_left.2 fun q hq hq' => hne ?_
      obtain ⟨-, e₁, -, -, -, rfl⟩ := mem_ext.1 hq
      obtain ⟨-, e₂, -, -, -, h⟩ := mem_ext.1 hq'
      exact (List.append_inj' h (by simp)).1

theorem mem_walksLE {d : ℕ} {p : List H} :
    p ∈ walksLE X outL x d ↔ p.length ≤ d ∧ (∃ y, X.WalkFromTo x p y) ∧ X.IsNonbacktracking p := by
  simp only [walksLE, List.mem_cons, List.mem_flatMap, List.mem_range, mem_walks hL]
  constructor
  · rintro (rfl | ⟨i, hi, hl, hw, hnb⟩)
    · exact ⟨Nat.zero_le d, ⟨x, rfl⟩, List.isChain_nil⟩
    · exact ⟨by omega, hw, hnb⟩
  · rintro ⟨hl, hw, hnb⟩
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact Or.inl (List.length_eq_zero_iff.1 h)
    · exact Or.inr ⟨p.length - 1, by omega, by omega, hw, hnb⟩

theorem nodup_walksLE (d : ℕ) : (walksLE X outL x d).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_flatMap.2 ⟨fun i _ => nodup_walks hL i,
    List.nodup_range.imp fun {i j} hij => List.disjoint_left.2 fun p hp hp' => hij ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
    simpa using ((mem_walks hL).1 hi).1
  · have h1 := ((mem_walks hL).1 hp).1
    have h2 := ((mem_walks hL).1 hp').1
    omega

variable [DecidableEq V] [Fintype H]

/-- The ends of the walks of length at most `d` are the vertices of the ball of radius `d`. -/
theorem mem_ends {d : ℕ} {y : V} : y ∈ ends X outL x d ↔ y ∈ X.ball x d := by
  rw [X.mem_ball_iff_nonbacktracking, ends, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hl, ⟨z, hz⟩, hnb⟩ := (mem_walksLE hL).1 hp
    rw [endOf_eq hz]
    exact ⟨p, hl, hnb, hz⟩
  · rintro ⟨p, hl, hnb, hp⟩
    exact ⟨p, (mem_walksLE hL).2 ⟨hl, ⟨y, hp⟩, hnb⟩, endOf_eq hp⟩

omit [DecidableEq H] hL in
/-- In a tree ball, a walk of length `d + 1` from the centre ends outside the ball. -/
theorem IsTreeBall.not_mem_ball {d : ℕ} (hT : X.IsTreeBall x d) {p : List H} {y : V}
    (hl : p.length = d + 1) (hp : X.WalkFromTo x p y) (hnb : X.IsNonbacktracking p) :
    y ∉ X.ball x d := by
  intro hy
  obtain ⟨q, hql, hqnb, hq⟩ := X.mem_ball_iff_nonbacktracking.1 hy
  rcases p.eq_nil_or_concat with rfl | ⟨p', e, rfl⟩
  · simp at hl
  · rw [List.concat_eq_append] at hl hp hnb
    have hp' := X.walkFromTo_concat.1 hp
    have hl' : p'.length = d := by simpa using hl
    have hin : ∀ h ∈ p' ++ [e], X.vtx h ∈ X.ball x d ∧ X.head h ∈ X.ball x d := by
      intro h hh
      rcases List.mem_append.1 hh with hh | hh
      · exact X.mem_ball_of_mem_walk hp'.1 hl'.le hh
      · rw [List.mem_singleton.1 hh]
        exact ⟨X.mem_ball.2 ⟨p', hl'.le, hp'.1⟩, hp'.2 ▸ hy⟩
    have := hT.walk_unique X hp hq hnb hqnb hin fun h hh => X.mem_ball_of_mem_walk hq hql hh
    rw [← this] at hql
    omega

/-- **Tree balls by layers.** The ball of radius `d` at `x` is a tree ball exactly when the ends
of the nonbacktracking walks of length at most `d` from `x` are distinct and no such walk of
length `d + 1` ends in the ball. -/
theorem isTreeBall_iff_walks {d : ℕ} :
    ((ends X outL x d).Nodup ∧ ∀ p ∈ walks X outL x d, endOf X x p ∉ ends X outL x d) ↔
      X.IsTreeBall x d := by
  rw [ends, List.nodup_map_iff_inj_on (nodup_walksLE hL d)]
  constructor
  · rintro ⟨hU, hB⟩
    -- uniqueness of the walks and the boundary condition, on walks
    have U : ∀ {p q : List H} {y : V}, p.length ≤ d → q.length ≤ d → X.WalkFromTo x p y →
        X.WalkFromTo x q y → X.IsNonbacktracking p → X.IsNonbacktracking q → p = q :=
      fun hp hq hwp hwq hnp hnq => hU _ ((mem_walksLE hL).2 ⟨hp, ⟨_, hwp⟩, hnp⟩) _
        ((mem_walksLE hL).2 ⟨hq, ⟨_, hwq⟩, hnq⟩) (by rw [endOf_eq hwp, endOf_eq hwq])
    have B : ∀ {p : List H} {y : V}, p.length = d + 1 → X.WalkFromTo x p y →
        X.IsNonbacktracking p → y ∉ X.ball x d := fun hl hw hnb hy => by
      refine hB _ ((mem_walks hL).2 ⟨hl, ⟨_, hw⟩, hnb⟩) ?_
      rw [endOf_eq hw]
      exact (mem_ends hL).2 hy
    -- a walk to every vertex of the ball
    have hP : ∀ y, ∃ p : List H, y ∈ X.ball x d →
        X.IsNonbacktracking p ∧ X.WalkFromTo x p y ∧ p.length ≤ d := by
      intro y
      by_cases hy : y ∈ X.ball x d
      · obtain ⟨p, hl, hnb, hp⟩ := X.mem_ball_iff_nonbacktracking.1 hy
        exact ⟨p, fun _ => ⟨hnb, hp, hl⟩⟩
      · exact ⟨[], fun h => absurd h hy⟩
    choose P hP using hP
    -- every arc inside the ball goes one step up or one step down
    have step : ∀ e, X.vtx e ∈ X.ball x d → X.head e ∈ X.ball x d →
        (∃ q', P (X.vtx e) = q' ++ [X.opp e] ∧ P (X.head e) = q') ∨
          P (X.head e) = P (X.vtx e) ++ [e] := by
      intro e h1 h2
      obtain ⟨n1, w1, l1⟩ := hP _ h1
      obtain ⟨n2, w2, l2⟩ := hP _ h2
      by_cases hlast : (P (X.vtx e)).getLast? = some (X.opp e)
      · obtain ⟨q', hq'⟩ := List.getLast?_eq_some_iff.1 hlast
        rw [hq'] at w1 n1 l1
        have w1' := X.walkFromTo_concat.1 w1
        exact Or.inl ⟨q', hq', (U l2 (by simp at l1; omega) w2 w1'.1 n2
          (List.IsChain.left_of_append n1))⟩
      · right
        have nb : X.IsNonbacktracking (P (X.vtx e) ++ [e]) := by
          refine List.IsChain.append n1 (List.isChain_singleton e) fun a ha b hb => ?_
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          intro h
          have : a = X.opp e := by rw [h, X.opp_opp]
          exact hlast (this ▸ ha)
        have w : X.WalkFromTo x (P (X.vtx e) ++ [e]) (X.head e) :=
          X.walkFromTo_concat.2 ⟨w1, rfl⟩
        rcases Nat.lt_or_ge (P (X.vtx e)).length d with hlt | hge
        · exact U l2 (by simp; omega) w2 w n2 nb
        · exact absurd h2 (B (by simp; omega) w nb)
    -- the vertex of a cycle farthest from the centre
    intro c hc hin
    obtain ⟨t₀, hct⟩ := hc.2.1
    have hheads : ∀ e ∈ c, ∃ k ∈ c, X.vtx k = X.head e := fun e he =>
      List.mem_map.1 (WalkFromTo.head_mem_map_vtx X hct he)
    obtain ⟨f, hf, hmax⟩ := c.toFinset.exists_max_image (fun e => (P (X.vtx e)).length)
      ⟨_, List.mem_toFinset.2 (List.getLast_mem hc.1)⟩
    rw [List.mem_toFinset] at hf
    simp only [List.mem_toFinset] at hmax
    obtain ⟨e, he, hef, hfe⟩ := IsCycle.exists_pred X hc hf
    have hfb : X.head f ∈ X.ball x d := by
      obtain ⟨k, hk, hkf⟩ := hheads f hf
      exact hkf ▸ hin k hk
    rcases step e (hin e he) (hef ▸ hin f hf) with ⟨q', h1, h2⟩ | h1
    · have := hmax e he
      rw [h1, ← h2, hef] at this
      simp at this
    · rw [hef] at h1
      rcases step f (hin f hf) hfb with ⟨q', h3, -⟩ | h3
      · rw [h1] at h3
        have := List.singleton_inj.1 (List.append_inj' h3 rfl).2
        exact hfe (by rw [this, X.opp_opp])
      · obtain ⟨k, hk, hkf⟩ := hheads f hf
        have := hmax k hk
        rw [hkf, h3] at this
        simp at this
  · intro hT
    refine ⟨fun p hp q hq he => ?_, fun p hp hpe => ?_⟩
    · obtain ⟨hl, ⟨y, hy⟩, hnb⟩ := (mem_walksLE hL).1 hp
      obtain ⟨hl', ⟨y', hy'⟩, hnb'⟩ := (mem_walksLE hL).1 hq
      rw [endOf_eq hy, endOf_eq hy'] at he
      subst he
      exact hT.walk_unique X hy hy' hnb hnb' (fun h hh => X.mem_ball_of_mem_walk hy hl hh)
        fun h hh => X.mem_ball_of_mem_walk hy' hl' hh
    · obtain ⟨hl, ⟨y, hy⟩, hnb⟩ := (mem_walks hL).1 hp
      rw [endOf_eq hy] at hpe
      exact IsTreeBall.not_mem_ball hT hl hy hnb ((mem_ends hL).1 (by simpa [ends] using hpe))

end BallWalks

end GraphLinear.KernelMachine
