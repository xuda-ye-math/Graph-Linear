import GraphLinear.HEGraph.CodeOfIso
import GraphLinear.HEGraph.TreeBall

/-!
# Continuation trees in tree regions (`seeds lem::type`)

The continuation tree of depth `d` below an arc `h` has the vertices `subtreeVerts X d h` (the
ends of the nonbacktracking walks of length at most `d + 1` that start with `h`) and the marked
level count `levelCount X σ d h` (the number of marked ends of the continuation walks of length
exactly `d + 1`). An arc lies in a tree region of depth `d` when its continuation tree lies in a
tree ball. Arc codes depend only on the marks of the continuation tree, root codes only on the
marks of the ball, and equal arc codes give equal marked level counts. With minimum degree three
there are at least `2^d` continuation walks of depth `d`. -/

namespace GraphLinear.Seeds

open Finset HEGraph

section Region

variable {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H] (X : HEGraph V H)

/-- The vertices of the continuation tree of depth `d` below the arc `h` (rooted at its head). -/
def subtreeVerts : ℕ → H → Finset V
  | 0, h => {X.head h}
  | d + 1, h => insert (X.head h) ((X.nextArcs h).biUnion fun k => subtreeVerts d k)

/-- The number of marked ends of the continuation walks of depth `d` below `h`. On a tree region
it is the number of marked vertices at depth `d` below `h`. -/
def levelCount (σ : V → Bool) : ℕ → H → ℕ
  | 0, h => if σ (X.head h) then 1 else 0
  | d + 1, h => ∑ k ∈ X.nextArcs h, levelCount σ d k

/-- The continuation tree of depth `d` below `h` lies in a tree ball: the tail of `h` lies at
distance at most `b'` from the centre of a tree ball of radius `a ≥ b' + d + 1`. Continuations
inherit the property at depth `d - 1` (`InTreeRegion.next`). -/
def InTreeRegion (h : H) (d : ℕ) : Prop :=
  ∃ v a b', X.IsTreeBall v a ∧ X.vtx h ∈ X.ball v b' ∧ b' + d + 1 ≤ a

/-- The continuations of an arc in a tree region of depth `d + 1` lie in a tree region of
depth `d`. -/
theorem InTreeRegion.next {h k : H} {d : ℕ} (hh : InTreeRegion X h (d + 1))
    (hk : k ∈ X.nextArcs h) : InTreeRegion X k d := by
  obtain ⟨v, a, b', hv, hb, hle⟩ := hh
  refine ⟨v, a, b' + 1, hv, ?_, by omega⟩
  rw [(X.mem_nextArcs.mp hk).1]
  exact X.head_mem_ball_succ hb

omit [DecidableEq H] in
/-- The arcs at the centre of a tree ball of radius `d + 1` lie in tree regions of depth `d`. -/
theorem InTreeRegion.of_isTreeBall {v : V} {d : ℕ} (hv : X.IsTreeBall v (d + 1)) {a : H}
    (ha : X.vtx a = v) : InTreeRegion X a d :=
  ⟨v, d + 1, 0, hv, by rw [ha]; exact X.mem_ball_self v 0, by omega⟩

/-- The continuation tree of depth `d` below `h` lies in the ball of radius `d + 1` at the tail
of `h`. -/
theorem subtreeVerts_subset_ball (d : ℕ) (h : H) :
    subtreeVerts X d h ⊆ X.ball (X.vtx h) (d + 1) := by
  induction d generalizing h with
  | zero =>
    intro x hx
    rw [subtreeVerts, mem_singleton] at hx
    subst hx
    exact X.head_mem_ball_succ (X.mem_ball_self _ 0)
  | succ d ih =>
    intro x hx
    rw [subtreeVerts, mem_insert, mem_biUnion] at hx
    have h1 : X.head h ∈ X.ball (X.vtx h) (0 + 1) := X.head_mem_ball_succ (X.mem_ball_self _ 0)
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact X.ball_mono _ (by omega) h1
    · have hx' := ih k hx
      rw [(X.mem_nextArcs.mp hk).1] at hx'
      have := X.ball_subset_ball h1 hx'
      rwa [show 0 + 1 + (d + 1) = d + 1 + 1 by omega] at this

/-- Locality of arc codes: the code below `h` depends only on the marks of its subtree. -/
theorem arcCode_congr {σ σ' : V → Bool} {d : ℕ} {h : H}
    (hσ : ∀ x ∈ subtreeVerts X d h, σ x = σ' x) : X.arcCode σ d h = X.arcCode σ' d h := by
  induction d generalizing h with
  | zero =>
    simp only [arcCode]
    rw [hσ _ (by simp [subtreeVerts])]
  | succ d ih =>
    simp only [arcCode]
    rw [hσ _ (by simp [subtreeVerts])]
    congr 3
    refine Multiset.map_congr rfl fun k hk => ih fun x hx => hσ x ?_
    simp only [Finset.mem_val, mem_filter, mem_univ, true_and] at hk
    simp only [subtreeVerts, mem_insert, mem_biUnion]
    exact Or.inr ⟨k, (X.mem_nextArcs).mpr hk, hx⟩

/-- Locality of root codes: the code at `v` depends only on the marks of the ball. -/
theorem rootCode_congr {σ σ' : V → Bool} {a : ℕ} {v : V}
    (hσ : ∀ x ∈ X.ball v a, σ x = σ' x) : X.rootCode σ a v = X.rootCode σ' a v := by
  cases a with
  | zero =>
    simp only [rootCode]
    rw [hσ v (X.mem_ball_self v 0)]
  | succ d =>
    simp only [rootCode]
    rw [hσ v (X.mem_ball_self v _)]
    congr 3
    refine Multiset.map_congr rfl fun k hk => arcCode_congr X fun x hx => hσ x ?_
    simp only [Finset.mem_val, mem_filter, mem_univ, true_and] at hk
    have := subtreeVerts_subset_ball X d k hx
    rwa [hk] at this

/-- The level count read off a code: at depth `0` the mark of the code, at depth `d + 1` the sum
of the level counts of the child codes. -/
def levelCode : ℕ → ℕ → ℕ
  | 0, c => ((Encodable.decode (α := Bool × List ℕ) c).map fun q => if q.1 then 1 else 0).getD 0
  | d + 1, c => ((Encodable.decode (α := Bool × List ℕ) c).map fun q =>
      (q.2.map (levelCode d)).sum).getD 0

/-- The marked level count is a function of the arc code. -/
theorem levelCount_eq_levelCode (σ : V → Bool) (d : ℕ) (h : H) :
    levelCount X σ d h = levelCode d (X.arcCode σ d h) := by
  induction d generalizing h with
  | zero =>
    simp [levelCount, levelCode, arcCode, Encodable.encodek]
  | succ d ih =>
    simp only [levelCount, levelCode, arcCode, Encodable.encodek, Option.map_some,
      Option.getD_some]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map,
      sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun k _ => ?_
    rw [Function.comp_apply, ih]

/-- `seeds lem::type`, base step (a): equal codes have equal marked level counts. -/
theorem levelCount_eq_of_arcCode_eq {σ σ' : V → Bool} {d : ℕ} {h h' : H}
    (heq : X.arcCode σ d h = X.arcCode σ' d h') : levelCount X σ d h = levelCount X σ' d h' := by
  rw [levelCount_eq_levelCode, levelCount_eq_levelCode, heq]

/-- `seeds lem::type`, base step (c): with minimum degree three every arc has at least two
continuations, so there are at least `2^d` continuation walks of depth `d` (no tree hypothesis;
loops are allowed). -/
theorem two_pow_le_levelCount (hdeg : ∀ v, 3 ≤ X.degree v) (d : ℕ) (h : H) :
    2 ^ d ≤ levelCount X (fun _ => true) d h := by
  induction d generalizing h with
  | zero => simp [levelCount]
  | succ d ih =>
    have hcard : 2 ≤ #(X.nextArcs h) := by
      have h3 := hdeg (X.head h)
      have heq : X.nextArcs h = (univ.filter fun k => X.vtx k = X.head h).erase (X.opp h) := by
        ext k
        simp only [mem_nextArcs, mem_erase, mem_filter, mem_univ, true_and]
        exact and_comm
      have hm : X.opp h ∈ univ.filter fun k => X.vtx k = X.head h :=
        mem_filter.mpr ⟨mem_univ _, rfl⟩
      rw [heq, card_erase_of_mem hm]
      unfold HEGraph.degree at h3
      omega
    calc 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
      _ ≤ #(X.nextArcs h) * 2 ^ d := Nat.mul_le_mul_right _ hcard
      _ = ∑ _k ∈ X.nextArcs h, 2 ^ d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ X.nextArcs h, levelCount X (fun _ => true) d k := sum_le_sum fun k _ => ih k
      _ = levelCount X (fun _ => true) (d + 1) h := rfl

end Region

end GraphLinear.Seeds
