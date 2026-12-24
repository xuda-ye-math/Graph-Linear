import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distances in acyclic graphs

In an acyclic graph paths are unique. Hence the distances from two adjacent vertices to a vertex
of their component differ by exactly one, at most one neighbour of a vertex is closer to a given
vertex, and a vertex from which the first steps towards two vertices differ lies between them.
These facts drive the analysis of centres and of rooting at the centre (records lem::forest).
-/

namespace GraphLinear.Forest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk through `v` is at least as long as the distance to `v` plus the distance from `v`. -/
theorem dist_add_dist_le_length {u v w : V} (p : G.Walk u w) (hv : v ∈ p.support) :
    G.dist u v + G.dist v w ≤ p.length := by
  classical
  rw [← p.take_spec hv, Walk.length_append]
  exact add_le_add (G.dist_le _) (G.dist_le _)

/-- From a vertex at positive distance from `x`, some neighbour is one step closer to `x`. -/
theorem exists_adj_dist_succ {v x : V} (h : G.Reachable v x) (hne : v ≠ x) :
    ∃ w, G.Adj v w ∧ G.dist w x + 1 = G.dist v x := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ ha q =>
    refine ⟨w, ha, le_antisymm ?_ ?_⟩
    · rw [← hp, Walk.length_cons]
      exact Nat.add_le_add_right (G.dist_le q) 1
    · have h1 := ha.reachable.dist_triangle_left x
      rw [dist_eq_one_iff_adj.2 ha] at h1
      omega

/-- In an acyclic graph the distances from two adjacent vertices to a vertex of their component
differ by exactly one. -/
theorem dist_adj_eq (hG : G.IsAcyclic) {v w x : V} (h : G.Adj v w) (hx : G.Reachable v x) :
    G.dist w x = G.dist v x + 1 ∨ G.dist v x = G.dist w x + 1 := by
  have hne : G.dist v x ≠ G.dist w x := by
    intro heq
    obtain ⟨p, hp, hpl⟩ := (h.symm.reachable.trans hx).exists_path_of_dist
    by_cases hv : v ∈ p.support
    · have h1 := dist_add_dist_le_length p hv
      rw [dist_eq_one_iff_adj.2 h.symm, hpl, ← heq] at h1
      omega
    · obtain ⟨q, hq, hql⟩ := hx.exists_path_of_dist
      have e := (hG.subsingleton_path v x).elim ⟨Walk.cons h p, hp.cons hv⟩ ⟨q, hq⟩
      have h1 := congrArg (fun r : G.Path v x => (r : G.Walk v x).length) e
      simp only [Walk.length_cons] at h1
      omega
  have h1 := h.diff_dist_adj (u := x)
  rw [dist_comm (u := x), dist_comm (u := x)] at h1
  omega

/-- In an acyclic graph at most one neighbour of a vertex is closer to a given vertex. -/
theorem eq_of_adj_of_dist_lt (hG : G.IsAcyclic) {v w₁ w₂ x : V} (h₁ : G.Adj v w₁)
    (h₂ : G.Adj v w₂) (hd₁ : G.dist w₁ x < G.dist v x) (hd₂ : G.dist w₂ x < G.dist v x) :
    w₁ = w₂ := by
  have hvx : G.Reachable v x := Reachable.of_dist_ne_zero (by omega)
  have key : ∀ {w} (h : G.Adj v w), G.dist w x < G.dist v x →
      ∃ p : G.Walk w x, (Walk.cons h p).IsPath := by
    intro w h hd
    obtain ⟨p, hp, hpl⟩ := (h.symm.reachable.trans hvx).exists_path_of_dist
    refine ⟨p, hp.cons fun hv => ?_⟩
    have h1 := dist_add_dist_le_length p hv
    rw [dist_eq_one_iff_adj.2 h.symm, hpl] at h1
    omega
  obtain ⟨p₁, hp₁⟩ := key h₁ hd₁
  obtain ⟨p₂, hp₂⟩ := key h₂ hd₂
  have e := (hG.subsingleton_path v x).elim ⟨_, hp₁⟩ ⟨_, hp₂⟩
  have h1 := congrArg (fun r : G.Path v x => (r : G.Walk v x).snd) e
  simpa using h1

/-- The facts behind `dist_eq_add_of_steps_ne`: the step towards `b` moves one step closer to
`b` and one step away from `x`. -/
private theorem steps_ne_aux (hG : G.IsAcyclic) {m a m' b x : V} (ha : G.Adj m a)
    (hm' : G.Adj m m') (hne : a ≠ m') (hax : G.dist a x < G.dist m x)
    (hmb : G.dist m' b < G.dist m b) :
    G.dist m' b + 1 = G.dist m b ∧ G.dist m' x = G.dist m x + 1 ∧ G.Reachable m b := by
  have hmx : G.Reachable m x := Reachable.of_dist_ne_zero (by omega)
  have hmbr : G.Reachable m b := Reachable.of_dist_ne_zero (by omega)
  refine ⟨?_, ?_, hmbr⟩
  · rcases dist_adj_eq hG hm' hmbr with h | h <;> omega
  · rcases dist_adj_eq hG hm' hmx with h | h
    · exact h
    · exact absurd (eq_of_adj_of_dist_lt hG ha hm' hax (by omega)) hne

/-- In an acyclic graph, if the first steps from `m` towards `x` and towards `b` differ, then `m`
lies between `b` and `x`. -/
theorem dist_eq_add_of_steps_ne (hG : G.IsAcyclic) {m a m' b x : V} (ha : G.Adj m a)
    (hm' : G.Adj m m') (hne : a ≠ m') (hax : G.dist a x < G.dist m x)
    (hmb : G.dist m' b < G.dist m b) : G.dist b x = G.dist b m + G.dist m x := by
  obtain ⟨k, hk⟩ : ∃ k, G.dist m b = k + 1 := ⟨G.dist m b - 1, by omega⟩
  induction k generalizing m a m' with
  | zero =>
    obtain ⟨hm'b, hm'x, hmbr⟩ := steps_ne_aux hG ha hm' hne hax hmb
    have e : m' = b := by
      have h0 : G.dist m' b = 0 := by omega
      rcases dist_eq_zero_iff_eq_or_not_reachable.1 h0 with e | e
      · exact e
      · exact absurd (hm'.symm.reachable.trans hmbr) e
    subst e
    rw [hm'x, dist_comm (u := m'), dist_eq_one_iff_adj.2 hm']
    omega
  | succ k ih =>
    obtain ⟨hm'b, hm'x, hmbr⟩ := steps_ne_aux hG ha hm' hne hax hmb
    have hne' : m' ≠ b := by
      rintro rfl
      simp only [SimpleGraph.dist_self] at hm'b
      omega
    obtain ⟨m'', hm'm'', hd⟩ := exists_adj_dist_succ (hm'.symm.reachable.trans hmbr) hne'
    have hm'' : m ≠ m'' := by
      rintro rfl
      omega
    have h1 := ih hm'.symm hm'm'' hm'' (by omega) (by omega) (by omega)
    rw [h1, dist_comm (u := b), dist_comm (u := b), hm'x]
    omega

end GraphLinear.Forest
