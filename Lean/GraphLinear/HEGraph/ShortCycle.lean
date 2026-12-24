import GraphLinear.HEGraph.TreeBall

/-!
# Short cycles in balls that are not tree balls

A ball of radius `a` that is not a tree ball contains a cycle of length at most `2a + 1`
(`pairing prop::balls`). Fix a shortest walk from the centre to every ball vertex. Some arc of a
cycle in the ball is the last arc of neither the shortest walk to its head nor, reversed, of the
shortest walk to its tail: look at a vertex of the cycle farthest from the centre. That arc and the
two shortest walks close a nonbacktracking walk of length at most `2a + 1`, which contains a cycle.
A loop gives a cycle of length one and a pair of parallel edges a cycle of length two.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H)

/-- In a cycle, every arc is preceded (cyclically) by an arc ending at its tail of which it is not
the reverse. -/
theorem IsCycle.exists_pred {c : List H} (hc : X.IsCycle c) {f : H} (hf : f ∈ c) :
    ∃ e ∈ c, X.head e = X.vtx f ∧ f ≠ X.opp e := by
  obtain ⟨-, ⟨t, hct⟩, hnb, hwrap, -⟩ := hc
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hf
  rcases p.eq_nil_or_concat with rfl | ⟨p', e, rfl⟩
  · simp only [List.nil_append] at hct hwrap ⊢
    have hne : f :: q ≠ [] := List.cons_ne_nil _ _
    refine ⟨(f :: q).getLast hne, List.getLast_mem hne, ?_,
      hwrap _ _ (List.getLast?_eq_some_getLast hne) rfl⟩
    have h2 := hct
    rw [← List.dropLast_append_getLast hne, X.walkFromTo_concat] at h2
    rw [h2.2, hct.1]
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hct hnb
    refine ⟨e, by simp, ?_, (List.isChain_append_cons_cons.mp hnb).2.1⟩
    obtain ⟨z, -, h2⟩ := X.walkFromTo_append.mp hct
    exact h2.2.1.symm

/-- A walk bounds the distance between its ends. -/
theorem dist_le_length {v x : V} {w : List H} (hw : X.WalkFromTo v w x) :
    X.dist v x ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

/-- A reachable vertex is reached by a nonbacktracking walk whose length is the distance. -/
theorem exists_nonbacktracking_length_eq_dist {v x : V} {w : List H}
    (hw : X.WalkFromTo v w x) :
    ∃ p : List H, X.IsNonbacktracking p ∧ X.WalkFromTo v p x ∧ p.length = X.dist v x := by
  have hne : {k | ∃ w : List H, w.length = k ∧ X.WalkFromTo v w x}.Nonempty := ⟨_, w, rfl, hw⟩
  obtain ⟨w', hw'len, hw'⟩ := Nat.sInf_mem hne
  obtain ⟨p, hplen, hpnb, hp⟩ := X.exists_nonbacktracking_of_walkFromTo hw'
  exact ⟨p, hpnb, hp, le_antisymm (hplen.trans hw'len.le) (X.dist_le_length hp)⟩

variable [DecidableEq V] [Fintype H]

/-- A ball that is not a tree ball contains a cycle of length at most `2a + 1` all of whose
vertices lie in the ball (the short-cycle lemma of `pairing prop::balls`). -/
theorem exists_short_cycle {v : V} {a : ℕ} (h : ¬ X.IsTreeBall v a) :
    ∃ c, X.IsCycle c ∧ c.length ≤ 2 * a + 1 ∧ ∀ h ∈ c, X.vtx h ∈ X.ball v a := by
  classical
  unfold IsTreeBall at h
  push Not at h
  obtain ⟨c, hc, hcin⟩ := h
  -- a shortest walk to every vertex of the ball
  have hP : ∀ x, ∃ p : List H, x ∈ X.ball v a →
      X.IsNonbacktracking p ∧ X.WalkFromTo v p x ∧ p.length = X.dist v x ∧ p.length ≤ a := by
    intro x
    by_cases hx : x ∈ X.ball v a
    · obtain ⟨⟨w, hw⟩, hd⟩ := X.mem_ball_iff_dist.mp hx
      obtain ⟨p, h1, h2, h3⟩ := X.exists_nonbacktracking_length_eq_dist hw
      exact ⟨p, fun _ => ⟨h1, h2, h3, h3 ▸ hd⟩⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose P hP using hP
  have hlast : ∀ x ∈ X.ball v a, ∀ e, (P x).getLast? = some e →
      X.dist v (X.vtx e) < X.dist v x ∧ X.head e = x := by
    intro x hx e he
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp he
    obtain ⟨-, hw, hlen, -⟩ := hP x hx
    rw [hl] at hw hlen
    obtain ⟨hw1, hw2⟩ := X.walkFromTo_concat.mp hw
    have := X.dist_le_length hw1
    simp only [List.length_append, List.length_singleton] at hlen
    exact ⟨by omega, hw2⟩
  obtain ⟨t, hct⟩ := hc.2.1
  have hheads : ∀ e ∈ c, ∃ k ∈ c, X.vtx k = X.head e := fun e he =>
    List.mem_map.mp (WalkFromTo.head_mem_map_vtx X hct he)
  -- an arc of the cycle that is not the last arc of a shortest walk, in either direction
  obtain ⟨g, hg, hng1, hng2⟩ : ∃ g ∈ c, (P (X.head g)).getLast? ≠ some g ∧
      (P (X.vtx g)).getLast? ≠ some (X.opp g) := by
    obtain ⟨f, hf, hmax⟩ := c.toFinset.exists_max_image (fun e => X.dist v (X.vtx e))
      ⟨_, List.mem_toFinset.mpr (List.getLast_mem hc.1)⟩
    rw [List.mem_toFinset] at hf
    simp only [List.mem_toFinset] at hmax
    obtain ⟨e, he, hef, hfe⟩ := hc.exists_pred X hf
    by_contra hcon
    push Not at hcon
    by_cases he1 : (P (X.head e)).getLast? = some e
    · by_cases hf1 : (P (X.head f)).getLast? = some f
      · obtain ⟨k, hk, hkf⟩ := hheads f hf
        have h1 := (hlast _ (hkf ▸ hcin k hk) f hf1).1
        have h2 := hmax k hk
        rw [hkf] at h2
        omega
      · have h1 := hcon f hf hf1
        rw [hef, h1, Option.some.injEq] at he1
        exact hfe (by rw [← he1, X.opp_opp])
    · have h1 := (hlast _ (hcin e he) _ (hcon e he he1)).1
      have h2 := hmax e he
      change X.dist v (X.head e) < _ at h1
      rw [hef] at h1
      omega
  -- the closed walk through `g` along the two shortest walks
  have hgv := hcin g hg
  have hgh : X.head g ∈ X.ball v a := by
    obtain ⟨k, hk, hkg⟩ := hheads g hg
    exact hkg ▸ hcin k hk
  obtain ⟨hnb1, hw1, -, hl1⟩ := hP _ hgv
  obtain ⟨hnb2, hw2, -, hl2⟩ := hP _ hgh
  have hW : X.WalkFromTo v (P (X.vtx g) ++ g :: (P (X.head g)).reverse.map X.opp) v :=
    X.walkFromTo_append.mpr ⟨_, hw1, X.walkFromTo_cons.mpr ⟨rfl, hw2.reverse⟩⟩
  have hnbW : X.IsNonbacktracking (P (X.vtx g) ++ g :: (P (X.head g)).reverse.map X.opp) := by
    refine List.IsChain.append hnb1 (List.IsChain.cons (hnb2.reverse) fun y hy => ?_)
      fun p hp q hq => ?_
    · simp only [List.head?_map, List.head?_reverse, Option.mem_def, Option.map_eq_some_iff]
        at hy
      obtain ⟨e', he', rfl⟩ := hy
      intro heq
      exact hng1 (by rw [he', X.opp_injective heq])
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hq
      subst hq
      intro heq
      exact hng2 (by rw [hp, heq, X.opp_opp])
  have hinW : ∀ h ∈ P (X.vtx g) ++ g :: (P (X.head g)).reverse.map X.opp,
      X.vtx h ∈ X.ball v a := by
    intro h hh
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hh
    rcases hh with hh | rfl | ⟨k, hk, rfl⟩
    · exact (X.mem_ball_of_mem_walk hw1 hl1 hh).1
    · exact hgv
    · exact (X.mem_ball_of_mem_walk hw2 hl2 hk).2
  have hnd : ¬ ((P (X.vtx g) ++ g :: (P (X.head g)).reverse.map X.opp).map X.vtx ++
      [v]).Nodup := by
    rw [hW.map_vtx_append]
    intro hnd
    exact (List.nodup_cons.mp hnd).1 (WalkFromTo.mem_map_head X hW (by simp))
  obtain ⟨c', hc', hc'W⟩ := X.exists_isCycle_infix hW hnbW hnd
  refine ⟨c', hc', ?_, fun h hh => hinW h (hc'W.subset hh)⟩
  have := hc'W.length_le
  simp only [List.length_append, List.length_cons, List.length_map, List.length_reverse]
    at this
  omega

end GraphLinear.HEGraph
