import GraphLinear.HEGraph.ShortCycle

/-!
# Disjoint short cycles and the centres of balls that are not tree balls

A half-edge multigraph has `t` disjoint short cycles when it has `t` cycles of length at most
`q` with pairwise disjoint vertex sets. If it has maximum degree at most `Δ` and no `t` disjoint
cycles of length at most `2a + 1`, then at most `(t - 1)(2a + 1)(1 + Δ)^a` vertices have a ball
of radius `a` that is not a tree ball (`badCount_le`, the covering step of
`pairing prop::balls`). Both notions are invariant under isomorphisms.
-/

namespace GraphLinear.HEGraph

open Finset

/-- `X` has `t` pairwise vertex-disjoint cycles, each of length at most `q` (a loop is a cycle of
length one, a pair of parallel edges one of length two). -/
def HasDisjointShortCycles {V H : Type*} (X : HEGraph V H) (q t : ℕ) : Prop :=
  ∃ cs : Fin t → List H, (∀ i, X.IsCycle (cs i) ∧ (cs i).length ≤ q) ∧
    ∀ i i', i ≠ i' → ∀ a ∈ cs i, ∀ a' ∈ cs i', X.vtx a ≠ X.vtx a'

open scoped Classical in
/-- The number of vertices whose ball of radius `a` is not a tree ball. -/
noncomputable def badCount {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H]
    [DecidableEq H] (X : HEGraph V H) (a : ℕ) : ℕ :=
  #(univ.filter fun v => ¬ X.IsTreeBall v a)


variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The covering bound of `pairing prop::balls`: if `X` has maximum degree at most `Δ` and no `t`
vertex-disjoint cycles of length at most `2a + 1`, then at most `(t - 1)(2a + 1)(1 + Δ)^a`
vertices have a ball of radius `a` that is not a tree ball. A maximal
family of disjoint short cycles has at most `t - 1` members and meets every short cycle; a bad
centre `v` has a short cycle in its ball (`exists_short_cycle`), hence lies within distance `a`
of one of the at most `(t - 1)(2a + 1)` vertices of the family (`mem_ball_comm`), and each such
ball has at most `(1 + Δ)^a` vertices (`card_ball_le`). -/
theorem badCount_le (X : HEGraph V H) {a t Δ : ℕ} (hΔ : X.maxDegree ≤ Δ)
    (ht : ¬ X.HasDisjointShortCycles (2 * a + 1) t) :
    X.badCount a ≤ (t - 1) * (2 * a + 1) * (1 + Δ) ^ a := by
  classical
  have hex : ∃ k, ¬ X.HasDisjointShortCycles (2 * a + 1) k := ⟨t, ht⟩
  have hm := Nat.find_spec hex
  have hmt : Nat.find hex ≤ t := Nat.find_min' hex ht
  have hm0 : Nat.find hex ≠ 0 := fun h =>
    hm (h ▸ ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hkt : k ≤ t - 1 := by omega
  obtain ⟨cs, hc, hd⟩ : X.HasDisjointShortCycles (2 * a + 1) k :=
    not_not.mp (Nat.find_min hex (by omega))
  rw [hk] at hm
  -- a disjoint family of maximum size meets every short cycle
  have hmeet : ∀ c, X.IsCycle c → c.length ≤ 2 * a + 1 →
      ∃ i, ∃ e ∈ c, ∃ e' ∈ cs i, X.vtx e = X.vtx e' := by
    intro c hc1 hc2
    by_contra hno
    push Not at hno
    refine hm ⟨Fin.cons c cs, fun i => ?_, fun i i' hii' => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using ⟨hc1, hc2⟩
      | succ j => simpa using hc j
    · induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact absurd rfl hii'
        | succ j' => simpa using hno j'
      | succ j =>
        induction i' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun e he e' he' h => hno j e' he' e he h.symm
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hd j j' fun h => hii' (h ▸ rfl)
  -- every bad centre is near a vertex of the family
  unfold badCount
  refine (card_le_card (t := univ.biUnion fun i =>
    ((cs i).map X.vtx).toFinset.biUnion fun z => X.ball z a) fun v hv => ?_).trans ?_
  · obtain ⟨c, hc1, hc2, hc3⟩ := X.exists_short_cycle (mem_filter.mp hv).2
    obtain ⟨i, e, he, e', he', hee'⟩ := hmeet c hc1 hc2
    simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset, List.mem_map]
    exact ⟨i, X.vtx e', ⟨e', he', rfl⟩, X.mem_ball_comm.mp (hee' ▸ hc3 e he)⟩
  · calc #(univ.biUnion fun i => ((cs i).map X.vtx).toFinset.biUnion fun z => X.ball z a)
        ≤ ∑ i, #(((cs i).map X.vtx).toFinset.biUnion fun z => X.ball z a) := card_biUnion_le
      _ ≤ ∑ _i : Fin k, (2 * a + 1) * (1 + Δ) ^ a := sum_le_sum fun i _ => by
          refine card_biUnion_le.trans ?_
          calc ∑ z ∈ ((cs i).map X.vtx).toFinset, #(X.ball z a)
              ≤ ∑ _z ∈ ((cs i).map X.vtx).toFinset, (1 + Δ) ^ a :=
                sum_le_sum fun z _ => (X.card_ball_le z a).trans (Nat.pow_le_pow_left (by omega) a)
            _ = #((cs i).map X.vtx).toFinset * (1 + Δ) ^ a := by rw [sum_const, smul_eq_mul]
            _ ≤ (2 * a + 1) * (1 + Δ) ^ a :=
                Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simpa using (hc i).2))
      _ = k * ((2 * a + 1) * (1 + Δ) ^ a) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (t - 1) * (2 * a + 1) * (1 + Δ) ^ a := by
          rw [← mul_assoc]
          gcongr

/-- Isomorphisms carry families of disjoint short cycles to such families. -/
theorem Iso.hasDisjointShortCycles_of {V' H' W K : Type*} {X : HEGraph V' H'} {Y : HEGraph W K}
    (φ : X.Iso Y) {q t : ℕ} (h : X.HasDisjointShortCycles q t) : Y.HasDisjointShortCycles q t := by
  obtain ⟨cs, hc, hd⟩ := h
  refine ⟨fun i => (cs i).map φ.hmap,
    fun i => ⟨φ.isCycle_map_iff.mpr (hc i).1, by simpa using (hc i).2⟩, ?_⟩
  intro i i' hii' a ha a' ha' heq
  simp only [List.mem_map] at ha ha'
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := ha'
  rw [φ.vtx_hmap, φ.vtx_hmap] at heq
  exact hd i i' hii' b hb b' hb' (φ.vmap.injective heq)

/-- Isomorphisms preserve families of disjoint short cycles (`Iso.isCycle_map_iff`). -/
theorem Iso.hasDisjointShortCycles_iff {V' H' W K : Type*} {X : HEGraph V' H'} {Y : HEGraph W K}
    (φ : X.Iso Y) (q t : ℕ) : Y.HasDisjointShortCycles q t ↔ X.HasDisjointShortCycles q t :=
  ⟨fun h => φ.symm.hasDisjointShortCycles_of h, fun h => φ.hasDisjointShortCycles_of h⟩

/-- Isomorphisms preserve the number of centres of balls that are not tree balls
(`Iso.isTreeBall_iff`). -/
theorem Iso.badCount_eq {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
    {X : HEGraph V H} {Y : HEGraph W K} (φ : X.Iso Y) (a : ℕ) : Y.badCount a = X.badCount a := by
  unfold badCount
  refine (card_equiv φ.vmap fun v => ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  exact not_congr φ.isTreeBall_iff.symm

end GraphLinear.HEGraph
