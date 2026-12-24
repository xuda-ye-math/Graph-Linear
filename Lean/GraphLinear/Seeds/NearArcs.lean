import GraphLinear.Seeds.RegionWalks

/-!
# Branches pointing away at near centres (`seeds lem::distinct`, step 2)

Let `u ≠ v` lie within distance `2r` of each other, with a tree ball of radius `3r` at `u`. A
marked isomorphism of the radius-`r` balls at `u` and `v` gives equal multisets of arc codes of
depth `r - 1` at `u` and at `v`. Removing the code of the first arc `x₀` of a shortest path from
`u` to `v` and the code of the first arc `y₀` of the reverse path leaves a common code, since the
degree is at least three; it is the code of an arc `x ≠ x₀` at `u` and of an arc `y ≠ y₀` at `v`.
Both arcs lie in tree regions of depth `r - 1` inside the tree ball at `u`, and their continuation
trees are disjoint: the path followed by a walk below `y` is nonbacktracking, so by uniqueness of
walks in tree balls it cannot end where a walk below `x` ends.
-/

namespace GraphLinear.Seeds

open Finset HEGraph

variable {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H] (X : HEGraph V H)

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A walk that starts with the arc `b` starts at the tail of `b`. -/
theorem vtx_eq_of_walkFromTo_head? {y x : V} {w : List H} {b : H} (hw : X.WalkFromTo y w x)
    (hb : w.head? = some b) : X.vtx b = y := by
  cases w with
  | nil => simp at hb
  | cons c w =>
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    exact hw.1

/-- Two multisets of codes of arcs at two vertices of degree at least three that are equal share
a code outside any one prescribed arc on each side. -/
theorem exists_eq_code_of_ne {f : H → ℕ} {u v : V} (hdeg : 3 ≤ X.degree u)
    (hM : (univ.filter fun h => X.vtx h = v).val.map f =
      (univ.filter fun h => X.vtx h = u).val.map f)
    {x₀ y₀ : H} (hx₀ : X.vtx x₀ = u) (hy₀ : X.vtx y₀ = v) :
    ∃ x y : H, X.vtx x = u ∧ X.vtx y = v ∧ x ≠ x₀ ∧ y ≠ y₀ ∧ f x = f y := by
  set A := univ.filter fun h => X.vtx h = u
  set B := univ.filter fun h => X.vtx h = v
  set M := A.val.map f
  have hxA : x₀ ∈ A := mem_filter.mpr ⟨mem_univ _, hx₀⟩
  have hyB : y₀ ∈ B := mem_filter.mpr ⟨mem_univ _, hy₀⟩
  have hA : (A.erase x₀).val.map f = M.erase (f x₀) := by
    rw [erase_val, Multiset.map_erase_of_mem f _ (mem_val.mpr hxA)]
  have hB : (B.erase y₀).val.map f = M.erase (f y₀) := by
    rw [erase_val, Multiset.map_erase_of_mem f _ (mem_val.mpr hyB), hM]
  have hle : ∀ (s : Multiset ℕ) (c : ℕ), Multiset.card s ≤ Multiset.card (s.erase c) + 1 := by
    intro s c
    by_cases hc : c ∈ s
    · rw [Multiset.card_erase_add_one hc]
    · rw [Multiset.erase_of_notMem hc]
      omega
  have hcard : Multiset.card M = X.degree u := by
    rw [Multiset.card_map, card_val]
    rfl
  have h1 := hle M (f x₀)
  have h2 := hle (M.erase (f x₀)) (f y₀)
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < Multiset.card ((M.erase (f x₀)).erase (f y₀)) by omega)
  have heA : e ∈ (A.erase x₀).val.map f := by
    rw [hA]
    exact Multiset.mem_of_mem_erase he
  have heB : e ∈ (B.erase y₀).val.map f := by
    rw [hB, ← Multiset.erase_comm] at *
    exact Multiset.mem_of_mem_erase he
  obtain ⟨x, hx, hfx⟩ := Multiset.mem_map.mp heA
  obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp heB
  rw [mem_val, mem_erase, mem_filter] at hx hy
  exact ⟨x, y, hx.2.2, hy.2.2, hx.1, hy.1, hfx.trans hfy.symm⟩

/-- `seeds lem::distinct`, step 2 (near centres): if `u ≠ v` lie within `2r` and the ball of
radius `3r` at `u` is a tree ball, a marked isomorphism of the radius-`r` balls matches an arc
at `u` with an arc at `v` of equal codes of depth `r - 1`, both in tree regions of depth `r - 1`,
with disjoint continuation trees. The arcs point away from each other: `x` is not the first arc
of a shortest path from `u` to `v`, and `y` is not the first arc of its reverse. -/
theorem exists_away_arcs (hdeg : ∀ v, 3 ≤ X.degree v) {σ : V → Bool} {u v : V} {r : ℕ}
    (hr : 1 ≤ r) (huv : u ≠ v) (hv : v ∈ X.ball u (2 * r)) (hu : X.IsTreeBall u (3 * r))
    (hiso : X.MarkedBallIso σ u v r) :
    ∃ x y : H, X.vtx x = u ∧ X.vtx y = v ∧ X.arcCode σ (r - 1) x = X.arcCode σ (r - 1) y ∧
      InTreeRegion X x (r - 1) ∧ InTreeRegion X y (r - 1) ∧
      Disjoint (subtreeVerts X (r - 1) x) (subtreeVerts X (r - 1) y) := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨P, hPlen, hPnb, hP⟩ := X.mem_ball_iff_nonbacktracking.mp hv
  rcases P.eq_nil_or_concat with rfl | ⟨P', p, rfl⟩
  · exact absurd hP huv
  rw [List.concat_eq_append] at hPlen hPnb hP
  have hpv : X.head p = v := (X.walkFromTo_concat.mp hP).2
  obtain ⟨x₀, Q, hQ⟩ := List.exists_cons_of_ne_nil (show P' ++ [p] ≠ [] by simp)
  have hx₀ : X.vtx x₀ = u := vtx_eq_of_walkFromTo_head? X hP (by rw [hQ]; rfl)
  have hcode := ((X.rootCode_succ_eq_iff σ).mp (MarkedBallIso.rootCode_eq X hiso)).2
  obtain ⟨x, y, hxu, hyv, hxne, hyne, hxy⟩ :=
    exists_eq_code_of_ne X (hdeg u) hcode hx₀ (show X.head p = v from hpv)
  refine ⟨x, y, hxu, hyv, hxy, ⟨u, 3 * (d + 1), 0, hu, by rw [hxu]; exact X.mem_ball_self u 0,
    by omega⟩, ⟨u, 3 * (d + 1), 2 * (d + 1), hu, by rw [hyv]; exact hv, by omega⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨wA, hlA, hhA, hnbA, hwA⟩ := (mem_subtreeVerts X).mp hzx
  obtain ⟨wB, hlB, hhB, hnbB, hwB⟩ := (mem_subtreeVerts X).mp hzy
  rw [hxu] at hwA
  rw [hyv] at hwB
  have hcomb : X.WalkFromTo u ((P' ++ [p]) ++ wB) z := X.walkFromTo_append.mpr ⟨v, hP, hwB⟩
  have hnbc : X.IsNonbacktracking ((P' ++ [p]) ++ wB) := by
    refine List.IsChain.append hPnb hnbB fun a ha b hb => ?_
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
      Option.some.injEq] at ha
    rw [hhB, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    exact hyne
  have heq := hu.walk_unique X hwA hcomb hnbA hnbc
    (fun c hc => X.mem_ball_of_mem_walk hwA (by omega) hc)
    (fun c hc => X.mem_ball_of_mem_walk hcomb (by simp at hPlen hlB ⊢; omega) hc)
  rw [hQ, List.cons_append] at heq
  rw [heq, List.head?_cons, Option.some.injEq] at hhA
  exact hxne hhA.symm

end GraphLinear.Seeds
