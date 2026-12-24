import GraphLinear.Forest.Desc
import GraphLinear.Forest.Rooting

/-!
# Rooting a forest at a set that meets every tree at most once

The general rooting of records lem::forest. Rooting any graph at a vertex set `C` gives acyclic
parent pointers, since the distance to `C` decreases along parents (`rootAt_acyclic`), and the
roots are the vertices of `C` together with the vertices whose component misses `C`
(`mem_roots_rootAt`). When every component meets `C` at most once:
* in a forest the parent of a vertex outside `C` is its unique neighbour closer to `C`
  (`rootAt_parent_eq_some_iff_of_meets`), and the rooted forest is carried along by relabelling
  (`rootAt_smul_of_meets`);
* the subtree of a vertex of `C` is its component (`mem_desc_rootAt_iff`).
-/

namespace GraphLinear.Forest

open Finset SimpleGraph

variable {N : ℕ} {G : Graph N}

/-- Without a vertex of `C` in its component the distance to `C` is `0`. -/
theorem setDist_eq_zero_of_not_reachable {C : Finset (Fin N)} {v : Fin N}
    (h : ¬ ∃ c ∈ C, G.Reachable v c) : setDist G C v = 0 := by
  unfold setDist
  rw [Nat.sInf_eq_zero]
  right
  rw [Set.image_eq_empty]
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hc hr => h ⟨c, hc, hr⟩

/-- The distance to `C` is less than the number of vertices. -/
theorem setDist_lt_card (C : Finset (Fin N)) (v : Fin N) : setDist G C v < N := by
  by_cases h : ∃ c ∈ C, G.Reachable v c
  · exact setDist_lt h
  · rw [setDist_eq_zero_of_not_reachable h]
    exact v.pos

/-- Rooting at any set gives acyclic parent pointers. -/
theorem rootAt_acyclic (m : Fin N → ℕ) (C : Finset (Fin N)) : (rootAt G m C).Acyclic :=
  RForest.acyclic_of_lt (setDist G C) (setDist_lt_card C) fun _ _ h =>
    (rootAt_parent_eq_some h).2.2

/-- A vertex outside `C` whose component meets `C` has a neighbour closer to `C`. -/
theorem exists_adj_setDist_lt_of_reachable {C : Finset (Fin N)} {v : Fin N} (hv : v ∉ C)
    (h : ∃ c ∈ C, G.Reachable v c) : ∃ w, G.Adj v w ∧ setDist G C w < setDist G C v := by
  obtain ⟨c, hc, hr, he⟩ := exists_setDist_eq h
  have hne : v ≠ c := by
    rintro rfl
    exact hv hc
  obtain ⟨w, hw, hd⟩ := exists_adj_dist_succ hr hne
  exact ⟨w, hw, (setDist_le hc (hw.symm.reachable.trans hr)).trans_lt (by omega)⟩

/-- The roots are the vertices of `C` and the vertices whose component misses `C`. -/
theorem mem_roots_rootAt {m : Fin N → ℕ} {C : Finset (Fin N)} {v : Fin N} :
    v ∈ (rootAt G m C).roots ↔ v ∈ C ∨ ¬ ∃ c ∈ C, G.Reachable v c := by
  rw [RForest.mem_roots, rootAt_parent_eq_none_iff]
  by_cases hv : v ∈ C
  · simp [hv]
  · simp only [hv, false_or]
    constructor
    · intro h hr
      exact h (exists_adj_setDist_lt_of_reachable hv hr)
    · rintro h ⟨w, -, hd⟩
      rw [setDist_eq_zero_of_not_reachable h] at hd
      exact Nat.not_lt_zero _ hd

/-- When `C` meets the component of `v` only at `c`, the distance to `C` is the distance to
`c`. -/
theorem setDist_eq_dist {C : Finset (Fin N)}
    (hC : ∀ c ∈ C, ∀ c' ∈ C, G.Reachable c c' → c = c') {v c : Fin N} (hc : c ∈ C)
    (hr : G.Reachable v c) : setDist G C v = G.dist v c := by
  obtain ⟨c', hc', hr', he⟩ := exists_setDist_eq ⟨c, hc, hr⟩
  rw [← he, hC c' hc' c hc (hr'.symm.trans hr)]

/-- In a forest whose components meet `C` at most once, at most one neighbour of a vertex is
closer to `C`. -/
theorem eq_of_adj_setDist_lt (hG : G.IsAcyclic) {C : Finset (Fin N)}
    (hC : ∀ c ∈ C, ∀ c' ∈ C, G.Reachable c c' → c = c') {v w₁ w₂ : Fin N} (h₁ : G.Adj v w₁)
    (hd₁ : setDist G C w₁ < setDist G C v) (h₂ : G.Adj v w₂)
    (hd₂ : setDist G C w₂ < setDist G C v) : w₁ = w₂ := by
  have hex : ∃ c ∈ C, G.Reachable v c := by
    by_contra h
    rw [setDist_eq_zero_of_not_reachable h] at hd₁
    exact Nat.not_lt_zero _ hd₁
  obtain ⟨c, hc, hr⟩ := hex
  rw [setDist_eq_dist hC hc hr, setDist_eq_dist hC hc (h₁.symm.reachable.trans hr)] at hd₁
  rw [setDist_eq_dist hC hc hr, setDist_eq_dist hC hc (h₂.symm.reachable.trans hr)] at hd₂
  exact eq_of_adj_of_dist_lt hG h₁ h₂ hd₁ hd₂

/-- In a forest whose components meet `C` at most once, the parent of a vertex outside `C` is its
neighbour closer to `C`. -/
theorem rootAt_parent_eq_some_iff_of_meets (hG : G.IsAcyclic) {C : Finset (Fin N)}
    (hC : ∀ c ∈ C, ∀ c' ∈ C, G.Reachable c c' → c = c') (m : Fin N → ℕ) (v w : Fin N) :
    (rootAt G m C).parent v = some w ↔ v ∉ C ∧ G.Adj v w ∧ setDist G C w < setDist G C v :=
  rootAt_parent_eq_some_iff_of_unique fun _ _ h₁ hd₁ h₂ hd₂ =>
    eq_of_adj_setDist_lt hG hC h₁ hd₁ h₂ hd₂

/-- Rooting a forest at a set meeting every component at most once is carried along by
relabelling. -/
theorem rootAt_smul_of_meets (hG : G.IsAcyclic) {C : Finset (Fin N)}
    (hC : ∀ c ∈ C, ∀ c' ∈ C, G.Reachable c c' → c = c') (m : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    rootAt (σ • G) (fun v => m (σ⁻¹ v)) (C.map σ.toEmbedding) = σ • rootAt G m C := by
  have hG' : (σ • G).IsAcyclic := (isAcyclic_smul_iff σ G).2 hG
  have hC' : ∀ c ∈ C.map σ.toEmbedding, ∀ c' ∈ C.map σ.toEmbedding,
      (σ • G).Reachable c c' → c = c' := by
    intro c hc c' hc' hr
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hc
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hc'
    simp only [Equiv.toEmbedding_apply] at hr ⊢
    rw [hC a ha b hb ((reachable_smul σ G a b).1 hr)]
  refine RForest.ext (funext fun v => Option.ext fun w => ?_) rfl
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨w, rfl⟩ := σ.surjective w
  rw [rootAt_parent_eq_some_iff_of_meets hG' hC', RForest.parent_smul_apply,
    Option.map_eq_some_iff]
  have e : (∃ a, (rootAt G m C).parent v = some a ∧ σ a = σ w) ↔
      (rootAt G m C).parent v = some w :=
    ⟨fun ⟨a, ha, he⟩ => σ.injective he ▸ ha, fun h => ⟨w, h, rfl⟩⟩
  rw [e, rootAt_parent_eq_some_iff_of_meets hG hC, setDist_smul, setDist_smul, smul_adj_apply,
    mem_map_equiv]
  simp

/-- A vertex is joined in `G` to each of its ancestors when parents are neighbours. -/
theorem reachable_of_anc {F : RForest N} (hpar : ∀ v w, F.parent v = some w → G.Adj v w) :
    ∀ (k : ℕ) {v u : Fin N}, F.anc v k = some u → G.Reachable v u
  | 0, v, u, h => by
    rw [RForest.anc_zero] at h
    cases h
    rfl
  | k + 1, v, u, h => by
    rw [RForest.anc_succ] at h
    cases hk : F.anc v k with
    | none => simp [hk] at h
    | some x =>
      rw [hk, Option.bind_some] at h
      exact (reachable_of_anc hpar k hk).trans (hpar x u h).reachable

/-- When every component meets `C` at most once, the subtree of a vertex of `C` is its
component. -/
theorem mem_desc_rootAt_iff {C : Finset (Fin N)}
    (hC : ∀ c ∈ C, ∀ c' ∈ C, G.Reachable c c' → c = c') (m : Fin N → ℕ) {c : Fin N}
    (hc : c ∈ C) (v : Fin N) : v ∈ (rootAt G m C).desc c ↔ G.Reachable v c := by
  have hpar : ∀ v w, (rootAt G m C).parent v = some w → G.Adj v w :=
    fun _ _ h => (rootAt_parent_eq_some h).2.1
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := RForest.mem_desc.1 h
    exact reachable_of_anc hpar k hk
  · intro h
    obtain ⟨r, hr, hvr⟩ := RForest.exists_root_mem_desc (rootAt_acyclic m C) v
    obtain ⟨k, -, hk⟩ := RForest.mem_desc.1 hvr
    have hrc : G.Reachable r c := (reachable_of_anc hpar k hk).symm.trans h
    rcases mem_roots_rootAt.1 hr with hrC | hno
    · rw [← hC r hrC c hc hrc]
      exact hvr
    · exact absurd ⟨c, hc, hrc⟩ hno

end GraphLinear.Forest
