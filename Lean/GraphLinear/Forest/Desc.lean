import GraphLinear.Forest.Ancestors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ancestors, subtrees and code lengths in acyclic rooted forests

In an acyclic rooted forest no vertex is its own proper ancestor, every vertex has exactly one
root among its ancestors, and the subtrees of the roots partition the vertices. The subtree of
a vertex is the vertex together with the subtrees of its children, disjointly. Consequently the
code of a subtree has length twice the size of the subtree (`length_code`): every vertex
contributes its mark and its number of children (records lem::forest).
-/

namespace GraphLinear.Forest.RForest

open Finset

variable {N : ℕ} {F : RForest N}

theorem anc_add_bind (F : RForest N) (v : Fin N) (j k : ℕ) :
    F.anc v (j + k) = (F.anc v j).bind fun u => F.anc u k := by
  induction k with
  | zero =>
    cases F.anc v j <;> rfl
  | succ k ih =>
    rw [← add_assoc, anc_succ, ih]
    cases F.anc v j with
    | none => rfl
    | some u => simp [anc_succ]

theorem anc_one (F : RForest N) (v : Fin N) : F.anc v 1 = F.parent v := rfl

/-- No vertex of an acyclic forest is its own proper ancestor. -/
theorem anc_ne_self (hF : F.Acyclic) {v : Fin N} {k : ℕ} (hk : 0 < k) : F.anc v k ≠ some v := by
  intro h
  have hm : ∀ m, F.anc v (m * k) = some v := by
    intro m
    induction m with
    | zero => simp [anc_zero]
    | succ m ih => rw [Nat.succ_mul, anc_add_bind, ih, Option.bind_some, h]
  have := anc_eq_none_of_le (hF v) (Nat.le_mul_of_pos_right N hk)
  rw [hm N] at this
  cases this

/-- Every vertex of an acyclic forest has a root among its ancestors, below `N` steps. -/
theorem exists_anc_root (hF : F.Acyclic) (v : Fin N) :
    ∃ k < N, ∃ r, F.anc v k = some r ∧ F.parent r = none := by
  have hex : ∃ k, F.anc v (k + 1) = none := ⟨N - 1, by rw [Nat.sub_add_cancel v.pos]; exact hF v⟩
  classical
  set k := Nat.find hex
  have hk : F.anc v (k + 1) = none := Nat.find_spec hex
  have hk' : F.anc v k ≠ none := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, anc_zero]
      simp
    · have := Nat.find_min hex (m := k - 1) (by omega)
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hk'
  refine ⟨k, ?_, r, hr, ?_⟩
  · by_contra hN
    exact hk' (anc_eq_none_of_le (hF v) (by omega))
  · rw [anc_succ, hr] at hk
    exact hk

/-- The root above a vertex is unique. -/
theorem eq_of_anc_root {v r r' : Fin N} {k k' : ℕ} (h : F.anc v k = some r)
    (hr : F.parent r = none) (h' : F.anc v k' = some r') (hr' : F.parent r' = none) :
    r = r' := by
  have key : ∀ {a b : ℕ} {x y : Fin N}, F.anc v a = some x → F.parent x = none → a < b →
      F.anc v b ≠ some y := by
    intro a b x y ha hx hab hb
    have : F.anc v (a + 1) = none := by rw [anc_succ, ha]; exact hx
    rw [anc_eq_none_of_le this hab] at hb
    cases hb
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd h' (key h hr hlt)
  · rw [h] at h'
    exact Option.some_injective _ h'
  · exact absurd h (key h' hr' hlt)

theorem mem_desc {v w : Fin N} : w ∈ F.desc v ↔ ∃ k ∈ range N, F.anc w k = some v := by
  simp [desc]

/-- In an acyclic forest every vertex lies in the subtree of exactly one root. -/
theorem existsUnique_root_mem_desc (hF : F.Acyclic) (w : Fin N) :
    ∃! r, r ∈ F.roots ∧ w ∈ F.desc r := by
  obtain ⟨k, hk, r, hr, hroot⟩ := exists_anc_root hF w
  refine ⟨r, ⟨mem_roots.2 hroot, mem_desc.2 ⟨k, mem_range.2 hk, hr⟩⟩, ?_⟩
  rintro r' ⟨hr', hw⟩
  obtain ⟨k', -, hk'⟩ := mem_desc.1 hw
  exact (eq_of_anc_root hr hroot hk' (mem_roots.1 hr')).symm

/-- The subtrees of the roots of an acyclic forest are disjoint. -/
theorem disjoint_desc_roots (hF : F.Acyclic) {r r' : Fin N} (hr : r ∈ F.roots)
    (hr' : r' ∈ F.roots) (hne : r ≠ r') : Disjoint (F.desc r) (F.desc r') := by
  rw [disjoint_left]
  intro w hw hw'
  exact hne ((existsUnique_root_mem_desc hF w).unique ⟨hr, hw⟩ ⟨hr', hw'⟩)

theorem biUnion_desc_roots (hF : F.Acyclic) : F.roots.biUnion F.desc = univ := by
  refine eq_univ_of_forall fun w => mem_biUnion.2 ?_
  obtain ⟨r, ⟨hr, hw⟩, -⟩ := existsUnique_root_mem_desc hF w
  exact ⟨r, hr, hw⟩

/-- The subtrees of the roots of an acyclic forest cover the `N` vertices once. -/
theorem sum_card_desc_roots (hF : F.Acyclic) : ∑ r ∈ F.roots, #(F.desc r) = N := by
  rw [← card_biUnion fun r hr r' hr' hne => disjoint_desc_roots hF hr hr' hne,
    biUnion_desc_roots hF, card_univ, Fintype.card_fin]

/-! ### Subtrees by bounded depth and code lengths -/

/-- The vertices of the subtree at `v` within fewer than `k` steps below `v`. -/
def descLt (F : RForest N) (k : ℕ) (v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => ∃ j < k, F.anc w j = some v

theorem mem_descLt {k : ℕ} {v w : Fin N} : w ∈ F.descLt k v ↔ ∃ j < k, F.anc w j = some v := by
  simp [descLt]

theorem descLt_succ (k : ℕ) (v : Fin N) :
    F.descLt (k + 1) v = insert v ((F.children v).biUnion (F.descLt k)) := by
  ext w
  simp only [mem_descLt, mem_insert, mem_biUnion, mem_children]
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero =>
      rw [anc_zero] at h
      exact Or.inl (Option.some_injective _ h)
    | succ j =>
      rw [anc_succ] at h
      cases hc : F.anc w j with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc, Option.bind_some] at h
        exact Or.inr ⟨c, h, j, by omega, hc⟩
  · rintro (rfl | ⟨c, hc, j, hj, h⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨j + 1, by omega, by rw [anc_succ, h, Option.bind_some, hc]⟩

theorem not_mem_descLt_child (hF : F.Acyclic) {k : ℕ} {v c : Fin N} (hc : F.parent c = some v) :
    v ∉ F.descLt k c := by
  rw [mem_descLt]
  rintro ⟨j, -, h⟩
  exact anc_ne_self hF (k := j + 1) (by omega) (by rw [anc_succ, h, Option.bind_some, hc])

theorem disjoint_descLt_children (hF : F.Acyclic) {k : ℕ} {v c c' : Fin N}
    (hc : F.parent c = some v) (hc' : F.parent c' = some v) (hne : c ≠ c') :
    Disjoint (F.descLt k c) (F.descLt k c') := by
  rw [disjoint_left]
  intro w hw hw'
  obtain ⟨j, -, hj⟩ := mem_descLt.1 hw
  obtain ⟨j', -, hj'⟩ := mem_descLt.1 hw'
  have key : ∀ {a b : ℕ} {x y : Fin N}, F.anc w a = some x → F.anc w b = some y →
      F.parent x = some v → F.parent y = some v → a < b → False := by
    intro a b x y ha hb hx hy hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + d + 1 = a + (d + 1) by omega, anc_add_bind, ha, Option.bind_some] at hb
    have h1 : F.anc x (d + 1 + 1) = some v := by rw [anc_succ, hb, Option.bind_some, hy]
    rw [show d + 1 + 1 = 1 + (d + 1) by omega, anc_add_bind, anc_one, hx, Option.bind_some] at h1
    exact anc_ne_self hF (k := d + 1) (by omega) h1
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact key hj hj' hc hc' hlt
  · rw [hj] at hj'
    exact hne (Option.some_injective _ hj')
  · exact key hj' hj hc' hc hlt

theorem card_descLt_succ (hF : F.Acyclic) (k : ℕ) (v : Fin N) :
    #(F.descLt (k + 1) v) = 1 + ∑ c ∈ F.children v, #(F.descLt k c) := by
  rw [descLt_succ, card_insert_of_notMem, card_biUnion, add_comm]
  · intro c hc c' hc' hne
    exact disjoint_descLt_children hF (mem_children.1 hc) (mem_children.1 hc') hne
  · rw [mem_biUnion]
    rintro ⟨c, hc, hv⟩
    exact not_mem_descLt_child hF (mem_children.1 hc) hv

theorem length_node (m : ℕ) (cs : Multiset (List ℕ)) :
    (node m cs).length = 2 + (cs.map List.length).sum := by
  rw [node, List.length_cons, List.length_cons, List.length_flatten]
  have : ((cs.sort (· ≤ ·)).map List.length).sum = (cs.map List.length).sum := by
    conv_rhs => rw [← Multiset.sort_eq cs (· ≤ ·)]
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [this]
  omega

theorem length_codeAux (hF : F.Acyclic) :
    ∀ (k : ℕ) (v : Fin N), (F.codeAux k v).length = 2 * #(F.descLt k v)
  | 0, v => by simp [codeAux, descLt]
  | k + 1, v => by
    rw [codeAux, length_node, card_descLt_succ hF, Multiset.map_map, mul_add, mul_sum]
    have : ((F.children v).val.map (List.length ∘ F.codeAux k)).sum =
        ∑ c ∈ F.children v, 2 * #(F.descLt k c) := by
      rw [Finset.sum_eq_multiset_sum]
      congr 1
      exact Multiset.map_congr rfl fun c _ => length_codeAux hF k c
    rw [this]

theorem descLt_N (v : Fin N) : F.descLt N v = F.desc v := by
  ext w
  rw [mem_descLt, mem_desc]
  simp

/-- The code of a subtree of an acyclic forest has length twice the size of the subtree. -/
theorem length_code (hF : F.Acyclic) (v : Fin N) : (F.code v).length = 2 * #(F.desc v) := by
  rw [code, length_codeAux hF, descLt_N]

theorem depth_eq_zero_iff {v : Fin N} : F.depth v = 0 ↔ F.parent v = none := by
  constructor
  · intro h
    by_contra hp
    have h0 : 0 ∈ (range N).filter (fun k => (F.anc v (k + 1)).isSome) := by
      rw [mem_filter, zero_add, anc_one]
      exact ⟨mem_range.2 v.pos, Option.isSome_iff_ne_none.2 hp⟩
    rw [depth, card_eq_zero] at h
    rw [h] at h0
    simp at h0
  · intro hp
    have hnone : ∀ k, F.anc v (k + 1) = none := fun k =>
      anc_eq_none_of_le (j := 1) (by rw [anc_one, hp]) (by omega)
    rw [depth, card_eq_zero, filter_eq_empty_iff]
    intro k _
    simp [hnone k]

end GraphLinear.Forest.RForest
