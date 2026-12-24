import GraphLinear.Forest.Rooted

/-!
# Ancestors, descendants, depths and the recursion of codes

In an acyclic rooted forest every chain of parents reaches a root within `N` steps, so a vertex
meets each of its ancestors at exactly one distance. The descendants of `v` are `v` and the
descendants of its children; the subtrees of distinct children, and the trees of distinct
roots, are disjoint. The depth of a vertex is the distance to its root, and a child lies one
level below its parent. Fuel beyond the height of a subtree does not change its code, so the
code of every subtree of an acyclic forest is a code and satisfies the recursion
`code v = node (mark v) {codes of the children}` (records lem::forest).
-/

namespace GraphLinear.Forest

open Finset

namespace RForest

variable {N : ℕ} {F : RForest N}

/-! ### Ancestors -/

/-- Above nothing there is nothing. -/
theorem iterate_step_none (F : RForest N) (k : ℕ) : F.step^[k] none = none :=
  Function.iterate_fixed rfl k

/-- The ancestors of `v` above its parent are the ancestors of the parent. -/
theorem anc_succ' (F : RForest N) (v : Fin N) (k : ℕ) :
    F.anc v (k + 1) = (F.parent v).bind (fun p => F.anc p k) := by
  rw [anc, Function.iterate_succ_apply]
  show F.step^[k] (F.parent v) = _
  cases F.parent v with
  | none => exact F.iterate_step_none k
  | some p => rfl

/-- Climbing `j` steps and then `k` steps is climbing `k + j` steps. -/
theorem anc_add (F : RForest N) (v : Fin N) (j k : ℕ) :
    F.anc v (k + j) = (F.anc v j).bind (fun x => F.anc x k) := by
  rw [anc, Function.iterate_add_apply]
  show F.step^[k] (F.anc v j) = _
  cases F.anc v j with
  | none => exact F.iterate_step_none k
  | some x => rfl

/-- Beyond the root every ancestor is missing. -/
theorem anc_eq_none_of_le {v : Fin N} {j k : ℕ} (h : F.anc v j = none) (hjk : j ≤ k) :
    F.anc v k = none := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, anc_add, h]
  rfl

/-- In an acyclic forest no vertex has an ancestor at distance `N` or more. -/
theorem Acyclic.anc_eq_none (hF : F.Acyclic) (v : Fin N) {k : ℕ} (hk : N ≤ k) :
    F.anc v k = none :=
  anc_eq_none_of_le (hF v) hk

/-- No vertex is an ancestor of `v` at distance `N`: the height of every subtree is below `N`. -/
theorem Acyclic.anc_ne (hF : F.Acyclic) (v x : Fin N) : F.anc x N ≠ some v := by
  rw [hF x]
  simp

/-- In an acyclic forest every ancestor lies at distance below `N`. -/
theorem Acyclic.lt_of_anc_eq_some (hF : F.Acyclic) {v x : Fin N} {k : ℕ}
    (h : F.anc v k = some x) : k < N := by
  by_contra hk
  rw [hF.anc_eq_none v (not_lt.1 hk)] at h
  simp at h

/-- No vertex is its own proper ancestor. -/
theorem Acyclic.anc_ne_self (hF : F.Acyclic) (v : Fin N) {d : ℕ} (hd : 0 < d) :
    F.anc v d ≠ some v := by
  intro h
  have key : ∀ m, F.anc v (d * m) = some v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, anc_add, h]
      exact ih
  have := key N
  rw [hF.anc_eq_none v (Nat.le_mul_of_pos_left N hd)] at this
  simp at this

/-- A vertex meets each of its ancestors at one distance only. -/
theorem Acyclic.eq_of_anc_eq_some (hF : F.Acyclic) {x v : Fin N} {j k : ℕ}
    (hj : F.anc x j = some v) (hk : F.anc x k = some v) : j = k := by
  wlog hjk : j < k generalizing j k
  · rcases lt_or_eq_of_le (not_lt.1 hjk) with h | h
    · exact (this hk hj h).symm
    · exact h.symm
  have h := F.anc_add x j (k - j)
  rw [Nat.sub_add_cancel hjk.le, hk, hj] at h
  exact absurd h.symm (hF.anc_ne_self v (Nat.sub_pos_of_lt hjk))

/-- Every vertex lies below a root. -/
theorem Acyclic.exists_anc_root (hF : F.Acyclic) (x : Fin N) :
    ∃ D r, F.anc x D = some r ∧ F.parent r = none := by
  classical
  have hex : ∃ k, F.anc x (k + 1) = none := ⟨N, anc_eq_none_of_le (hF x) (Nat.le_succ N)⟩
  have hk := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, F.anc x (j + 1) ≠ none := fun j hj => Nat.find_min hex hj
  cases hD : F.anc x (Nat.find hex) with
  | none =>
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
      cases h0 : Nat.find hex with
      | zero =>
        rw [h0] at hD
        simp [anc_zero] at hD
      | succ j => exact ⟨j, rfl⟩
    rw [hj] at hD
    exact absurd hD (hmin j (by omega))
  | some r =>
    refine ⟨Nat.find hex, r, hD, ?_⟩
    rw [anc_succ, hD] at hk
    exact hk

/-! ### Descendants -/

/-- In an acyclic forest the descendants of `v` are the vertices having `v` as an ancestor at
some distance. -/
theorem mem_desc_iff (hF : F.Acyclic) {v x : Fin N} :
    x ∈ F.desc v ↔ ∃ k, F.anc x k = some v := by
  simp only [desc, mem_filter, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, hF.lt_of_anc_eq_some h, h⟩⟩

/-- Every vertex is in its own subtree. -/
theorem mem_desc_self (v : Fin N) : v ∈ F.desc v := by
  simp only [desc, mem_filter, mem_univ, true_and, mem_range]
  exact ⟨0, v.pos, rfl⟩

/-- The subtree of a child lies in the subtree of its parent. -/
theorem mem_desc_of_parent (hF : F.Acyclic) {v c x : Fin N} (hc : F.parent c = some v)
    (hx : x ∈ F.desc c) : x ∈ F.desc v := by
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
  exact (mem_desc_iff hF).2 ⟨k + 1, by rw [anc_succ, hk]; exact hc⟩

/-- The children of a descendant are descendants. -/
theorem mem_desc_of_parent_mem (hF : F.Acyclic) {v x c : Fin N} (hx : x ∈ F.desc v)
    (hc : F.parent c = some x) : c ∈ F.desc v := by
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
  exact (mem_desc_iff hF).2 ⟨k + 1, by rw [anc_succ', hc]; exact hk⟩

/-- The subtree at `v` is `v` and the subtrees of its children. -/
theorem mem_desc_iff_eq_or (hF : F.Acyclic) {v x : Fin N} :
    x ∈ F.desc v ↔ x = v ∨ ∃ c ∈ F.children v, x ∈ F.desc c := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
    cases k with
    | zero => exact Or.inl (Option.some_injective _ hk)
    | succ k =>
      rw [anc_succ] at hk
      cases hxk : F.anc x k with
      | none =>
        rw [hxk] at hk
        simp at hk
      | some c =>
        rw [hxk] at hk
        exact Or.inr ⟨c, mem_children.2 hk, (mem_desc_iff hF).2 ⟨k, hxk⟩⟩
  · rintro (rfl | ⟨c, hc, hx⟩)
    · exact mem_desc_self x
    · exact mem_desc_of_parent hF (mem_children.1 hc) hx

/-- A proper descendant has its parent in the subtree. -/
theorem exists_parent_mem_desc (hF : F.Acyclic) {v x : Fin N} (hx : x ∈ F.desc v)
    (hne : x ≠ v) : ∃ p, F.parent x = some p ∧ p ∈ F.desc v := by
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
  cases k with
  | zero => exact absurd (Option.some_injective _ hk) hne
  | succ k =>
    rw [anc_succ'] at hk
    cases hp : F.parent x with
    | none =>
      rw [hp] at hk
      simp at hk
    | some p =>
      rw [hp] at hk
      exact ⟨p, rfl, (mem_desc_iff hF).2 ⟨k, hk⟩⟩

/-- The parent of `v` is not in the subtree at `v`. -/
theorem parent_not_mem_desc (hF : F.Acyclic) {v p : Fin N} (hp : F.parent v = some p) :
    p ∉ F.desc v := by
  intro h
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 h
  have h1 : F.anc v (k + 1) = some v := by
    rw [anc_succ', hp]
    exact hk
  exact absurd (hF.eq_of_anc_eq_some h1 (F.anc_zero v)) (Nat.succ_ne_zero k)

/-- The subtrees of distinct children are disjoint. -/
theorem disjoint_desc_of_parent (hF : F.Acyclic) {v c c' : Fin N} (hc : F.parent c = some v)
    (hc' : F.parent c' = some v) (hne : c ≠ c') : Disjoint (F.desc c) (F.desc c') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
  obtain ⟨k', hk'⟩ := (mem_desc_iff hF).1 hx'
  have h1 : F.anc x (k + 1) = some v := by
    rw [anc_succ, hk]
    exact hc
  have h2 : F.anc x (k' + 1) = some v := by
    rw [anc_succ, hk']
    exact hc'
  have hkk := Nat.succ_injective (hF.eq_of_anc_eq_some h1 h2)
  subst hkk
  exact hne (Option.some_injective _ (hk.symm.trans hk'))

/-- The trees of distinct roots are disjoint. -/
theorem disjoint_desc_of_roots (hF : F.Acyclic) {r r' : Fin N} (hr : F.parent r = none)
    (hr' : F.parent r' = none) (hne : r ≠ r') : Disjoint (F.desc r) (F.desc r') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, hk⟩ := (mem_desc_iff hF).1 hx
  obtain ⟨k', hk'⟩ := (mem_desc_iff hF).1 hx'
  have above : ∀ {s : Fin N} {j i : ℕ}, F.parent s = none → F.anc x j = some s → j < i →
      F.anc x i = none := by
    intro s j i hs hj hji
    have : F.anc x (j + 1) = none := by
      rw [anc_succ, hj]
      exact hs
    exact anc_eq_none_of_le this hji
  rcases lt_trichotomy k k' with h | rfl | h
  · rw [above hr hk h] at hk'
    simp at hk'
  · exact hne (Option.some_injective _ (hk.symm.trans hk'))
  · rw [above hr' hk' h] at hk
    simp at hk

/-- Every vertex lies in the tree of a root. -/
theorem exists_root_mem_desc (hF : F.Acyclic) (x : Fin N) :
    ∃ r ∈ F.roots, x ∈ F.desc r := by
  obtain ⟨D, r, hD, hr⟩ := hF.exists_anc_root x
  exact ⟨r, mem_roots.2 hr, (mem_desc_iff hF).2 ⟨D, hD⟩⟩

/-! ### Depths -/

/-- The depth is the distance to the root. -/
theorem depth_eq_of_anc (hF : F.Acyclic) {v r : Fin N} {D : ℕ} (hD : F.anc v D = some r)
    (hr : F.parent r = none) : F.depth v = D := by
  have hDN : D < N := hF.lt_of_anc_eq_some hD
  have hnone : F.anc v (D + 1) = none := by
    rw [anc_succ, hD]
    exact hr
  have hset : (range N).filter (fun k => (F.anc v (k + 1)).isSome) = range D := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hk⟩
      by_contra hkD
      rw [anc_eq_none_of_le hnone (by omega : D + 1 ≤ k + 1)] at hk
      simp at hk
    · intro hk
      refine ⟨by omega, ?_⟩
      cases h : F.anc v (k + 1) with
      | none =>
        rw [anc_eq_none_of_le h (by omega : k + 1 ≤ D)] at hD
        simp at hD
      | some _ => rfl
  rw [depth, hset, card_range]

/-- The ancestor at the distance `depth v` is the root of the tree of `v`. -/
theorem exists_anc_depth (hF : F.Acyclic) (v : Fin N) :
    ∃ r, F.anc v (F.depth v) = some r ∧ F.parent r = none := by
  obtain ⟨D, r, hD, hr⟩ := hF.exists_anc_root v
  rw [depth_eq_of_anc hF hD hr]
  exact ⟨r, hD, hr⟩

/-- Depths are below `N`. -/
theorem depth_lt (hF : F.Acyclic) (v : Fin N) : F.depth v < N := by
  obtain ⟨r, h, _⟩ := exists_anc_depth hF v
  exact hF.lt_of_anc_eq_some h

/-- A child lies one level below its parent. -/
theorem depth_of_parent (hF : F.Acyclic) {v c : Fin N} (hc : F.parent c = some v) :
    F.depth c = F.depth v + 1 := by
  obtain ⟨r, h, hr⟩ := exists_anc_depth hF v
  refine depth_eq_of_anc hF ?_ hr
  rw [anc_succ', hc]
  exact h

/-! ### The recursion of codes -/

/-- A height bound for `v` bounds the heights of its children by one less. -/
theorem forall_anc_ne_of_parent {k : ℕ} {v c : Fin N} (h : ∀ x, F.anc x (k + 1) ≠ some v)
    (hc : F.parent c = some v) (x : Fin N) : F.anc x k ≠ some c := by
  intro hx
  apply h x
  rw [anc_succ, hx]
  exact hc

/-- Fuel beyond the height of the subtree does not change the code. -/
theorem codeAux_eq_of_forall_anc_ne {k : ℕ} {v : Fin N} (h : ∀ x, F.anc x k ≠ some v) {j : ℕ}
    (hj : k ≤ j) : F.codeAux j v = F.codeAux k v := by
  induction k generalizing v j with
  | zero => exact absurd (F.anc_zero v) (h v)
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [codeAux, codeAux]
    congr 1
    refine Multiset.map_congr rfl fun c hc => ?_
    exact ih (forall_anc_ne_of_parent h (mem_children.1 hc)) (by omega)

/-- With fuel beyond the height of the subtree, the code is a code. -/
theorem isCode_codeAux {k : ℕ} {v : Fin N} (h : ∀ x, F.anc x k ≠ some v) :
    IsCode (F.codeAux k v) := by
  induction k generalizing v with
  | zero => exact absurd (F.anc_zero v) (h v)
  | succ k ih =>
    rw [codeAux]
    refine isCode_node fun c hc => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
    exact ih (forall_anc_ne_of_parent h (mem_children.1 hd))

/-- With the fuel `N` the code of every subtree of an acyclic forest is a code. -/
theorem isCode_code (hF : F.Acyclic) (v : Fin N) : IsCode (F.code v) :=
  isCode_codeAux fun x => hF.anc_ne v x

/-- Any fuel from `N` on gives the code. -/
theorem codeAux_eq_code (hF : F.Acyclic) (v : Fin N) {j : ℕ} (hj : N ≤ j) :
    F.codeAux j v = F.code v :=
  codeAux_eq_of_forall_anc_ne (fun x => hF.anc_ne v x) hj

/-- The recursion of codes: the fuel `N` suffices in an acyclic forest. -/
theorem code_eq_node (hF : F.Acyclic) (v : Fin N) :
    F.code v = node (F.mark v) ((F.children v).val.map F.code) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := v.pos; omega⟩
  rw [code, codeAux]
  congr 1
  refine Multiset.map_congr rfl fun c hc => ?_
  have hc' : F.parent c = some v := mem_children.1 hc
  show F.codeAux n c = F.codeAux (n + 1) c
  exact (codeAux_eq_of_forall_anc_ne
    (forall_anc_ne_of_parent (fun x => hF.anc_ne v x) hc') (Nat.le_succ n)).symm

end RForest

end GraphLinear.Forest
