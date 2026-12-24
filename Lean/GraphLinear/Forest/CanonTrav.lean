import GraphLinear.Forest.Ancestors
import GraphLinear.Forest.CodeOrder
import GraphLinear.Forest.Traversal

/-!
# Canonical traversals exist and enumerate each subtree once

Listing the children of every vertex in nondecreasing order of their codes and recursing gives a
canonical traversal of every subtree of an acyclic forest, and listing the roots in the same way
gives a canonical traversal of the forest (records lem::forest). A canonical traversal of the
subtree at `v` lists every vertex of the subtree exactly once, starting at `v`: the subtrees of
distinct children are disjoint. A canonical traversal of the forest lists every vertex exactly
once, so the labelling read off it is a bijection and `forestCanonRel` has an admissible output.
-/

namespace GraphLinear.Forest

open Finset

/-! ### Lists related elementwise -/

section Forall₂

variable {α β : Type*} {R : α → β → Prop}

/-- A list whose elements are all related to something is related elementwise to a list. -/
theorem exists_forall₂ : ∀ {l : List α}, (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := exists_forall₂ (l := l) fun x hx => h x (by simp [hx])
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

/-- Every element of the left list is related to an element of the right list. -/
theorem forall₂_exists_of_mem_left {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α}
    (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' l l' hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, by simp [hb], h⟩

/-- Every element of the right list is related to an element of the left list. -/
theorem forall₂_exists_of_mem_right {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b : β}
    (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | @cons a' b' l l' hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a', by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

/-- A pairwise relation transfers along an elementwise relation. -/
theorem pairwise_of_forall₂ {P : α → α → Prop} {Q : β → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (hPQ : ∀ a ∈ l, ∀ a' ∈ l, ∀ b b', R a b → R a' b' → P a a' → Q b b')
    (hP : l.Pairwise P) : l'.Pairwise Q := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a b l l' hab t ih =>
    rw [List.pairwise_cons] at hP ⊢
    refine ⟨fun b' hb' => ?_, ih (fun x hx x' hx' => hPQ x (by simp [hx]) x' (by simp [hx'])) hP.2⟩
    obtain ⟨a', ha', hr⟩ := forall₂_exists_of_mem_right t hb'
    exact hPQ a (by simp) a' (by simp [ha']) b b' hab hr (hP.1 a' ha')

end Forall₂

namespace RForest

variable {N : ℕ} {F : RForest N}

/-! ### Traversals of subtrees -/

/-- A traversal with any fuel enumerates the subtree once, starting at its root. -/
theorem travAux_spec (hF : F.Acyclic) {k : ℕ} {v : Fin N} {τ : List (Fin N)}
    (h : F.travAux k v τ) : τ.Nodup ∧ (∀ x, x ∈ τ ↔ x ∈ F.desc v) ∧ τ.head? = some v := by
  induction k generalizing v τ with
  | zero => exact h.elim
  | succ k ih =>
    obtain ⟨cs, ts, hcs, hcsm, -, hts, rfl⟩ := h
    have hmem : ∀ x, x ∈ ts.flatten ↔ ∃ c ∈ cs, x ∈ F.desc c := by
      intro x
      rw [List.mem_flatten]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨c, hc, hct⟩ := forall₂_exists_of_mem_right hts ht
        exact ⟨c, hc, ((ih hct).2.1 x).1 hx⟩
      · rintro ⟨c, hc, hx⟩
        obtain ⟨t, ht, hct⟩ := forall₂_exists_of_mem_left hts hc
        exact ⟨t, ht, ((ih hct).2.1 x).2 hx⟩
    refine ⟨?_, fun x => ?_, rfl⟩
    · rw [List.nodup_cons, List.nodup_flatten]
      refine ⟨fun hv => ?_, fun t ht => ?_, ?_⟩
      · obtain ⟨c, hc, hvc⟩ := (hmem v).1 hv
        exact parent_not_mem_desc hF (mem_children.1 ((hcsm c).1 hc)) hvc
      · obtain ⟨c, _, hct⟩ := forall₂_exists_of_mem_right hts ht
        exact (ih hct).1
      · refine pairwise_of_forall₂ hts (fun c hc c' hc' t t' hct hct' hne => ?_) hcs
        have hd := disjoint_desc_of_parent hF (mem_children.1 ((hcsm c).1 hc))
          (mem_children.1 ((hcsm c').1 hc')) hne
        intro x hx hx'
        exact Finset.disjoint_left.1 hd (((ih hct).2.1 x).1 hx) (((ih hct').2.1 x).1 hx')
    · rw [List.mem_cons, hmem, mem_desc_iff_eq_or hF]
      constructor
      · rintro (h | ⟨c, hc, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, (hcsm c).1 hc, hx⟩
      · rintro (h | ⟨c, hc, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, (hcsm c).2 hc, hx⟩

/-- A traversal with fuel above the height of the subtree exists. -/
theorem exists_travAux {k : ℕ} {v : Fin N} (h : ∀ x, F.anc x k ≠ some v) :
    ∃ τ, F.travAux k v τ := by
  induction k generalizing v with
  | zero => exact absurd (F.anc_zero v) (h v)
  | succ k ih =>
    obtain ⟨cs, hcs, hsorted⟩ := exists_list_pairwise_map (F.children v) F.code
    have hmem : ∀ c, c ∈ cs ↔ c ∈ F.children v := fun c => by
      rw [← Multiset.mem_coe, hcs]
      rfl
    obtain ⟨ts, hts⟩ := exists_forall₂ (R := F.travAux k) (l := cs) fun c hc =>
      ih (forall_anc_ne_of_parent h (mem_children.1 ((hmem c).1 hc)))
    have hnd : cs.Nodup := by
      rw [← Multiset.coe_nodup, hcs]
      exact (F.children v).nodup
    exact ⟨v :: ts.flatten, cs, ts, hnd, hmem, hsorted, hts, rfl⟩

/-- Every subtree of an acyclic forest has a canonical traversal. -/
theorem exists_isCanonTrav (hF : F.Acyclic) (v : Fin N) : ∃ τ, F.IsCanonTrav v τ :=
  exists_travAux fun x => hF.anc_ne v x

/-- A canonical traversal enumerates the subtree once, starting at its root. -/
theorem IsCanonTrav.nodup_mem (hF : F.Acyclic) {v : Fin N} {τ : List (Fin N)}
    (h : F.IsCanonTrav v τ) : τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v :=
  travAux_spec hF h

/-! ### Traversals of forests -/

/-- Every acyclic forest has a canonical traversal. -/
theorem exists_isCanonForestTrav (hF : F.Acyclic) : ∃ τ, F.IsCanonForestTrav τ := by
  obtain ⟨rs, hrs, hsorted⟩ := exists_list_pairwise_map F.roots F.code
  have hmem : ∀ r, r ∈ rs ↔ r ∈ F.roots := fun r => by
    rw [← Multiset.mem_coe, hrs]
    rfl
  obtain ⟨ts, hts⟩ := exists_forall₂ (R := F.IsCanonTrav) (l := rs) fun r _ =>
    exists_isCanonTrav hF r
  have hnd : rs.Nodup := by
    rw [← Multiset.coe_nodup, hrs]
    exact F.roots.nodup
  exact ⟨ts.flatten, rs, hnd, hmem, hsorted, ts, hts, rfl⟩

/-- A canonical traversal of the forest lists every vertex exactly once. -/
theorem IsCanonForestTrav.nodup_mem (hF : F.Acyclic) {τ : List (Fin N)}
    (h : F.IsCanonForestTrav τ) : τ.Nodup ∧ ∀ x, x ∈ τ := by
  obtain ⟨rs, hrs, hrsm, -, ts, hts, rfl⟩ := h
  refine ⟨?_, fun x => ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun t ht => ?_, pairwise_of_forall₂ hts (fun r hr r' hr' t t' ht ht' hne => ?_) hrs⟩
    · obtain ⟨r, _, hrt⟩ := forall₂_exists_of_mem_right hts ht
      exact (hrt.nodup_mem hF).1
    · have hd := disjoint_desc_of_roots hF (mem_roots.1 ((hrsm r).1 hr))
        (mem_roots.1 ((hrsm r').1 hr')) hne
      intro x hx hx'
      exact Finset.disjoint_left.1 hd (((ht.nodup_mem hF).2.1 x).1 hx)
        (((ht'.nodup_mem hF).2.1 x).1 hx')
  · obtain ⟨r, hr, hx⟩ := exists_root_mem_desc hF x
    obtain ⟨t, ht, hrt⟩ := forall₂_exists_of_mem_left hts ((hrsm r).2 hr)
    exact List.mem_flatten.2 ⟨t, ht, ((hrt.nodup_mem hF).2.1 x).2 hx⟩

end RForest

/-- A list that contains every vertex exactly once gives the labelling by positions. -/
theorem exists_travLabels {N : ℕ} {τ : List (Fin N)} (hnd : τ.Nodup) (hall : ∀ x, x ∈ τ) :
    ∃ π, TravLabels τ π := by
  have hlen : τ.length = N := by
    rw [← List.toFinset_card_of_nodup hnd,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x)]
    simp
  let f : Fin N → Fin N := fun v =>
    ⟨τ.idxOf v, lt_of_lt_of_eq (List.idxOf_lt_length_iff.2 (hall v)) hlen⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have h : τ.idxOf v = τ.idxOf w := congrArg Fin.val hvw
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hall v)),
      ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hall w))]
    simp only [h]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun v => ?_⟩
  show τ[τ.idxOf v]? = some v
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 (hall v)), List.getElem_idxOf]

/-- Every acyclic rooted forest has an admissible canonical labelling. -/
theorem exists_forestCanonRel {N : ℕ} {F : RForest N} (hF : F.Acyclic) :
    ∃ π, forestCanonRel F π := by
  obtain ⟨τ, hτ⟩ := RForest.exists_isCanonForestTrav hF
  obtain ⟨hnd, hall⟩ := hτ.nodup_mem hF
  obtain ⟨π, hπ⟩ := exists_travLabels hnd hall
  exact ⟨π, hF, τ, hτ, hπ⟩

end GraphLinear.Forest
