import GraphLinear.Canon.Basic
import GraphLinear.Forest.Labelled

/-!
# Codes characterize rooted trees and forests; the canonical labelling of rooted forests

An isomorphism of marked rooted subtrees carries the code of every subtree with every fuel, so
isomorphic subtrees have equal codes. Conversely, equal labelled lists of two traversals make the
map between equal positions an isomorphism; since canonical traversals of subtrees with equal
codes give equal labelled lists, equal codes mean isomorphic subtrees, and the labelled lists of
canonical traversals agree exactly when the codes agree (records lem::forest).

For forests on `Fin N`, the relabelled forest `π • F` of the labelling read off a traversal is
determined by the labelled list. Hence rooted forests are isomorphic exactly when their multisets
of root codes agree, and the labellings read off canonical traversals (`forestCanonRel`) form a
canonical labelling relation.
-/

namespace GraphLinear.Forest

open Finset

namespace RForest

variable {N N' : ℕ} {F : RForest N} {F' : RForest N'}

/-! ### Isomorphic subtrees have equal codes -/

/-- Isomorphic marked rooted subtrees have equal codes. -/
theorem SubtreeIso.code_eq (hF : F.Acyclic) (hF' : F'.Acyclic) {v : Fin N} {w : Fin N'}
    (h : SubtreeIso F v F' w) : F.code v = F'.code w := by
  classical
  obtain ⟨e, hroot, hmark, hpar⟩ := h
  let f : Fin N → Fin N' := fun y => if hy : y ∈ F.desc v then (e ⟨y, hy⟩ : Fin N') else w
  have hf : ∀ y (hy : y ∈ F.desc v), f y = e ⟨y, hy⟩ := fun y hy => by simp [f, hy]
  have hinj : Set.InjOn f (F.desc v) := by
    intro a ha b hb hab
    rw [hf a ha, hf b hb] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have hchildren : ∀ x ∈ F.desc v, F'.children (f x) = (F.children x).image f := by
    intro x hx
    ext c'
    constructor
    · intro hc'
      have hc'm : c' ∈ F'.desc w :=
        mem_desc_of_parent_mem hF' (by rw [hf x hx]; exact (e ⟨x, hx⟩).2) (mem_children.1 hc')
      set y := e.symm ⟨c', hc'm⟩ with hy_def
      have hey : f y = c' := by
        rw [hf y y.2]
        simp [hy_def]
      refine mem_image.2 ⟨y, mem_children.2 ((hpar y ⟨x, hx⟩).2 ?_), hey⟩
      rw [← hf y y.2, ← hf x hx, hey]
      exact mem_children.1 hc'
    · intro hc'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hc'
      have hym : y ∈ F.desc v := mem_desc_of_parent_mem hF hx (mem_children.1 hy)
      rw [mem_children, hf y hym, hf x hx]
      exact (hpar ⟨y, hym⟩ ⟨x, hx⟩).1 (mem_children.1 hy)
  have key : ∀ j, ∀ x ∈ F.desc v, F'.codeAux j (f x) = F.codeAux j x := by
    intro j
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      intro x hx
      have hsub : ((F.children x : Finset (Fin N)) : Set (Fin N)) ⊆ (F.desc v : Set (Fin N)) :=
        fun y hy => mem_desc_of_parent_mem hF hx (mem_children.1 hy)
      rw [codeAux, codeAux, hchildren x hx, image_val_of_injOn (hinj.mono hsub),
        Multiset.map_map, hf x hx, hmark ⟨x, hx⟩]
      congr 1
      exact Multiset.map_congr rfl fun c hc =>
        ih c (mem_desc_of_parent_mem hF hx (mem_children.1 hc))
  have hv := key (max N N') v (mem_desc_self v)
  rw [codeAux_eq_code hF' _ (le_max_right _ _), codeAux_eq_code hF v (le_max_left _ _),
    hf v (mem_desc_self v), (hroot ⟨v, mem_desc_self v⟩).1 rfl] at hv
  exact hv.symm

/-! ### Equal labelled lists give isomorphisms -/

/-- The entry at position `i` of a labelled list: the mark of the vertex there and the position
of its parent. -/
theorem getElem?_labelled (F : RForest N) {τ : List (Fin N)} {i : ℕ} (hi : i < τ.length) :
    (F.labelled τ)[i]? = some (F.mark τ[i], (F.parent τ[i]).bind fun p => τ.idxOf? p) := by
  simp [labelled, hi]

/-- Equal labelled lists carry parent pointers between equal positions. -/
theorem parent_eq_of_labelled_eq {τ : List (Fin N)} {τ' : List (Fin N')} (hnd : τ.Nodup)
    (hnd' : τ'.Nodup) (h : F.labelled τ = F'.labelled τ') {i j : ℕ} (hi : i < τ.length)
    (hj : j < τ.length) (hi' : i < τ'.length) (hj' : j < τ'.length)
    (hp : F.parent τ[i] = some τ[j]) : F'.parent τ'[i] = some τ'[j] := by
  have h1 := F.getElem?_labelled hi
  rw [h, F'.getElem?_labelled hi', hp] at h1
  have h2 : (F'.parent τ'[i]).bind (fun p => τ'.idxOf? p) = some j := by
    have := (Prod.mk.inj (Option.some_injective _ h1)).2
    rw [this]
    exact (idxOf?_eq_some_iff_of_nodup hnd).2 (List.getElem?_eq_getElem hj)
  obtain ⟨p, hp', hpj⟩ := Option.bind_eq_some_iff.1 h2
  rw [hp']
  rw [idxOf?_eq_some_iff_of_nodup hnd', List.getElem?_eq_getElem hj'] at hpj
  exact congrArg some (Option.some_injective _ hpj).symm

/-- Equal labelled lists of traversals of two subtrees give an isomorphism of the subtrees. -/
theorem subtreeIso_of_labelled_eq {v : Fin N} {w : Fin N'} {τ : List (Fin N)}
    {τ' : List (Fin N')} (hτ : τ.Nodup ∧ (∀ x, x ∈ τ ↔ x ∈ F.desc v) ∧ τ.head? = some v)
    (hτ' : τ'.Nodup ∧ (∀ x, x ∈ τ' ↔ x ∈ F'.desc w) ∧ τ'.head? = some w)
    (h : F.labelled τ = F'.labelled τ') : SubtreeIso F v F' w := by
  obtain ⟨hnd, hmem, hhead⟩ := hτ
  obtain ⟨hnd', hmem', hhead'⟩ := hτ'
  have hlen : τ.length = τ'.length := by simpa [labelled] using congrArg List.length h
  let f : Fin N → Fin N' := fun x => τ'.getD (τ.idxOf x) w
  let g : Fin N' → Fin N := fun y => τ.getD (τ'.idxOf y) v
  have hf : ∀ i (hi : i < τ.length), f τ[i] = τ'[i]'(hlen ▸ hi) := fun i hi => by
    have hi' : i < τ'.length := hlen ▸ hi
    simp [f, hnd.idxOf_getElem, List.getD_eq_getElem?_getD, hi']
  have hg : ∀ i (hi : i < τ'.length), g τ'[i] = τ[i]'(hlen ▸ hi) := fun i hi => by
    have hi' : i < τ.length := hlen ▸ hi
    simp [g, hnd'.idxOf_getElem, List.getD_eq_getElem?_getD, hi']
  have hfm : ∀ x ∈ F.desc v, f x ∈ F'.desc w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
    rw [hf i hi]
    exact (hmem' _).1 (List.getElem_mem _)
  have hgm : ∀ y ∈ F'.desc w, g y ∈ F.desc v := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem' y).2 hy)
    rw [hg i hi]
    exact (hmem _).1 (List.getElem_mem _)
  let e : F.desc v ≃ F'.desc w :=
    { toFun := fun x => ⟨f x, hfm x x.2⟩
      invFun := fun y => ⟨g y, hgm y y.2⟩
      left_inv := fun x => by
        obtain ⟨x, hx⟩ := x
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
        exact Subtype.ext (by simp only [hf i hi, hg i (hlen ▸ hi)])
      right_inv := fun y => by
        obtain ⟨y, hy⟩ := y
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem' y).2 hy)
        exact Subtype.ext (by simp only [hg i hi, hf i (hlen ▸ hi)]) }
  have h0 : 0 < τ.length := List.length_pos_of_ne_nil fun h0 => by simp [h0] at hhead
  have hv : τ[0] = v := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hhead
    exact Option.some_injective _ hhead
  have hw : τ'[0]'(hlen ▸ h0) = w := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hlen ▸ h0)] at hhead'
    exact Option.some_injective _ hhead'
  refine ⟨e, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨x, hx⟩ := x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
    show τ[i] = v ↔ f τ[i] = w
    rw [hf i hi, ← hv, ← hw, hnd.getElem_inj_iff, hnd'.getElem_inj_iff]
  · obtain ⟨x, hx⟩ := x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
    show F'.mark (f τ[i]) = F.mark τ[i]
    have h1 := F.getElem?_labelled hi
    rw [h, F'.getElem?_labelled (hlen ▸ hi)] at h1
    rw [hf i hi]
    exact (Prod.mk.inj (Option.some_injective _ h1)).1
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hmem y).2 hy)
    show F.parent τ[i] = some τ[j] ↔ F'.parent (f τ[i]) = some (f τ[j])
    rw [hf i hi, hf j hj]
    constructor
    · exact parent_eq_of_labelled_eq hnd hnd' h hi hj (hlen ▸ hi) (hlen ▸ hj)
    · exact parent_eq_of_labelled_eq hnd' hnd h.symm (hlen ▸ hi) (hlen ▸ hj) hi hj

/-! ### Codes characterize marked rooted subtrees -/

/-- Codes characterize marked rooted subtrees up to isomorphism, across forests. -/
theorem code_eq_iff_subtreeIso (hF : F.Acyclic) (hF' : F'.Acyclic) (v : Fin N) (w : Fin N') :
    F.code v = F'.code w ↔ SubtreeIso F v F' w := by
  constructor
  · intro hc
    obtain ⟨τ, hτ⟩ := exists_isCanonTrav hF v
    obtain ⟨τ', hτ'⟩ := exists_isCanonTrav hF' w
    exact subtreeIso_of_labelled_eq (hτ.nodup_mem hF) (hτ'.nodup_mem hF')
      (labelled_eq_of_travAux hF hF' hτ hτ' hc)
  · exact SubtreeIso.code_eq hF hF'

/-- Canonical traversals of subtrees give equal labelled trees exactly when the codes agree. -/
theorem labelled_eq_iff (hF : F.Acyclic) (hF' : F'.Acyclic) {v : Fin N} {w : Fin N'}
    {τ : List (Fin N)} {τ' : List (Fin N')} (hτ : F.IsCanonTrav v τ)
    (hτ' : F'.IsCanonTrav w τ') : F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w :=
  ⟨fun h => (subtreeIso_of_labelled_eq (hτ.nodup_mem hF) (hτ'.nodup_mem hF') h).code_eq hF hF',
    labelled_eq_of_travAux hF hF' hτ hτ'⟩

/-! ### Rooted forests -/

/-- The forest relabelled by the labelling read off a traversal is determined by the labelled
list. -/
theorem smul_eq_of_labelled_eq {F F' : RForest N} {τ τ' : List (Fin N)}
    {π π' : Equiv.Perm (Fin N)} (hnd : τ.Nodup) (hnd' : τ'.Nodup) (hπ : TravLabels τ π)
    (hπ' : TravLabels τ' π') (h : F.labelled τ = F'.labelled τ') : π • F = π' • F' := by
  have key : ∀ {G : RForest N} {σ : Equiv.Perm (Fin N)} {ρ : List (Fin N)}, ρ.Nodup →
      TravLabels ρ σ → ∀ i : Fin N,
        (G.labelled ρ)[(i : ℕ)]? = some ((σ • G).mark i, ((σ • G).parent i).map Fin.val) := by
    intro G σ ρ hρ hσ i
    rw [labelled, List.getElem?_map, hσ.getElem?_eq i]
    simp only [Option.map_some, smul_mark, smul_parent, Option.some.injEq, Prod.mk.injEq,
      true_and]
    cases G.parent (σ⁻¹ i) with
    | none => rfl
    | some p =>
      show ρ.idxOf? p = some ((σ p : Fin N) : ℕ)
      exact (idxOf?_eq_some_iff_of_nodup hρ).2 (hσ p)
  have hi : ∀ i : Fin N, ((π • F).mark i, ((π • F).parent i).map Fin.val) =
      ((π' • F').mark i, ((π' • F').parent i).map Fin.val) := fun i => by
    have h1 := key (G := F) hnd hπ i
    rw [h, key hnd' hπ' i] at h1
    exact (Option.some_injective _ h1).symm
  refine RForest.ext (funext fun i => ?_) (funext fun i => (Prod.mk.inj (hi i)).1)
  exact Option.map_injective Fin.val_injective (Prod.mk.inj (hi i)).2

/-- Two rooted forests on `Fin N` are isomorphic exactly when their multisets of root codes
agree. -/
theorem iso_iff_rootCodes_eq {F F' : RForest N} (hF : F.Acyclic) (hF' : F'.Acyclic) :
    (∃ σ : Equiv.Perm (Fin N), σ • F = F') ↔
      F.roots.val.map F.code = F'.roots.val.map F'.code := by
  constructor
  · rintro ⟨σ, rfl⟩
    rw [roots_smul, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun r _ => (code_smul σ F r).symm
  · intro hc
    obtain ⟨π, -, τ, hτ, hπ⟩ := exists_forestCanonRel hF
    obtain ⟨π', -, τ', hτ', hπ'⟩ := exists_forestCanonRel hF'
    have h := smul_eq_of_labelled_eq (hτ.nodup_mem hF).1 (hτ'.nodup_mem hF').1 hπ hπ'
      (labelled_eq_of_isCanonForestTrav hF hF' hτ hτ' hc)
    refine ⟨π'⁻¹ * π, ?_⟩
    rw [mul_smul, h, inv_smul_smul]

/-- Two rooted trees on `Fin N` are isomorphic exactly when the codes of their roots agree. -/
theorem code_eq_iff_iso_of_roots {F F' : RForest N} (hF : F.Acyclic) (hF' : F'.Acyclic)
    {r r' : Fin N} (hr : F.roots = {r}) (hr' : F'.roots = {r'}) :
    F.code r = F'.code r' ↔ ∃ σ : Equiv.Perm (Fin N), σ • F = F' := by
  rw [iso_iff_rootCodes_eq hF hF', hr, hr']
  simp

end RForest

/-- The labellings read off canonical traversals of rooted forests form a canonical labelling
relation. -/
theorem forestCanonRel_isCanonicalRel {N : ℕ} :
    IsCanonicalRel (forestCanonRel (N := N)) := by
  rintro σ π π' F ⟨hF, τ, hτ, hπ⟩ ⟨hσF, τ', hτ', hπ'⟩
  have hc : F.roots.val.map F.code = (σ • F).roots.val.map (σ • F).code :=
    (RForest.iso_iff_rootCodes_eq hF hσF).1 ⟨σ, rfl⟩
  exact (RForest.smul_eq_of_labelled_eq (hτ.nodup_mem hF).1 (hτ'.nodup_mem hσF).1 hπ hπ'
    (RForest.labelled_eq_of_isCanonForestTrav hF hσF hτ hτ' hc)).symm

end GraphLinear.Forest
