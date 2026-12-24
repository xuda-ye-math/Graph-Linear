import GraphLinear.Forest.CanonTrav
import GraphLinear.Forest.Desc

/-!
# Decoding rooted forests from labelled traversals

The decode route of records lem::forest. The labelled forest read off a concatenation of
parent-closed pieces is the concatenation of the labelled pieces, each later piece with its
parent positions shifted (`labelled_append`); hence pieces with equal labelled forests give equal
labelled forests (`labelled_flatten_eq`). Two complete enumerations without repetition that give
equal labelled forests determine each other's forest: the permutation aligning them carries one
forest to the other (`smul_eq_of_labelled_eq_of_map`). The labellings read off two complete
enumerations are aligned by `π'⁻¹ * π` (`TravLabels.map_eq`).
-/

namespace GraphLinear.Forest

open Finset

variable {N : ℕ}

/-! ### Positions in lists without repetition -/

theorem idxOf?_eq_some_iff_getElem_of_nodup {l : List (Fin N)} (hl : l.Nodup) {a : Fin N} {j : ℕ} :
    l.idxOf? a = some j ↔ ∃ h : j < l.length, l[j] = a := by
  rw [List.idxOf?_eq_some_iff]
  constructor
  · rintro ⟨h, ha, -⟩
    exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩
    refine ⟨h, ha, fun k hk hka => ?_⟩
    have := (hl.getElem_inj_iff (i := k) (j := j) (hi := by omega) (hj := h)).1 (hka.trans ha.symm)
    omega

theorem idxOf?_append_of_mem {u w : List (Fin N)} {p : Fin N} (hp : p ∈ u) :
    (u ++ w).idxOf? p = u.idxOf? p := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hp)
  unfold List.idxOf? at hi ⊢
  rw [List.findIdx?_append, hi]
  rfl

theorem idxOf?_append_of_not_mem {u w : List (Fin N)} {p : Fin N} (hp : p ∉ u) :
    (u ++ w).idxOf? p = (w.idxOf? p).map (· + u.length) := by
  have hi := (List.idxOf?_eq_none_iff (a := p) (l := u)).2 hp
  unfold List.idxOf? at hi ⊢
  rw [List.findIdx?_append, hi]
  rfl

theorem length_eq_of_nodup {τ : List (Fin N)} (hnd : τ.Nodup) (hall : ∀ v, v ∈ τ) :
    τ.length = N := by
  rw [← List.toFinset_card_of_nodup hnd,
    show τ.toFinset = univ from eq_univ_of_forall fun v => List.mem_toFinset.2 (hall v),
    card_univ, Fintype.card_fin]

/-! ### Labelled forests of concatenations -/

namespace RForest

/-- The parent positions of a labelled forest shifted by `n`. -/
def shiftLabels (n : ℕ) (L : List (ℕ × Option ℕ)) : List (ℕ × Option ℕ) :=
  L.map fun x => (x.1, x.2.map (· + n))

/-- A list of vertices that contains the parent of each of its members. -/
def ParentClosed (F : RForest N) (u : List (Fin N)) : Prop :=
  ∀ x ∈ u, ∀ p, F.parent x = some p → p ∈ u

theorem length_labelled (F : RForest N) (τ : List (Fin N)) : (F.labelled τ).length = τ.length :=
  List.length_map _

theorem labelled_append {F : RForest N} {u w : List (Fin N)} (hnd : (u ++ w).Nodup)
    (hu : F.ParentClosed u) (hw : F.ParentClosed w) :
    F.labelled (u ++ w) = F.labelled u ++ shiftLabels u.length (F.labelled w) := by
  unfold labelled shiftLabels
  rw [List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    cases hp : F.parent x with
    | none => rfl
    | some p =>
      simp only [Option.bind_some]
      rw [idxOf?_append_of_mem (hu x hx p hp)]
  · refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    cases hp : F.parent x with
    | none => simp
    | some p =>
      have hpw := hw x hx p hp
      have hpu : p ∉ u := fun h => List.disjoint_of_nodup_append hnd h hpw
      simp only [Option.bind_some]
      rw [idxOf?_append_of_not_mem hpu]

theorem parentClosed_flatten {F : RForest N} {us : List (List (Fin N))}
    (h : ∀ u ∈ us, F.ParentClosed u) : F.ParentClosed us.flatten := by
  intro x hx p hp
  obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 hx
  exact List.mem_flatten.2 ⟨u, hu, h u hu x hxu p hp⟩

/-- Parent-closed pieces with equal labelled forests give equal labelled forests. -/
theorem labelled_flatten_eq {N' : ℕ} {F : RForest N} {F' : RForest N'}
    {us : List (List (Fin N))} {us' : List (List (Fin N'))}
    (hnd : us.flatten.Nodup) (hnd' : us'.flatten.Nodup)
    (hc : ∀ u ∈ us, F.ParentClosed u) (hc' : ∀ u ∈ us', F'.ParentClosed u)
    (h : List.Forall₂ (fun u u' => F.labelled u = F'.labelled u') us us') :
    F.labelled us.flatten = F'.labelled us'.flatten := by
  induction h with
  | nil => rfl
  | @cons u u' us us' hu _ ih =>
    rw [List.flatten_cons] at hnd hnd' ⊢
    rw [List.flatten_cons, labelled_append hnd (hc u (by simp))
      (parentClosed_flatten fun w hw => hc w (by simp [hw])),
      labelled_append hnd' (hc' u' (by simp))
      (parentClosed_flatten fun w hw => hc' w (by simp [hw])), hu,
      ih hnd.of_append_right hnd'.of_append_right (fun w hw => hc w (by simp [hw]))
        (fun w hw => hc' w (by simp [hw]))]
    have := congrArg List.length hu
    rw [length_labelled, length_labelled] at this
    rw [this]

/-- Two complete enumerations without repetition with equal labelled forests: the permutation
aligning them carries the first forest to the second. -/
theorem smul_eq_of_labelled_eq_of_map {F F' : RForest N} {τ τ' : List (Fin N)} (hnd : τ.Nodup)
    (hall : ∀ v, v ∈ τ) (hnd' : τ'.Nodup) (hall' : ∀ v, v ∈ τ')
    (hl : F.labelled τ = F'.labelled τ') {σ : Equiv.Perm (Fin N)} (hσ : τ.map σ = τ') :
    σ • F = F' := by
  have hlen : τ.length = τ'.length := by rw [← hσ, List.length_map]
  have hget : ∀ i (h : i < τ.length) (h' : i < τ'.length), (τ'[i]) = σ (τ[i]) := by
    intro i h h'
    simp only [← hσ, List.getElem_map]
  have hlab : ∀ i (h : i < τ.length) (h' : i < τ'.length),
      F.mark (τ[i]) = F'.mark (τ'[i]) ∧
        (F.parent (τ[i])).bind (fun p => τ.idxOf? p) =
          (F'.parent (τ'[i])).bind (fun p => τ'.idxOf? p) := by
    intro i h h'
    have := List.getElem_of_eq hl (i := i) (by rw [length_labelled]; exact h)
    simp only [labelled, List.getElem_map, Prod.mk.injEq] at this
    exact this
  have key : ∀ x, ∃ i, ∃ h : i < τ.length, τ[i] = x := fun x => List.mem_iff_getElem.1 (hall x)
  refine RForest.ext (funext fun v => ?_) (funext fun v => ?_)
  · obtain ⟨i, hi, hx⟩ := key (σ⁻¹ v)
    have hi' : i < τ'.length := by omega
    have hv : v = τ'[i] := by rw [hget i hi hi', hx]; simp
    rw [smul_parent, hv, show σ⁻¹ (τ'[i]) = τ[i] by
      rw [hget i hi hi']; exact σ.symm_apply_apply _]
    have h2 := (hlab i hi hi').2
    cases hp : F.parent (τ[i]) with
    | none =>
      rw [hp, Option.bind_none] at h2
      cases hq : F'.parent (τ'[i]) with
      | none => rfl
      | some q =>
        rw [hq, Option.bind_some] at h2
        exact absurd h2.symm (by simpa using hall' q)
    | some p =>
      rw [hp, Option.bind_some] at h2
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 (hall p))
      obtain ⟨hjl, hjp⟩ := (idxOf?_eq_some_iff_getElem_of_nodup hnd).1 hj
      rw [hj] at h2
      cases hq : F'.parent (τ'[i]) with
      | none => rw [hq, Option.bind_none] at h2; cases h2
      | some q =>
        rw [hq, Option.bind_some] at h2
        obtain ⟨hjl', hjq⟩ := (idxOf?_eq_some_iff_getElem_of_nodup hnd').1 h2.symm
        rw [Option.map_some, ← hjq, ← hjp, hget j hjl hjl']
  · obtain ⟨i, hi, hx⟩ := key (σ⁻¹ v)
    have hi' : i < τ'.length := by omega
    have hv : v = τ'[i] := by rw [hget i hi hi', hx]; simp
    rw [smul_mark, hv, show σ⁻¹ (τ'[i]) = τ[i] by
      rw [hget i hi hi']; exact σ.symm_apply_apply _]
    exact (hlab i hi hi').1

/-- An enumeration of the subtree of a root is closed under parents. -/
theorem parentClosed_of_mem_iff {F : RForest N} {r : Fin N} (hr : F.parent r = none)
    {u : List (Fin N)} (hu : ∀ w, w ∈ u ↔ w ∈ F.desc r) : F.ParentClosed u := by
  intro x hx p hp
  obtain ⟨k, hk, hxk⟩ := mem_desc.1 ((hu x).1 hx)
  rw [hu, mem_desc]
  cases k with
  | zero =>
    rw [anc_zero] at hxk
    cases hxk
    rw [hr] at hp
    cases hp
  | succ k =>
    refine ⟨k, mem_range.2 (by rw [mem_range] at hk; omega), ?_⟩
    rw [add_comm, anc_add_bind, anc_one, hp, Option.bind_some] at hxk
    exact hxk

/-- Enumerations without repetition of the subtrees of distinct roots enumerate their union
without repetition. -/
theorem nodup_flatten_of_forall₂ {F : RForest N} (hF : F.Acyclic) {rs : List (Fin N)}
    {us : List (List (Fin N))} (hrs : rs.Nodup) (hroots : ∀ r ∈ rs, r ∈ F.roots)
    (h : List.Forall₂ (fun r u => u.Nodup ∧ ∀ w, w ∈ u ↔ w ∈ F.desc r) rs us) :
    us.flatten.Nodup ∧ ∀ w, w ∈ us.flatten ↔ ∃ r ∈ rs, w ∈ F.desc r := by
  induction h with
  | nil => simp
  | @cons r u rs us hru _ ih =>
    obtain ⟨hnd, hmem⟩ := ih (List.nodup_cons.1 hrs).2 fun r' hr' => hroots r' (by simp [hr'])
    refine ⟨?_, fun w => ?_⟩
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hru.1, hnd, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨r', hr', har'⟩ := (hmem a).1 hb
      have hne : r ≠ r' := fun e => (List.nodup_cons.1 hrs).1 (e ▸ hr')
      exact disjoint_left.1 (disjoint_desc_roots hF (hroots r (by simp))
        (hroots r' (by simp [hr'])) hne) ((hru.2 a).1 ha) har'
    · rw [List.flatten_cons, List.mem_append, hmem, hru.2]
      simp

end RForest

/-- The labellings read off two complete enumerations are aligned by `π'⁻¹ * π`. -/
theorem TravLabels.map_eq {τ τ' : List (Fin N)} {π π' : Equiv.Perm (Fin N)}
    (h : TravLabels τ π) (h' : TravLabels τ' π') (hl : τ.length = N) (hl' : τ'.length = N) :
    τ.map (π'⁻¹ * π) = τ' := by
  refine List.ext_getElem (by rw [List.length_map, hl, hl']) fun i h1 h2 => ?_
  rw [List.length_map, hl] at h1
  have e1 := h.getElem?_eq ⟨i, h1⟩
  have e2 := h'.getElem?_eq ⟨i, h1⟩
  rw [List.getElem?_eq_getElem (by omega)] at e1 e2
  rw [List.getElem_map, Option.some_injective _ e1, Option.some_injective _ e2]
  simp

end GraphLinear.Forest
