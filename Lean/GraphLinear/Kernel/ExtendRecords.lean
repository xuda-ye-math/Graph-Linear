import GraphLinear.Kernel.Small

/-!
# The records read off the small relation

Two enumerations of `Q` of a graph that read the same data of the small relation (`qAlong`)
differ by a permutation `β` of the kernel vertices that fixes the named vertices and keeps the
depth-`0` ranks and the records of all ordered pairs `(x, y)` with `x ∈ Q` or `y ∉ Q`: the records
inside `Q` (diagonal included) are the pair colours; the records from `Q` to the named vertices
are read off the lists of the vertices of `Q`, since equal vertex colours mean equal lists and the
named vertices have pairwise distinct positions; the named vertices are fixed (`kernel
prop::completion`, the extension argument).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- Two duplicate-free lists with the same elements differ by a permutation that fixes every
element outside them. -/
theorem exists_perm_map_eq {α : Type*} [DecidableEq α] {L L' : List α} (hL : L.Nodup)
    (hL' : L'.Nodup) (h : ∀ x, x ∈ L ↔ x ∈ L') :
    ∃ β : Equiv.Perm α, L' = L.map β ∧ ∀ x, x ∉ L → β x = x := by
  have hlen : L.length = L'.length := ((List.perm_ext_iff_of_nodup hL hL').2 h).length_eq
  let σ : Equiv.Perm {x // x ∈ L} := (List.Nodup.getEquiv L hL).symm.trans
    ((finCongr hlen).trans ((List.Nodup.getEquiv L' hL').trans
      (Equiv.subtypeEquivRight fun x => (h x).symm)))
  refine ⟨Equiv.Perm.ofSubtype σ, List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_,
    fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem σ hx⟩
  have hi : i < L.length := by simpa using h2
  rw [List.getElem_map, Equiv.Perm.ofSubtype_apply_of_mem σ (List.getElem_mem hi)]
  simp [σ, List.Nodup.getEquiv, hL.idxOf_getElem]

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The positions of the named vertices are pairwise distinct. -/
theorem namedPos_injOn (ℓ : ℕ) : Set.InjOn (namedPos G ℓ) (named G ℓ) := by
  intro x hx y hy hxy
  have hk := (Rank.rankIn_inj (mem_image_of_mem (fun y => colourKey (chi G ℓ y)) (mem_coe.1 hx))
    (mem_image_of_mem (fun y => colourKey (chi G ℓ y)) (mem_coe.1 hy))).1 hxy
  exact chi_injOn_named G ℓ hx hy (colourKey_injective hk)

/-- On `Q` equal vertex colours mean equal lists. -/
theorem qList_eq_of_qRank_eq {ℓ : ℕ} {x y : KVert G} (hx : x ∈ ambiguousSet G ℓ)
    (hy : y ∈ ambiguousSet G ℓ) (h : qRank G ℓ x = qRank G ℓ y) : qList G ℓ x = qList G ℓ y :=
  Lists.shortlexKey_injective ((Rank.rankIn_inj (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy)).1 h)

/-- Flattening a list of pairs is injective. -/
theorem flatMap_pair_injective :
    Function.Injective fun l : List (ℕ ×ₗ ℕ) => l.flatMap fun p => [(ofLex p).1, (ofLex p).2] := by
  intro l m h
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons q m => simp at h
  | cons p l ih =>
    cases m with
    | nil => simp at h
    | cons q m =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [ih h3]
      congr 1
      exact ofLex.injective (Prod.ext h1 h2)

open scoped Classical in
/-- The records to the named vertices with a nonempty record, as a multiset of pairs (position,
rank of the record). -/
noncomputable def namedRecordSet (ℓ : ℕ) (x : KVert G) : Multiset (ℕ ×ₗ ℕ) :=
  ((named G ℓ).filter fun y => recordList G x y ≠ []).val.map
    fun y => toLex (namedPos G ℓ y, recordRank G x y)

open scoped Classical in
/-- The list of the records to the named vertices is the flattened sorted multiset of pairs. -/
theorem namedRecords_eq (ℓ : ℕ) (x : KVert G) :
    namedRecords G ℓ x = ((namedRecordSet G ℓ x).sort (· ≤ ·)).flatMap
      fun p => [(ofLex p).1, (ofLex p).2] := rfl

/-- Equal lists of records to the named vertices give equal records to every named vertex. -/
theorem recordList_eq_of_namedRecords_eq {ℓ : ℕ} {x x' : KVert G}
    (h : namedRecords G ℓ x = namedRecords G ℓ x') {y : KVert G} (hy : y ∈ named G ℓ) :
    recordList G x' y = recordList G x y := by
  classical
  rw [namedRecords_eq, namedRecords_eq] at h
  have hM : namedRecordSet G ℓ x = namedRecordSet G ℓ x' := by
    have h' := congrArg (fun l : List (ℕ ×ₗ ℕ) => (l : Multiset (ℕ ×ₗ ℕ)))
      (flatMap_pair_injective h)
    simpa only [Multiset.sort_eq] using h'
  have one : ∀ a b : KVert G, namedRecordSet G ℓ a = namedRecordSet G ℓ b →
      recordList G a y ≠ [] → recordList G b y = recordList G a y := by
    intro a b hab hne
    have hmem : toLex (namedPos G ℓ y, recordRank G a y) ∈ namedRecordSet G ℓ b := by
      rw [← hab, namedRecordSet]
      exact Multiset.mem_map.2 ⟨y, (mem_filter.2 ⟨hy, hne⟩), rfl⟩
    rw [namedRecordSet] at hmem
    obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.1 hmem
    have hz' := mem_filter.1 (mem_def.2 hz)
    have hp := Prod.mk.inj (toLex.injective hzy)
    obtain rfl := namedPos_injOn G ℓ hz'.1 hy hp.1
    exact (recordRank_eq_iff G _ _ _ _).1 hp.2
  by_cases hx : recordList G x y = []
  · by_cases hx' : recordList G x' y = []
    · rw [hx, hx']
    · exact absurd ((one x' x hM.symm hx').symm.trans hx) hx'
  · exact one x x' hM hx

/-- Two enumerations of `Q` with the same data of the small relation differ by a permutation of
the kernel vertices that fixes the named vertices and keeps the depth-`0` ranks and the records
of the ordered pairs `(x, y)` with `x ∈ Q` or `y ∉ Q`. -/
theorem exists_recordPerm {ℓ : ℕ} {LQ LQ' : List (KVert G)}
    (hQ : LQ.Nodup ∧ ∀ x, x ∈ LQ ↔ x ∈ ambiguousSet G ℓ)
    (hQ' : LQ'.Nodup ∧ ∀ x, x ∈ LQ' ↔ x ∈ ambiguousSet G ℓ)
    (hq : qAlong G ℓ LQ = qAlong G ℓ LQ') :
    ∃ β : Equiv.Perm (KVert G), LQ' = LQ.map β ∧ (∀ x ∈ named G ℓ, β x = x) ∧
      (∀ x, coreRank G (β x).1 = coreRank G x.1) ∧
      ∀ x y, x ∈ ambiguousSet G ℓ ∨ y ∉ ambiguousSet G ℓ →
        recordList G (β x) (β y) = recordList G x y := by
  obtain ⟨β, hβL, hβfix⟩ := exists_perm_map_eq hQ.1 hQ'.1 fun x => by rw [hQ.2, hQ'.2]
  have hnamed : ∀ x ∈ named G ℓ, β x = x := fun x hx =>
    hβfix x fun h => (mem_named G).1 hx ((hQ.2 x).1 h)
  have hβQ : ∀ x ∈ ambiguousSet G ℓ, β x ∈ ambiguousSet G ℓ := fun x hx => by
    rw [← hQ'.2, hβL]
    exact List.mem_map_of_mem ((hQ.2 x).2 hx)
  rw [hβL] at hq
  simp only [qAlong, List.map_map, Prod.mk.injEq] at hq
  obtain ⟨h1, h2⟩ := hq
  have hqr : ∀ x ∈ ambiguousSet G ℓ, qRank G ℓ (β x) = qRank G ℓ x := fun x hx =>
    ((List.map_inj_left.1 h1) x ((hQ.2 x).2 hx)).symm
  have hrr : ∀ x ∈ ambiguousSet G ℓ, ∀ y ∈ ambiguousSet G ℓ,
      recordRank G (β x) (β y) = recordRank G x y := fun x hx y hy => by
    have h3 := (List.map_inj_left.1 h2) x ((hQ.2 x).2 hx)
    simp only [Function.comp_apply] at h3
    exact ((List.map_inj_left.1 h3) y ((hQ.2 y).2 hy)).symm
  have hql : ∀ x ∈ ambiguousSet G ℓ, qList G ℓ (β x) = qList G ℓ x := fun x hx =>
    qList_eq_of_qRank_eq G (hβQ x hx) hx (hqr x hx)
  refine ⟨β, hβL, hnamed, fun x => ?_, fun x y hxy => ?_⟩
  · by_cases hx : x ∈ ambiguousSet G ℓ
    · have h3 := hql x hx
      simp only [qList, List.cons.injEq] at h3
      exact h3.2.1
    · rw [hnamed x ((mem_named G).2 hx)]
  · by_cases hx : x ∈ ambiguousSet G ℓ
    · by_cases hy : y ∈ ambiguousSet G ℓ
      · exact (recordRank_eq_iff G _ _ _ _).1 (hrr x hx y hy)
      · have hyn : y ∈ named G ℓ := (mem_named G).2 hy
        rw [hnamed y hyn]
        have h3 := hql x hx
        simp only [qList, List.cons.injEq] at h3
        exact recordList_eq_of_namedRecords_eq G h3.2.2.symm hyn
    · have hy : y ∉ ambiguousSet G ℓ := hxy.resolve_left hx
      rw [hnamed x ((mem_named G).2 hx), hnamed y ((mem_named G).2 hy)]

end GraphLinear.Kernel
