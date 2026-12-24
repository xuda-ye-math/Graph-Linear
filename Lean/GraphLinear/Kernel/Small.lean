import GraphLinear.Kernel.Colours
import GraphLinear.Kernel.Records
import GraphLinear.Residual.LocalCanon

/-!
# The small relation on `Q`

`kernel prop::completion` step 3: every vertex of `Q` gets as vertex colour the rank of its list
(the rank of its colour `χ`, its depth-`0` rank, then its records to the named vertices with a
nonempty record, indexed by their positions), and every ordered pair of vertices of `Q`, diagonal
included, gets the rank of its record as pair colour. A local canonization `lc` (a labelling
relation, instance: `Relations.localCanon`) orders `Q` (`IsQList`). The structure is invariant;
on isomorphic graphs all admissible orders of `Q` read the same colours position by position
(`q_match`). Compression and the local canonization only see the orders of the colours, so the
machine may use any order-equivalent ranks.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

open scoped Classical in
/-- The records of a kernel vertex to the named vertices with a nonempty record, as the list of
the pairs (position of the named vertex, rank of the record) in increasing position, flattened
(`kernel prop::completion` step 3; the record from a named vertex back to `x` is the reversed
one). -/
noncomputable def namedRecords (ℓ : ℕ) (x : KVert G) : List ℕ :=
  ((((named G ℓ).filter fun y => recordList G x y ≠ []).val.map
      fun y => toLex (namedPos G ℓ y, recordRank G x y)).sort (· ≤ ·)).flatMap
    fun p => [(ofLex p).1, (ofLex p).2]

/-- The list of a vertex of `Q` in the small relation (`kernel prop::completion` step 3): the rank
of its colour `χ`, the depth-`0` rank of its rooted tree, then its records to the named
vertices. -/
noncomputable def qList (ℓ : ℕ) (x : KVert G) : List ℕ :=
  chiRank G ℓ x :: coreRank G x.1 :: namedRecords G ℓ x

/-- The key of a vertex of `Q` in the order of records lem::lists. -/
noncomputable def qKey (ℓ : ℕ) (x : KVert G) : ℕ ×ₗ List ℕ := Lists.shortlexKey (qList G ℓ x)

/-- The vertex colour of a vertex of `Q`: the rank of its key among the keys of `Q`. -/
noncomputable def qRank (ℓ : ℕ) (x : KVert G) : ℕ :=
  Rank.rankIn ((ambiguousSet G ℓ).image (qKey G ℓ)) (qKey G ℓ x)

/-- The coloured structure on `Q` read along an enumeration `ι` of `Q`: the vertex colours `qRank`
and, for every ordered pair (diagonal included), the rank of its record. -/
noncomputable def qStruct (ℓ : ℕ) {u : ℕ} (ι : Fin u → KVert G) : Coloured u :=
  ⟨fun a => qRank G ℓ (ι a), fun a b => recordRank G (ι a) (ι b)⟩

/-- The data of the small relation along a list of kernel vertices: the vertex colours and the
matrix of the pair colours, in list order. -/
noncomputable def qAlong (ℓ : ℕ) (L : List (KVert G)) : List ℕ × List (List ℕ) :=
  (L.map (qRank G ℓ), L.map fun x => L.map (recordRank G x))

section Iso

variable {G} {G' : Graph n} [DecidableRel G'.Adj] (e : G ≃g G')

/-- The lists of the vertices of `Q` are invariant. -/
theorem qList_iso (ℓ : ℕ) (x : KVert G) : qList G' ℓ ((kernelIso e).vmap x) = qList G ℓ x := by
  have hf : ((named G' ℓ).filter fun y => recordList G' ((kernelIso e).vmap x) y ≠ []) =
      ((named G ℓ).filter fun y => recordList G x y ≠ []).map (kernelIso e).vmap.toEmbedding := by
    ext y
    obtain ⟨z, rfl⟩ := (kernelIso e).vmap.surjective y
    rw [mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_filter, mem_named_iso,
      recordList_iso]
  simp only [qList, namedRecords, chiRank_iso, kernelIso_vmap, coreRank_iso, hf, map_val,
    Multiset.map_map, Function.comp_def, Equiv.coe_toEmbedding, namedPos_iso, recordRank_iso]

/-- The vertex colours of the small relation are invariant. -/
theorem qRank_iso (ℓ : ℕ) (x : KVert G) : qRank G' ℓ ((kernelIso e).vmap x) = qRank G ℓ x := by
  have hk : ∀ y, qKey G' ℓ ((kernelIso e).vmap y) = qKey G ℓ y := fun y => by
    rw [qKey, qKey, qList_iso]
  have himg : (ambiguousSet G' ℓ).image (qKey G' ℓ) = (ambiguousSet G ℓ).image (qKey G ℓ) := by
    ext c
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(kernelIso e).vmap.symm y, ?_, ?_⟩
      · rw [← mem_ambiguousSet_iso e ℓ, Equiv.apply_symm_apply]
        exact hy
      · rw [← hk, Equiv.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(kernelIso e).vmap y, (mem_ambiguousSet_iso e ℓ y).mpr hy, hk y⟩
  unfold qRank
  rw [himg, hk]

/-- The coloured structure on `Q` is invariant: read along corresponding enumerations, the
structures of isomorphic graphs are equal. -/
theorem qStruct_iso (ℓ : ℕ) {u : ℕ} (ι : Fin u → KVert G) :
    qStruct G' ℓ (fun a => (kernelIso e).vmap (ι a)) = qStruct G ℓ ι := by
  ext a
  · exact qRank_iso e ℓ (ι a)
  · rename_i b
    exact recordRank_iso e (ι a) (ι b)

end Iso

/-- Compression only sees the order of the colours: structures whose vertex colours are ordered
alike and whose pair colours are ordered alike have the same compression. -/
theorem compress_eq_of_lt_iff {u : ℕ} {X Y : Coloured u}
    (hv : ∀ a b, X.vc a < X.vc b ↔ Y.vc a < Y.vc b)
    (hp : ∀ a b c d, X.pc a b < X.pc c d ↔ Y.pc a b < Y.pc c d) :
    Relations.compress X = Relations.compress Y := by
  ext a
  · exact Rank.rankIn_image_eq_of_lt_iff (S := univ) (fun v _ w _ => hv v w) (mem_univ a)
  · rename_i b
    exact Rank.rankIn_image_eq_of_lt_iff (S := univ) (f := fun p : Fin u × Fin u => X.pc p.1 p.2)
      (g := fun p => Y.pc p.1 p.2) (fun p _ q _ => hp p.1 p.2 q.1 q.2) (mem_univ (a, b))

/-- The local canonization only sees the order of the colours (records lem::local_ranks: local
compression first). Colours computed by the machine with the same orders as `qStruct` (for
instance with other global dictionaries) give the same labelling. -/
theorem localCanon_eq_of_lt_iff (C : Relations.GraphCanonizer) {u : ℕ} {X Y : Coloured u}
    (hv : ∀ a b, X.vc a < X.vc b ↔ Y.vc a < Y.vc b)
    (hp : ∀ a b c d, X.pc a b < X.pc c d ↔ Y.pc a b < Y.pc c d) :
    Relations.localCanon C X = Relations.localCanon C Y := by
  unfold Relations.localCanon
  rw [compress_eq_of_lt_iff hv hp]

/-- An admissible order of `Q` for a local canonization `lc` (a relation: `lc k Y ρ` says that `ρ`
is an admissible labelling of the structure `Y` on `Fin k`): for an enumeration `ι` of `Q` and an
admissible labelling `lab` of the coloured structure on `Q` read along `ι`, the vertex of `Q` with
local label `i` comes `i`-th (`kernel prop::completion` step 3, records lem::local_ranks). -/
def IsQList (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ)
    (LQ : List (KVert G)) : Prop :=
  ∃ (u : ℕ) (ι : Fin u → KVert G) (lab : Equiv.Perm (Fin u)),
    Function.Injective ι ∧ (∀ x, x ∈ ambiguousSet G ℓ ↔ ∃ a, ι a = x) ∧
      lc u (qStruct G ℓ ι) lab ∧ LQ = List.ofFn fun i => ι (lab⁻¹ i)

/-- The local canonization of model lem::relations (`Relations.localCanon`: compression, then the
gadget and the canonizer) as a labelling relation. -/
def localCanonRel (C : Relations.GraphCanonizer) :
    ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop :=
  fun _ Y ρ => ρ = Relations.localCanon C Y

/-- Every structure has an admissible labelling for `localCanonRel`. -/
theorem localCanonRel_exists (C : Relations.GraphCanonizer) (k : ℕ) (Y : Coloured k) :
    ∃ ρ, localCanonRel C k Y ρ :=
  ⟨_, rfl⟩

/-- `localCanonRel` is canonical (`Relations.localCanon_isCanonical`). -/
theorem localCanonRel_isCanonicalRel (C : Relations.GraphCanonizer) (k : ℕ) :
    IsCanonicalRel (localCanonRel C k) :=
  Residual.localCanon_isCanonicalRel C k

/-- An admissible order of `Q` exists. -/
theorem exists_isQList {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (ℓ : ℕ) : ∃ LQ, IsQList G lc ℓ LQ := by
  let eQ := (ambiguousSet G ℓ).equivFin
  let ι : Fin #(ambiguousSet G ℓ) → KVert G := fun a => (eQ.symm a).1
  obtain ⟨lab, hlab⟩ := hlc _ (qStruct G ℓ ι)
  refine ⟨_, _, ι, lab, fun a b h => eQ.symm.injective (Subtype.ext h), fun x => ⟨fun hx => ?_,
    fun ⟨a, ha⟩ => ha ▸ (eQ.symm a).2⟩, hlab, rfl⟩
  exact ⟨eQ ⟨x, hx⟩, by simp [ι]⟩

variable {G} in
/-- An admissible order of `Q` lists `Q` once. -/
theorem IsQList.spec {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop} {ℓ : ℕ}
    {LQ : List (KVert G)} (h : IsQList G lc ℓ LQ) :
    LQ.Nodup ∧ ∀ x, x ∈ LQ ↔ x ∈ ambiguousSet G ℓ := by
  obtain ⟨u, ι, lab, hι, hQ, -, rfl⟩ := h
  refine ⟨List.nodup_ofFn.2 (hι.comp lab⁻¹.injective), fun x => ?_⟩
  rw [List.mem_ofFn, hQ]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨lab a, by simp⟩

variable {G} in
/-- The branch list (named vertices, then `Q`) lists every kernel vertex once. -/
theorem branchList_spec {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop} {ℓ : ℕ}
    {LN LQ : List (KVert G)} (hN : IsNamedList G ℓ LN) (hQ : IsQList G lc ℓ LQ) :
    (LN ++ LQ).Nodup ∧ ∀ x, x ∈ LN ++ LQ := by
  obtain ⟨hQn, hQm⟩ := hQ.spec
  refine ⟨List.nodup_append.2 ⟨hN.1, hQn, fun a ha b hb hab => ?_⟩, fun x => ?_⟩
  · subst hab
    exact (mem_sdiff.1 ((hN.2.1 a).1 ha)).2 ((hQm a).1 hb)
  · rw [List.mem_append, hN.2.1, hQm]
    by_cases hx : x ∈ ambiguousSet G ℓ
    · exact Or.inr hx
    · exact Or.inl (mem_sdiff.2 ⟨mem_univ x, hx⟩)

omit [DecidableRel G.Adj] in
/-- An injective enumeration of a finite set has the size of the set. -/
theorem card_eq_of_enum {α : Type*} [DecidableEq α] {S : Finset α} {u : ℕ} {ι : Fin u → α}
    (hι : Function.Injective ι) (hS : ∀ x, x ∈ S ↔ ∃ a, ι a = x) : u = #S := by
  have h : univ.image ι = S := by
    ext x
    simp [hS]
  rw [← h, card_image_of_injective _ hι, card_univ, Fintype.card_fin]

omit [DecidableRel G.Adj] in
/-- Two injective enumerations of the same set differ by a permutation. -/
theorem exists_perm_of_enum {α : Type*} {u : ℕ} {ι κ : Fin u → α} (hι : Function.Injective ι)
    (h : ∀ x, (∃ a, ι a = x) ↔ ∃ a, κ a = x) : ∃ ρ : Equiv.Perm (Fin u), ∀ a, κ (ρ a) = ι a := by
  have hex : ∀ a, ∃ b, κ b = ι a := fun a => (h (ι a)).1 ⟨a, rfl⟩
  choose f hf using hex
  have hfi : Function.Injective f := fun a b hab => hι (by rw [← hf a, ← hf b, hab])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), hf⟩

variable {G} in
/-- The data of the small relation along the order `ι ∘ lab⁻¹` is the labelled structure. -/
theorem qAlong_ofFn (ℓ : ℕ) {u : ℕ} (ι : Fin u → KVert G) (lab : Equiv.Perm (Fin u)) :
    qAlong G ℓ (List.ofFn fun i => ι (lab⁻¹ i)) =
      (List.ofFn (lab • qStruct G ℓ ι).vc,
        List.ofFn fun i => List.ofFn ((lab • qStruct G ℓ ι).pc i)) := by
  simp only [qAlong, List.map_ofFn]
  rfl

variable {G} {G' : Graph n} [DecidableRel G'.Adj] in
/-- The labelled small relations agree: admissible orders of `Q` on isomorphic graphs read the
same vertex colours and the same pair colours, position by position (canonicity of `lc` and
`qStruct_iso`, with the change of enumeration). -/
theorem q_match {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k, IsCanonicalRel (lc k)) (e : G ≃g G') {ℓ : ℕ} {LQ : List (KVert G)}
    {LQ' : List (KVert G')} (h : IsQList G lc ℓ LQ) (h' : IsQList G' lc ℓ LQ') :
    qAlong G ℓ LQ = qAlong G' ℓ LQ' := by
  obtain ⟨u, ι, lab, hι, hQ, hlab, rfl⟩ := h
  obtain ⟨u', ι', lab', hι', hQ', hlab', rfl⟩ := h'
  have hκ : Function.Injective fun a => (kernelIso e).vmap (ι a) :=
    (kernelIso e).vmap.injective.comp hι
  have hκQ : ∀ x, x ∈ ambiguousSet G' ℓ ↔ ∃ a, (kernelIso e).vmap (ι a) = x := fun x => by
    obtain ⟨y, rfl⟩ := (kernelIso e).vmap.surjective x
    rw [mem_ambiguousSet_iso, hQ]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [ha]⟩, fun ⟨a, ha⟩ => ⟨a, (kernelIso e).vmap.injective ha⟩⟩
  have hu : u' = u := by rw [card_eq_of_enum hι' hQ', card_eq_of_enum hκ hκQ]
  subst hu
  obtain ⟨ρ, hρ⟩ := exists_perm_of_enum (κ := fun a => (kernelIso e).vmap (ι a)) hι'
    fun x => by rw [← hQ', ← hκQ]
  have hX : qStruct G' ℓ ι' = ρ⁻¹ • qStruct G ℓ ι := by
    rw [← qStruct_iso e ℓ ι]
    ext a
    · simp only [qStruct, Coloured.smul_vc, inv_inv, hρ]
    · rename_i b
      simp only [qStruct, Coloured.smul_pc, inv_inv, hρ]
  have hcan := hlc _ ρ⁻¹ lab lab' (qStruct G ℓ ι) hlab (by rw [← hX]; exact hlab')
  rw [qAlong_ofFn, qAlong_ofFn, hX, hcan]

end GraphLinear.Kernel
