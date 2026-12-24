import GraphLinear.Kernel.Restore
import GraphLinear.Kernel.Small

/-!
# The output of the kernel procedure and its canonicity

`kernel prop::completion`: on acceptance the procedure lists the named vertices in colour order,
then `Q` in an admissible order for the local canonization, then the restoration from this branch
list, and labels the vertex at position `i` with `i` (`kernelRel`). Canonicity is proved through
matchings: on isomorphic graphs the branch lists are matched by an isomorphism (the extension
argument, `ExtendSteps`), the restorations then too (`RestoreSteps.restore_match`), and matched
traversals give the same labelled graph. With the steps of `RestoreSteps` and `ExtendSteps`, the
output relation is canonical (`isCanonicalRel_kernelRel`) and nonempty on acceptance
(`exists_kernelRel`); for the local canonization `Relations.localCanon C` both hold
(`kernelRel_localCanon`).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The traversals of the kernel procedure (`kernel prop::completion`): the named vertices in
colour order, then `Q` in an admissible order for `lc`, then the restoration. -/
def IsKernelTrav (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ)
    (τ : List (Fin n)) : Prop :=
  ∃ LN LQ, IsNamedList G ℓ LN ∧ IsQList G lc ℓ LQ ∧ IsRestoration G (LN ++ LQ) τ

/-- The valid outputs of the kernel procedure (`kernel def::trial`, `prop::completion`): on
acceptance, the labellings read off its traversals (the vertex at position `i` gets label
`i`). -/
def IsKernelOutput (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  KernelAccepts G ℓ ∧ ∃ τ, IsKernelTrav G lc ℓ τ ∧ Forest.TravLabels τ π

omit [DecidableRel G.Adj] in
/-- The valid outputs do not depend on the decidability instance of the adjacency relation. -/
theorem isKernelOutput_inst (i₁ i₂ : DecidableRel G.Adj)
    (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ) (π : Equiv.Perm (Fin n)) :
    @IsKernelOutput n G i₁ lc ℓ π ↔ @IsKernelOutput n G i₂ lc ℓ π := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

variable {G} in
/-- A traversal lists every vertex once. -/
theorem IsKernelTrav.nodup_mem (hR : RestoreSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop} {ℓ : ℕ}
    {τ : List (Fin n)} (h : IsKernelTrav G lc ℓ τ) : τ.Nodup ∧ ∀ v, v ∈ τ := by
  obtain ⟨LN, LQ, hN, hQ, hτ⟩ := h
  exact hR.nodup_mem (branchList_spec hN hQ) hτ

/-- Traversals exist. -/
theorem exists_isKernelTrav (hR : RestoreSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (ℓ : ℕ) : ∃ τ, IsKernelTrav G lc ℓ τ := by
  obtain ⟨LN, hN⟩ := exists_isNamedList G ℓ
  obtain ⟨LQ, hQ⟩ := exists_isQList G hlc ℓ
  obtain ⟨τ, hτ⟩ := exists_isRestoration G hR (branchList_spec hN hQ)
  exact ⟨τ, LN, LQ, hN, hQ, hτ⟩

/-- On acceptance a valid output exists. -/
theorem exists_isKernelOutput (hR : RestoreSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) {ℓ : ℕ} (h : KernelAccepts G ℓ) :
    ∃ π, IsKernelOutput G lc ℓ π := by
  obtain ⟨τ, hτ⟩ := exists_isKernelTrav G hR hlc ℓ
  obtain ⟨π, hπ⟩ := Forest.exists_travLabels (hτ.nodup_mem hR).1 (hτ.nodup_mem hR).2
  exact ⟨π, h, τ, hτ, hπ⟩

/-- The extension argument of `kernel prop::completion` (in two-graph form; the case `e = id` is
the automorphism form of the paper). -/
structure ExtendSteps : Prop where
  /-- A matching of the vertices of `Q` that preserves the vertex colours and the pair colours of
  the small relations of two isomorphic graphs extends to an isomorphism that agrees with the
  given one on the named vertices. (The branch vertices are matched with equal depth-`0` ranks and
  equal records for all ordered pairs, the records from named vertices being the reversed ones;
  matching arcs with equal words, internal vertices position by position, attached trees by equal
  codes, and the pure cycles and free trees by `e` gives the isomorphism, `PieceSteps`.) -/
  extend_match : ∀ {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') {ℓ : ℕ} {LQ : List (KVert G)} {LQ' : List (KVert G')},
    (LQ.Nodup ∧ ∀ x, x ∈ LQ ↔ x ∈ ambiguousSet G ℓ) →
    (LQ'.Nodup ∧ ∀ x, x ∈ LQ' ↔ x ∈ ambiguousSet G' ℓ) →
    qAlong G ℓ LQ = qAlong G' ℓ LQ' →
    ∃ φ : G ≃g G', (∀ x ∈ named G ℓ, φ x.1 = e x.1) ∧
      LQ'.map Subtype.val = LQ.map fun x => φ x.1

section Match

variable {G} {G' : Graph n} [DecidableRel G'.Adj]

/-- The branch lists of isomorphic graphs are matched by an isomorphism. -/
theorem branch_match (hE : ExtendSteps) {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k, IsCanonicalRel (lc k)) (e : G ≃g G') {ℓ : ℕ} {LN LQ : List (KVert G)}
    {LN' LQ' : List (KVert G')} (hN : IsNamedList G ℓ LN) (hN' : IsNamedList G' ℓ LN')
    (hQ : IsQList G lc ℓ LQ) (hQ' : IsQList G' lc ℓ LQ') :
    ∃ φ : G ≃g G', (LN' ++ LQ').map Subtype.val = (LN ++ LQ).map fun x => φ x.1 := by
  obtain ⟨φ, h1, h2⟩ := hE.extend_match e hQ.spec hQ'.spec (q_match hlc e hQ hQ')
  refine ⟨φ, ?_⟩
  rw [List.map_append, List.map_append, h2, named_order_iso e hN hN', List.map_map]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, kernelIso_vmap]
  exact (h1 x ((hN.2.1 x).1 hx)).symm

/-- Traversals of isomorphic graphs are matched by an isomorphism. -/
theorem exists_matching (hR : RestoreSteps) (hE : ExtendSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k, IsCanonicalRel (lc k)) (e : G ≃g G') {ℓ : ℕ} {τ τ' : List (Fin n)}
    (h : IsKernelTrav G lc ℓ τ) (h' : IsKernelTrav G' lc ℓ τ') :
    ∃ ψ : G ≃g G', τ' = τ.map ψ := by
  obtain ⟨LN, LQ, hN, hQ, hτ⟩ := h
  obtain ⟨LN', LQ', hN', hQ', hτ'⟩ := h'
  obtain ⟨φ, hφ⟩ := branch_match hE hlc e hN hN' hQ hQ'
  exact hR.restore_match φ (branchList_spec hN hQ) hφ hτ hτ'

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- Matched traversals give the same labelled graph. -/
theorem canonical_of_matching {τ τ' : List (Fin n)} {π π' : Equiv.Perm (Fin n)}
    (hnd : τ.Nodup) (hπ : Forest.TravLabels τ π) (hπ' : Forest.TravLabels τ' π') (ψ : G ≃g G')
    (hψ : τ' = τ.map ψ) : π' • G' = π • G := by
  have hnd' : τ'.Nodup := hψ ▸ hnd.map ψ.injective
  have key : ∀ v, π' (ψ v) = π v := fun v => by
    have h1 := hπ' (ψ v)
    have h2 : τ'[(π v : ℕ)]? = some (ψ v) := by
      rw [hψ, List.getElem?_map, hπ v]
      rfl
    have hlt : (π' (ψ v) : ℕ) < τ'.length := (List.getElem?_eq_some_iff.1 h1).1
    exact Fin.ext ((hnd'.getElem?_inj hlt).1 (h1.trans h2.symm))
  have key' : ∀ a, π'⁻¹ a = ψ (π⁻¹ a) := fun a => by
    rw [Equiv.Perm.inv_eq_iff_eq, key]
    simp
  ext a b
  rw [smul_adj, smul_adj, key', key', ψ.map_adj_iff]

end Match

open scoped Classical in
/-- The output relation of the kernel procedure on `Graph n`, for a local canonization `lc` and
the scale `ℓ` (`ℓ(n)` in the algorithm): `kernelRel lc ℓ G π` says that the procedure accepts `G`
and `π` is a valid output on `G`. -/
def kernelRel (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ) (G : Graph n)
    (π : Equiv.Perm (Fin n)) : Prop :=
  IsKernelOutput G lc ℓ π

omit [DecidableRel G.Adj] in
/-- `kernelRel` for any decidability instance. -/
theorem kernelRel_iff (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (ℓ : ℕ)
    (G : Graph n) [DecidableRel G.Adj] (π : Equiv.Perm (Fin n)) :
    kernelRel lc ℓ G π ↔ IsKernelOutput G lc ℓ π :=
  isKernelOutput_inst G _ _ lc ℓ π

/-- Canonicity (`kernel prop::completion`): all valid outputs on isomorphic graphs give the same
labelled graph. -/
theorem isCanonicalRel_kernelRel (hR : RestoreSteps) (hE : ExtendSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k, IsCanonicalRel (lc k)) (ℓ : ℕ) : IsCanonicalRel (kernelRel (n := n) lc ℓ) := by
  classical
  intro σ π π' G h h'
  obtain ⟨-, τ, hτ, hπ⟩ := h
  obtain ⟨-, τ', hτ', hπ'⟩ := h'
  obtain ⟨ψ, hψ⟩ := exists_matching hR hE hlc (smulIso σ G) hτ hτ'
  exact canonical_of_matching (hτ.nodup_mem hR).1 hπ hπ' ψ hψ

/-- On acceptance the relation is nonempty. -/
theorem exists_kernelRel (hR : RestoreSteps)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) {ℓ : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (h : KernelAccepts G ℓ) : ∃ π, kernelRel lc ℓ G π := by
  obtain ⟨π, hπ⟩ := exists_isKernelOutput G hR hlc h
  exact ⟨π, (kernelRel_iff lc ℓ G π).2 hπ⟩

/-- The kernel procedure with the local canonization `Relations.localCanon C`: a canonical
labelling relation, nonempty on acceptance. -/
theorem kernelRel_localCanon (hR : RestoreSteps) (hE : ExtendSteps)
    (C : Relations.GraphCanonizer) (ℓ : ℕ) :
    IsCanonicalRel (kernelRel (n := n) (localCanonRel C) ℓ) ∧
      ∀ (G : Graph n) [DecidableRel G.Adj], KernelAccepts G ℓ →
        ∃ π, kernelRel (localCanonRel C) ℓ G π :=
  ⟨isCanonicalRel_kernelRel hR hE (localCanonRel_isCanonicalRel C) ℓ,
    fun G _ h => exists_kernelRel hR (localCanonRel_exists C) G h⟩

end GraphLinear.Kernel
