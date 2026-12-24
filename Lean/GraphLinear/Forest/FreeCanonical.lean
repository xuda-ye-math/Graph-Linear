import GraphLinear.Forest.Canonical
import GraphLinear.Forest.Desc
import GraphLinear.Forest.Rooting

/-!
# Free codes and canonical labellings of free trees

The free-tree part of records lem::forest. A marked tree is determined by its rooting at the
centre (`eq_of_rootAt_centre_eq`): every edge is a parent edge or joins the two centres. The free
code is invariant (`freeCode_smul`), has length `2 N + 2` (`freeCode_length`), and is the free
code of the tree of every vertex (`treeCode_eq_freeCode`). Free codes characterize marked free
trees up to isomorphism (`freeCode_eq_iff`), and the labellings read off canonical traversals of
a tree rooted at its centre are canonical (`freeCanonRel_isCanonicalRel`): both follow from the
corresponding statements for rooted forests (`iso_iff_rootCodes_eq`, `isCode_code`,
`forestCanonRel_isCanonicalRel`, `exists_forestCanonRel`), which the `_of` forms take as
hypotheses.
-/

namespace GraphLinear.Forest

open Finset

variable {N : ℕ}

/-- A marked tree is determined by its rooting at the centre. -/
theorem eq_of_rootAt_centre_eq {X Y : MGraph N} (hX : X.graph.IsTree) (hY : Y.graph.IsTree)
    (h : rootAt X.graph X.mark (centre X.graph) = rootAt Y.graph Y.mark (centre Y.graph)) :
    X = Y := by
  have hc : centre X.graph = centre Y.graph := by
    rw [← (rootAt_centre hX X.mark).2, ← (rootAt_centre hY Y.mark).2, h]
  refine MGraph.ext ?_ ?_
  · ext a b
    rw [adj_iff_rootAt_centre hX X.mark, adj_iff_rootAt_centre hY Y.mark, h, hc]
  · funext v
    have := congrArg (fun F : RForest N => F.mark v) h
    simp only [rootAt] at this
    omega

/-- The rooting of a marked tree at its centre is carried along by relabelling. -/
theorem rootAt_centre_smul_mgraph {X : MGraph N} (hX : X.graph.IsTree) (σ : Equiv.Perm (Fin N)) :
    rootAt (σ • X).graph (σ • X).mark (centre (σ • X).graph) =
      σ • rootAt X.graph X.mark (centre X.graph) :=
  rootAt_centre_smul hX X.mark σ

/-- Two marked trees whose rootings at the centre correspond under `σ` correspond under `σ`. -/
theorem smul_eq_of_rootAt_centre {X Y : MGraph N} (hX : X.graph.IsTree) (hY : Y.graph.IsTree)
    {σ : Equiv.Perm (Fin N)}
    (h : σ • rootAt X.graph X.mark (centre X.graph) = rootAt Y.graph Y.mark (centre Y.graph)) :
    σ • X = Y := by
  refine eq_of_rootAt_centre_eq ((isTree_smul_iff σ X.graph).2 hX) hY ?_
  rw [← h]
  exact rootAt_centre_smul hX X.mark σ

theorem freeCode_smul {X : MGraph N} (hX : X.graph.IsTree) (σ : Equiv.Perm (Fin N)) :
    freeCode (σ • X) = freeCode X := by
  unfold freeCode
  have e : rootAt (σ • X).graph (σ • X).mark (centre (σ • X).graph) =
      σ • rootAt X.graph X.mark (centre X.graph) := rootAt_centre_smul hX X.mark σ
  rw [e, MGraph.smul_graph, centre_smul, Finset.map_val, Multiset.map_map]
  congr 2
  funext v
  exact RForest.code_smul σ _ v

/-- Trees of different orders have codes of different lengths. -/
theorem freeCode_length {X : MGraph N} (hX : X.graph.IsTree) :
    (freeCode X).length = 2 * N + 2 := by
  obtain ⟨hF, hroots⟩ := rootAt_centre hX X.mark
  rw [freeCode, RForest.length_node, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  generalize rootAt X.graph X.mark (centre X.graph) = F at hF hroots ⊢
  rw [← hroots]
  have : ∑ c ∈ F.roots, (List.length ∘ F.code) c = ∑ c ∈ F.roots, 2 * #(F.desc c) :=
    sum_congr rfl fun c _ => RForest.length_code hF c
  rw [this, ← mul_sum, RForest.sum_card_desc_roots hF]
  omega

/-- For a tree the free code of the tree of any vertex is the free code. -/
theorem treeCode_eq_freeCode {X : MGraph N} (hX : X.graph.IsTree) (v : Fin N) :
    treeCode X v = freeCode X := by
  rw [treeCode, freeCode, centresOf_eq_centre hX v, rootedForest, forestCentre_eq_centre hX]

/-- Free codes characterize marked free trees up to isomorphism, given that the codes of an
acyclic rooted forest parse (`isCode_code`) and that rooted forests are isomorphic exactly when
their multisets of root codes agree (`iso_iff_rootCodes_eq`). -/
theorem freeCode_eq_iff_of
    (hcode : ∀ F : RForest N, F.Acyclic → ∀ v, IsCode (F.code v))
    (hiso : ∀ F F' : RForest N, F.Acyclic → F'.Acyclic →
      ((∃ σ : Equiv.Perm (Fin N), σ • F = F') ↔
        F.roots.val.map F.code = F'.roots.val.map F'.code))
    {X Y : MGraph N} (hX : X.graph.IsTree) (hY : Y.graph.IsTree) :
    freeCode X = freeCode Y ↔ ∃ σ : Equiv.Perm (Fin N), σ • X = Y := by
  constructor
  · intro h
    obtain ⟨hF, hrF⟩ := rootAt_centre hX X.mark
    obtain ⟨hF', hrF'⟩ := rootAt_centre hY Y.mark
    rw [freeCode, freeCode, node_inj (by simpa using fun c _ => hcode _ hF c)
      (by simpa using fun c _ => hcode _ hF' c)] at h
    obtain ⟨σ, hσ⟩ := (hiso _ _ hF hF').2 (by rw [hrF, hrF']; exact h.2)
    exact ⟨σ, smul_eq_of_rootAt_centre hX hY hσ⟩
  · rintro ⟨σ, rfl⟩
    exact (freeCode_smul hX σ).symm

/-- The labellings read off canonical traversals of free trees are canonical, given that those
of rooted forests are (`forestCanonRel_isCanonicalRel`). -/
theorem freeCanonRel_isCanonicalRel_of (hrel : IsCanonicalRel (forestCanonRel (N := N))) :
    IsCanonicalRel (freeCanonRel (N := N)) := by
  rintro σ π π' X ⟨hX, τ, hτ, hπ⟩ ⟨hσX, τ', hτ', hπ'⟩
  have hF := (rootAt_centre hX X.mark).1
  have e : rootAt (σ • X).graph (σ • X).mark (centre (σ • X).graph) =
      σ • rootAt X.graph X.mark (centre X.graph) := rootAt_centre_smul hX X.mark σ
  have h1 : forestCanonRel (rootAt X.graph X.mark (centre X.graph)) π := ⟨hF, τ, hτ, hπ⟩
  have h2 : forestCanonRel (σ • rootAt X.graph X.mark (centre X.graph)) π' := by
    refine ⟨(RForest.acyclic_smul_iff σ _).2 hF, τ', ?_, hπ'⟩
    rw [← e]
    exact hτ'
  have h3 := hrel σ π π' _ h1 h2
  have hπX : (π • X).graph.IsTree := (isTree_smul_iff π X.graph).2 hX
  have hY : (π' • σ • X).graph.IsTree := (isTree_smul_iff π' _).2 hσX
  refine (smul_eq_of_rootAt_centre hπX hY (σ := 1) ?_).symm
  rw [one_smul, rootAt_centre_smul_mgraph hX π, rootAt_centre_smul_mgraph hσX, e, h3]

/-- Every marked free tree has an admissible canonical labelling, given that every acyclic rooted
forest has one (`exists_forestCanonRel`). -/
theorem exists_freeCanonRel_of (hex : ∀ F : RForest N, F.Acyclic → ∃ π, forestCanonRel F π)
    {X : MGraph N} (hX : X.graph.IsTree) : ∃ π, freeCanonRel X π := by
  obtain ⟨π, -, τ, hτ, hπ⟩ := hex _ (rootAt_centre hX X.mark).1
  exact ⟨π, hX, τ, hτ, hπ⟩

/-! ### Free trees -/

/-- Free codes characterize marked free trees up to isomorphism. -/
theorem freeCode_eq_iff {X Y : MGraph N} (hX : X.graph.IsTree) (hY : Y.graph.IsTree) :
    freeCode X = freeCode Y ↔ ∃ σ : Equiv.Perm (Fin N), σ • X = Y :=
  freeCode_eq_iff_of (fun _ hF v => RForest.isCode_code hF v)
    (fun _ _ hF hF' => RForest.iso_iff_rootCodes_eq hF hF') hX hY

/-- The labellings read off canonical traversals of marked free trees are canonical. -/
theorem freeCanonRel_isCanonicalRel : IsCanonicalRel (freeCanonRel (N := N)) :=
  freeCanonRel_isCanonicalRel_of forestCanonRel_isCanonicalRel

/-- Every marked free tree has an admissible canonical labelling. -/
theorem exists_freeCanonRel {X : MGraph N} (hX : X.graph.IsTree) : ∃ π, freeCanonRel X π :=
  exists_freeCanonRel_of (fun _ hF => exists_forestCanonRel hF) hX

end GraphLinear.Forest
