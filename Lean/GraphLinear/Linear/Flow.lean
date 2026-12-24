import GraphLinear.Canon.Compare
import GraphLinear.Input.Spec
import GraphLinear.Linear.Interface
import GraphLinear.Random.Complement
import GraphLinear.Refine.SelectIso

/-!
# The control flow of the combined algorithm

`linear def::algorithm` as pure functions of the graph. The algorithm works with the complement
when the graph has more edges than nonedges (`Flips`, `work`). On the working graph it runs the
kernel procedure and, if that declines, the second procedure, which canonizes the whole graph
when the selection fails (`Branch`, `branch`). The numberings that the algorithm may return form
the relation `algRel`: the admissible outputs of the procedure that labels the working graph
(`branchRel`), used as numberings of the graph itself.

The orientation, the branch and the relation are carried by relabelling, and the relation is a
canonical labelling relation (`algRel_canonical`, `linear lem::exact`): all admissible numberings
of isomorphic graphs give the same labelled graph. Hence the labelled graph `canonForm` is an
isomorphism invariant (`isCanonForm_canonForm`). The canonizer of the local instances may depend
on the order `n`; the canonical form is then invariant at each order. Two graphs are isomorphic
exactly when their admissible numberings give the same labelled graph (`algRel_smul_eq_iff`).
-/

namespace GraphLinear.Linear

open Scales GraphLinear.Random Input

variable {n : ℕ}

/-! ### The orientation -/

/-- The graph has more edges than nonedges, so the algorithm works with the complement
(`def::algorithm`, step 1). -/
def Flips (G : Graph n) : Prop := n.choose 2 < 2 * edgeCount G

open scoped Classical in
/-- The working graph: the complement if the graph has more edges than nonedges, the graph
itself otherwise. -/
noncomputable def work (G : Graph n) : Graph n := if Flips G then Gᶜ else G

/-- With more edges than nonedges the working graph is the complement. -/
theorem work_of_flips {G : Graph n} (h : Flips G) : work G = Gᶜ := by
  simp [work, h]

/-- Otherwise the working graph is the graph itself. -/
theorem work_of_not_flips {G : Graph n} (h : ¬ Flips G) : work G = G := by
  simp [work, h]

/-- The number of edges is invariant under relabelling. -/
theorem edgeCount_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    edgeCount (σ • G) = edgeCount G :=
  (edgeCount_iso (smulIso σ G)).symm

/-- The orientation depends only on `n` and `m`, hence is an isomorphism invariant. -/
theorem flips_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) : Flips (σ • G) ↔ Flips G := by
  rw [Flips, Flips, edgeCount_smul]

/-- The working graph is carried by relabelling. -/
theorem work_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) : work (σ • G) = σ • work G := by
  by_cases h : Flips G
  · rw [work_of_flips h, work_of_flips ((flips_smul σ G).2 h), smul_compl]
  · rw [work_of_not_flips h, work_of_not_flips fun h' => h ((flips_smul σ G).1 h')]

/-- The complement has `(n choose 2) - m` edges. -/
theorem edgeCount_compl (G : Graph n) : edgeCount Gᶜ = n.choose 2 - edgeCount G :=
  ncard_edgeSet_compl G

/-- The working graph has at most as many edges as the graph. -/
theorem edgeCount_work_le (G : Graph n) : edgeCount (work G) ≤ edgeCount G := by
  by_cases h : Flips G
  · rw [work_of_flips h, edgeCount_compl]
    unfold Flips at h
    omega
  · rw [work_of_not_flips h]

/-- When the complement is taken, `n² ≤ 4 m + n`: a scan of all pairs of vertices is linear in
`n + m` (`linear lem::exact`). -/
theorem sq_le_of_flips {G : Graph n} (h : Flips G) : n * n ≤ 4 * edgeCount G + n := by
  unfold Flips at h
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel] at h2
    nlinarith

/-- The working graph has at most as many edges as nonedges. -/
theorem two_mul_edgeCount_work_le (G : Graph n) : 2 * edgeCount (work G) ≤ n.choose 2 := by
  by_cases h : Flips G
  · rw [work_of_flips h, edgeCount_compl]
    unfold Flips at h
    omega
  · rw [work_of_not_flips h]
    unfold Flips at h
    omega

/-- The orientation depends only on `n` and `m`: graphs with equally many edges take the same
orientation. -/
theorem flips_iff_of_edgeCount_eq {G H : Graph n} (h : edgeCount G = edgeCount H) :
    Flips G ↔ Flips H := by
  rw [Flips, Flips, h]

/-- Graphs with equally many edges have working graphs with equally many edges
(`linear lem::exact`). -/
theorem edgeCount_work_eq {G H : Graph n} (h : edgeCount G = edgeCount H) :
    edgeCount (work G) = edgeCount (work H) := by
  by_cases hf : Flips G
  · rw [work_of_flips hf, work_of_flips ((flips_iff_of_edgeCount_eq h).1 hf), edgeCount_compl,
      edgeCount_compl, h]
  · rw [work_of_not_flips hf,
      work_of_not_flips fun h' => hf ((flips_iff_of_edgeCount_eq h).2 h'), h]

/-! ### The branch -/

/-- The procedure that labels the working graph. -/
inductive Branch
  /-- The kernel procedure accepts. -/
  | kernel
  /-- The kernel procedure declines and the selection succeeds: propagation and the residual
  completion. -/
  | second
  /-- The kernel procedure declines and the selection fails: the canonization of the whole
  graph. -/
  | whole
  deriving DecidableEq

open scoped Classical in
/-- The branch taken on the working graph `X` (`def::algorithm`, step 2). -/
noncomputable def branch (Ker : KernelSide) (X : Graph n) : Branch :=
  if Ker.accepts X then .kernel else if (Refine.selection X).isSome then .second else .whole

variable (Ker : KernelSide) (Sec : DenseSide)

/-- Acceptance by the kernel procedure is invariant under relabelling. -/
theorem accepts_smul (σ : Equiv.Perm (Fin n)) (X : Graph n) :
    Ker.accepts (σ • X) ↔ Ker.accepts X :=
  Ker.accepts_iso (smulIso σ X)

/-- The success of the selection is invariant under relabelling. -/
theorem isSome_selection_smul (σ : Equiv.Perm (Fin n)) (X : Graph n) :
    (Refine.selection (σ • X)).isSome = (Refine.selection X).isSome := by
  rw [Refine.selection_iso (smulIso σ X), Option.isSome_map]

/-- The branch is invariant under relabelling: it is determined by the outcome of the kernel
tests and by the success of the selection, which are isomorphism invariants. -/
theorem branch_smul (σ : Equiv.Perm (Fin n)) (X : Graph n) :
    branch Ker (σ • X) = branch Ker X := by
  unfold branch
  rw [isSome_selection_smul]
  by_cases h : Ker.accepts X
  · simp [h, (accepts_smul Ker σ X).2 h]
  · have h' : ¬ Ker.accepts (σ • X) := fun h' => h ((accepts_smul Ker σ X).1 h')
    simp [h, h']

/-- The first branch is taken exactly when the kernel procedure accepts. -/
theorem branch_eq_kernel_iff (X : Graph n) : branch Ker X = .kernel ↔ Ker.accepts X := by
  unfold branch
  by_cases h : Ker.accepts X
  · simp [h]
  · by_cases h' : (Refine.selection X).isSome <;> simp [h, h']

/-- The third branch is taken exactly when the kernel procedure declines and the selection
fails. -/
theorem branch_eq_whole_iff (X : Graph n) :
    branch Ker X = .whole ↔ ¬ Ker.accepts X ∧ Refine.selection X = none := by
  unfold branch
  by_cases h : Ker.accepts X
  · simp [h]
  · rcases hs : Refine.selection X with _ | c <;> simp [h]

/-! ### The admissible numberings and the canonical form -/

/-- The admissible numberings of the working graph `X` for the canonizer `C`: an output of the
kernel procedure if it accepts, an output of the second procedure otherwise. -/
def branchRel (C : Relations.GraphCanonizer) (X : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  (Ker.accepts X ∧ Ker.output C X π) ∨ (¬ Ker.accepts X ∧ Sec.output C X π)

/-- On the third branch the numbering is the canonization of the whole working graph. -/
theorem branchRel_of_whole (C : Relations.GraphCanonizer) {X : Graph n}
    (h : branch Ker X = .whole) (π : Equiv.Perm (Fin n)) :
    branchRel Ker Sec C X π ↔ π = C.canon n X := by
  obtain ⟨h1, h2⟩ := (branch_eq_whole_iff Ker X).1 h
  simp [branchRel, h1, Sec.output_of_none C X π h2]

/-- The numberings of the working graph form a canonical labelling relation: the kernel test
is invariant and both procedures are canonical (`linear lem::exact`). -/
theorem branchRel_canonical (C : Relations.GraphCanonizer) :
    IsCanonicalRel (branchRel Ker Sec C (n := n)) :=
  IsCanonicalRel.ite (p := fun X : Graph n => Ker.accepts X) (accepts_smul Ker)
    ((Ker.canonical C n).mono fun _ _ h => h.2) ((Sec.canonical C n).mono fun _ _ h => h.2)

/-- The working graph has an admissible numbering. -/
theorem exists_branchRel (C : Relations.GraphCanonizer) (X : Graph n) :
    ∃ π, branchRel Ker Sec C X π := by
  by_cases h : Ker.accepts X
  · obtain ⟨π, hπ⟩ := Ker.exists_output C X h
    exact ⟨π, Or.inl ⟨h, hπ⟩⟩
  · obtain ⟨π, hπ⟩ := Sec.exists_output C X
    exact ⟨π, Or.inr ⟨h, hπ⟩⟩

/-- The admissible numberings of `G` (`def::algorithm`, step 3): the admissible numberings of
the working graph. A numbering of the complement is used as a numbering of the graph. -/
def algRel (C : Relations.GraphCanonizer) (G : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  branchRel Ker Sec C (work G) π

/-- `linear lem::exact`: the admissible numberings of the combined algorithm form a canonical
labelling relation. Relabelling commutes with the complement, so numberings that agree on the
complements of two isomorphic graphs agree on the graphs. -/
theorem algRel_canonical (C : Relations.GraphCanonizer) :
    IsCanonicalRel (algRel Ker Sec C (n := n)) := by
  intro σ π π' G h h'
  unfold algRel at h h'
  rw [work_smul] at h'
  have key := branchRel_canonical Ker Sec C σ π π' (work G) h h'
  by_cases hf : Flips G
  · rw [work_of_flips hf, smul_compl, smul_compl, smul_compl] at key
    exact compl_injective key
  · rwa [work_of_not_flips hf] at key

/-- The comparison of the combined algorithm is exact (`model lem::exact_comparison`): two graphs
are isomorphic exactly when admissible numberings carry them to the same labelled graph. In that
case `Compare.witness πG πH` is an isomorphism. -/
theorem algRel_smul_eq_iff (C : Relations.GraphCanonizer) {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : algRel Ker Sec C G πG) (hH : algRel Ker Sec C H πH) :
    πG • G = πH • H ↔ Nonempty (G ≃g H) :=
  ⟨fun h => ⟨isoOfSmulEq (Compare.witness_smul h)⟩, fun ⟨φ⟩ =>
    ((algRel_canonical Ker Sec C).smul_eq_of_iso hG hH φ.toEquiv_smul).symm⟩

/-- Every graph has an admissible numbering. -/
theorem exists_algRel (C : Relations.GraphCanonizer) (G : Graph n) :
    ∃ π, algRel Ker Sec C G π :=
  exists_branchRel Ker Sec C (work G)

/-- The canonical form of the combined algorithm, when the graphs on `[n]` are handled with
the canonizer `C n`: the graph relabelled by an admissible numbering. -/
noncomputable def canonForm (C : ℕ → Relations.GraphCanonizer) (n : ℕ) (G : Graph n) :
    Graph n :=
  (exists_algRel Ker Sec (C n) G).choose • G

/-- Every admissible numbering carries the graph to its canonical form. -/
theorem canonForm_eq (C : ℕ → Relations.GraphCanonizer) {G : Graph n}
    {π : Equiv.Perm (Fin n)} (h : algRel Ker Sec (C n) G π) :
    π • G = canonForm Ker Sec C n G :=
  (algRel_canonical Ker Sec (C n)).smul_eq (exists_algRel Ker Sec (C n) G).choose_spec h

/-- `linear lem::exact`: the canonical form is an isomorphism invariant. -/
theorem isCanonForm_canonForm (C : ℕ → Relations.GraphCanonizer) :
    IsCanonForm (canonForm Ker Sec C) := by
  intro n G G' hGG'
  obtain ⟨σ, rfl⟩ := (nonempty_iso_iff G G').1 hGG'
  exact (algRel_canonical Ker Sec (C n) σ _ _ G
    (exists_algRel Ker Sec (C n) G).choose_spec
    (exists_algRel Ker Sec (C n) (σ • G)).choose_spec).symm
end GraphLinear.Linear
