import GraphLinear.LinearV2.Interface
import GraphLinear.Pilot.Log

/-!
# The control flow of the new algorithm

`linear def::algorithm` (new version) as a pure specification:

1. two counting rounds from one colour on the original graph (`Shortcut`, the discrete case of
   the pilot program); if the colours are distinct the numbering by colour (`shortcutLabel`);
2. otherwise the working graph `Linear.work G` (the complement when `2 m > (n choose 2)`) and the
   kernel procedure on it; on acceptance its output;
3. on a decline the second procedure on the same working graph, which on a failed naming
   canonizes the whole working graph (`SecondSide.output_of_fails`).

`branch` records the procedure that labels the graph, `algRel` the admissible numberings. The
admissible numberings form one canonical labelling relation (`algRel_canonical`, `lem::exact`),
and `canonForm` is the canonical form of the new algorithm (`isCanonForm_canonForm`). The case
`n ≤ 1` of the paper is a case of the shortcut (`shortcut_of_le_one`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input
open Linear (KernelSide Flips work)

variable {n : ℕ}

/-! ### The two-round shortcut on the original graph -/

/-- The two-round shortcut succeeds (`linear def::algorithm`, step 1): two counting rounds from
one colour, as the machine computes them (`Pilot.mrounds`), give distinct colours on the
original graph. This is the discrete case of the pilot program. -/
def Shortcut (G : Graph n) : Prop := Refine.IsDiscrete (Pilot.mrounds G 2)

/-- The numbering of the shortcut: the vertices in the order of their colours. -/
noncomputable def shortcutLabel (G : Graph n) : Equiv.Perm (Fin n) :=
  Refine.labelling (Pilot.mrounds G 2)

/-- The shortcut is the discreteness of two rounds of colour refinement. -/
theorem shortcut_iff_rounds (G : Graph n) : Shortcut G ↔ Refine.IsDiscrete (Refine.rounds G 2) :=
  Pilot.isDiscrete_mrounds_iff G 2

/-- `linear lem::exact`, step 1: the success of the shortcut is an isomorphism invariant. -/
theorem shortcut_iso {G G' : Graph n} (φ : G ≃g G') : Shortcut G' ↔ Shortcut G :=
  Pilot.isDiscrete_iff_of_iso φ

/-- The success of the shortcut is invariant under relabelling. -/
theorem shortcut_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) : Shortcut (σ • G) ↔ Shortcut G :=
  shortcut_iso (smulIso σ G)

/-- Every colouring of at most one vertex is discrete: on `n ≤ 1` the shortcut succeeds. -/
theorem shortcut_of_le_one (hn : n ≤ 1) (G : Graph n) : Shortcut G := by
  intro v w _
  apply Fin.ext
  have := v.isLt
  have := w.isLt
  omega

/-- The shortcut fails on a graph with an automorphism that moves a vertex: the colours of the
rounds are invariant, so the vertex and its image get the same colour. -/
theorem not_shortcut_of_aut {G : Graph n} (φ : G ≃g G) {v : Fin n} (hv : φ v ≠ v) :
    ¬ Shortcut G :=
  fun h => hv (h (Pilot.mrounds_iso φ 2 v))

/-- The numbering of the shortcut is canonical on the graphs on which the shortcut succeeds. -/
theorem shortcutRel_canonical :
    IsCanonicalRel fun (G : Graph n) π => Shortcut G ∧ π = shortcutLabel G := by
  rintro σ π π' G ⟨hG, rfl⟩ ⟨-, rfl⟩
  exact isCanonicalOn_labelling (χ := fun G : Graph n => Pilot.mrounds G 2)
    ((isInvariantColouring_iff_refine _).2 (Pilot.isInvariantColouring_mrounds 2)) σ G hG

/-! ### The branch -/

/-- The procedure that labels the graph. -/
inductive Branch
  /-- The two-round shortcut succeeds on the original graph. -/
  | shortcut
  /-- The kernel procedure accepts the working graph. -/
  | kernel
  /-- The kernel procedure declines and the naming succeeds: the named points by side and name,
  then the phases. -/
  | second
  /-- The kernel procedure declines and the naming fails: the canonization of the whole working
  graph. -/
  | whole
  deriving DecidableEq

variable (Ker : KernelSide) (Sec : SecondSide)

open scoped Classical in
/-- The branch taken on `G` (`linear def::algorithm`, steps 1 to 3). -/
noncomputable def branch (G : Graph n) : Branch :=
  if Shortcut G then .shortcut else if Ker.accepts (work G) then .kernel
  else if Sec.fails (work G) then .whole else .second

/-- The failure of the naming is invariant under relabelling. -/
theorem fails_smul (σ : Equiv.Perm (Fin n)) (X : Graph n) : Sec.fails (σ • X) ↔ Sec.fails X :=
  Sec.fails_iso (smulIso σ X)

/-- `linear lem::exact`, step 3: the branch is invariant under relabelling. -/
theorem branch_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    branch Ker Sec (σ • G) = branch Ker Sec G := by
  have hs := shortcut_smul σ G
  have ha := Linear.accepts_smul Ker σ (work G)
  have hf := fails_smul Sec σ (work G)
  unfold branch
  rw [Linear.work_smul]
  by_cases h : Shortcut G
  · simp only [h, hs.2 h, ↓reduceIte]
  · simp only [h, mt hs.1 h, ↓reduceIte]
    by_cases h1 : Ker.accepts (work G)
    · simp only [h1, ha.2 h1, ↓reduceIte]
    · simp only [h1, mt ha.1 h1, ↓reduceIte]
      by_cases h2 : Sec.fails (work G)
      · simp only [h2, hf.2 h2, ↓reduceIte]
      · simp only [h2, mt hf.1 h2, ↓reduceIte]

/-- The first branch is taken exactly when the shortcut succeeds. -/
theorem branch_eq_shortcut_iff (G : Graph n) : branch Ker Sec G = .shortcut ↔ Shortcut G := by
  unfold branch
  by_cases h : Shortcut G
  · simp [h]
  · by_cases h1 : Ker.accepts (work G) <;> by_cases h2 : Sec.fails (work G) <;> simp [h, h1, h2]

/-- The branch of the kernel procedure is taken exactly when the shortcut fails and the kernel
procedure accepts the working graph. -/
theorem branch_eq_kernel_iff (G : Graph n) :
    branch Ker Sec G = .kernel ↔ ¬ Shortcut G ∧ Ker.accepts (work G) := by
  unfold branch
  by_cases h : Shortcut G
  · simp [h]
  · by_cases h1 : Ker.accepts (work G) <;> by_cases h2 : Sec.fails (work G) <;> simp [h, h1, h2]

/-- The last branch is taken exactly when the shortcut fails, the kernel procedure declines the
working graph and the naming fails. -/
theorem branch_eq_whole_iff (G : Graph n) :
    branch Ker Sec G = .whole ↔
      ¬ Shortcut G ∧ ¬ Ker.accepts (work G) ∧ Sec.fails (work G) := by
  unfold branch
  by_cases h : Shortcut G
  · simp [h]
  · by_cases h1 : Ker.accepts (work G) <;> by_cases h2 : Sec.fails (work G) <;> simp [h, h1, h2]

/-! ### The admissible numberings and the canonical form -/

/-- The admissible numberings of the working graph `X` for the canonizer `C`: an output of the
kernel procedure if it accepts, an output of the second procedure otherwise. -/
def branchRel (C : Relations.GraphCanonizer) (X : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  (Ker.accepts X ∧ Ker.output C X π) ∨ (¬ Ker.accepts X ∧ Sec.output C X π)

/-- The numberings of the working graph form a canonical labelling relation. -/
theorem branchRel_canonical (C : Relations.GraphCanonizer) :
    IsCanonicalRel (branchRel Ker Sec C (n := n)) :=
  IsCanonicalRel.ite (p := fun X : Graph n => Ker.accepts X) (Linear.accepts_smul Ker)
    ((Ker.canonical C n).mono fun _ _ h => h.2) ((Sec.canonical C n).mono fun _ _ h => h.2)

/-- The working graph has an admissible numbering. -/
theorem exists_branchRel (C : Relations.GraphCanonizer) (X : Graph n) :
    ∃ π, branchRel Ker Sec C X π := by
  by_cases h : Ker.accepts X
  · obtain ⟨π, hπ⟩ := Ker.exists_output C X h
    exact ⟨π, Or.inl ⟨h, hπ⟩⟩
  · obtain ⟨π, hπ⟩ := Sec.exists_output C X
    exact ⟨π, Or.inr ⟨h, hπ⟩⟩

/-- `linear lem::exact`, step 2: the numberings of the working graph, used as numberings of the
graph itself, form a canonical labelling relation, because relabelling commutes with the
complement. -/
theorem workRel_canonical (C : Relations.GraphCanonizer) :
    IsCanonicalRel fun (G : Graph n) π => branchRel Ker Sec C (work G) π := by
  intro σ π π' G h h'
  simp only [Linear.work_smul] at h'
  have key := branchRel_canonical Ker Sec C σ π π' (work G) h h'
  by_cases hf : Flips G
  · rw [Linear.work_of_flips hf, smul_compl, smul_compl, smul_compl] at key
    exact compl_injective key
  · rwa [Linear.work_of_not_flips hf] at key

/-- **The admissible numberings of `G`** (`linear def::algorithm`): the numbering by colour when
the two-round shortcut succeeds on the original graph; otherwise the admissible numberings of
the working graph. -/
def algRel (C : Relations.GraphCanonizer) (G : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  (Shortcut G ∧ π = shortcutLabel G) ∨ (¬ Shortcut G ∧ branchRel Ker Sec C (work G) π)

/-- `linear lem::exact`: the admissible numberings of the new algorithm form one canonical
labelling relation: the test of the shortcut is invariant, the numbering by colour is canonical
where the colours are distinct, and the numberings of the working graph are canonical. -/
theorem algRel_canonical (C : Relations.GraphCanonizer) :
    IsCanonicalRel (algRel Ker Sec C (n := n)) :=
  IsCanonicalRel.ite (p := fun G : Graph n => Shortcut G) shortcut_smul shortcutRel_canonical
    ((workRel_canonical Ker Sec C).mono fun _ _ h => h.2)

/-- When the shortcut succeeds the only admissible numbering is the numbering by colour. -/
theorem algRel_of_shortcut (C : Relations.GraphCanonizer) {G : Graph n} (h : Shortcut G)
    (π : Equiv.Perm (Fin n)) : algRel Ker Sec C G π ↔ π = shortcutLabel G := by
  simp [algRel, h]

/-- When the shortcut fails the admissible numberings are those of the working graph. -/
theorem algRel_of_not_shortcut (C : Relations.GraphCanonizer) {G : Graph n} (h : ¬ Shortcut G)
    (π : Equiv.Perm (Fin n)) : algRel Ker Sec C G π ↔ branchRel Ker Sec C (work G) π := by
  simp [algRel, h]

/-- On the branch of the kernel procedure the admissible numberings are its outputs on the
working graph. -/
theorem algRel_of_kernel (C : Relations.GraphCanonizer) {G : Graph n}
    (h : branch Ker Sec G = .kernel) (π : Equiv.Perm (Fin n)) :
    algRel Ker Sec C G π ↔ Ker.output C (work G) π := by
  obtain ⟨h1, h2⟩ := (branch_eq_kernel_iff Ker Sec G).1 h
  simp [algRel, branchRel, h1, h2]

/-- On the last branch the canonization of the whole working graph is an admissible
numbering. -/
theorem algRel_of_whole (C : Relations.GraphCanonizer) {G : Graph n}
    (h : branch Ker Sec G = .whole) : algRel Ker Sec C G (C.canon n (work G)) := by
  obtain ⟨h1, h2, h3⟩ := (branch_eq_whole_iff Ker Sec G).1 h
  exact Or.inr ⟨h1, Or.inr ⟨h2, Sec.output_of_fails C _ h3⟩⟩

/-- Every graph has an admissible numbering. -/
theorem exists_algRel (C : Relations.GraphCanonizer) (G : Graph n) :
    ∃ π, algRel Ker Sec C G π := by
  by_cases h : Shortcut G
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨π, hπ⟩ := exists_branchRel Ker Sec C (work G)
    exact ⟨π, Or.inr ⟨h, hπ⟩⟩

/-- The comparison of the new algorithm is exact (`model lem::exact_comparison`): two graphs are
isomorphic exactly when admissible numberings carry them to the same labelled graph. In that
case `Compare.witness πG πH` is an isomorphism. -/
theorem algRel_smul_eq_iff (C : Relations.GraphCanonizer) {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : algRel Ker Sec C G πG) (hH : algRel Ker Sec C H πH) :
    πG • G = πH • H ↔ Nonempty (G ≃g H) :=
  ⟨fun h => ⟨isoOfSmulEq (Compare.witness_smul h)⟩, fun ⟨φ⟩ =>
    ((algRel_canonical Ker Sec C).smul_eq_of_iso hG hH φ.toEquiv_smul).symm⟩

/-- **The canonical form** of the new algorithm, when the graphs on `[n]` are handled with the
canonizer `C n`: the graph relabelled by an admissible numbering. -/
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

/-- When the shortcut succeeds the canonical form is the canonical form of the pilot, whatever
the pilot does otherwise: the discrete case of the pilot program computes it. -/
theorem canonForm_of_shortcut (C : ℕ → Relations.GraphCanonizer) (F : ∀ u, Graph u → Graph u)
    {G : Graph n} (h : Shortcut G) : canonForm Ker Sec C n G = Pilot.canonPilot F n G := by
  rw [← canonForm_eq Ker Sec C (Or.inl ⟨h, rfl⟩)]
  exact (Pilot.numbers_of_isDiscrete F h).1

end GraphLinear.LinearV2
