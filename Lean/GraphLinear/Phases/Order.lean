import GraphLinear.Phases.Removal
import GraphLinear.Pieces.Canonical
import GraphLinear.Relations.Local
import GraphLinear.Relations.Canonizer

/-!
# The phases of the second procedure: the output relation and canonicity of the phases

components def::phases and thm::independent: the admissible orders of a coloured matrix
(`IsOrder`: the vertices removed in phase `i` follow those removed earlier, in an admissible
order of records lem::pieces for `E_i` with the last colours `q_i`), the naming rule that the
second procedure starts with (`NamingRule`, instantiated by the naming of anchors def::sides in
`Phases.sidesRule`), and the admissible outputs of the second procedure (`IndepOutput`).

components lem::order, canonicity of the phases (`claim_zero`): by downward induction over the
phases, two admissible orders of a coloured matrix and of its copy give the same labelled matrix
`A` and the same labelled colours of every phase.
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-! ### Definitions -/

/-- components def::phases, the output: `π` is an admissible order of the coloured matrix
`(A, s₀)` after the offset `off`: for every phase `i`, the vertices removed in phase `i` occupy
the positions after those removed earlier, in an admissible order of records lem::pieces for the
matrix `E_i` with the last colours `q_i` (and the loop bits of `E_i`). -/
def IsOrder (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (A : Mat n) (s₀ : State n)
    (off : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, ∃ ρ : Fin n → ℕ,
    Pieces.IsOrder lc (cutAt A s₀ i) (lastAt A s₀ i) (removedAt A s₀ i) ρ ∧
      ∀ v ∈ removedAt A s₀ i, (π v : ℕ) = off + #(s₀.act \ actAt A s₀ i) + ρ v

/-- The interface of a naming procedure (anchors def::sides): `sides G` is `none` when the
naming declines and otherwise the ordered list of the named vertices `K` with the side of every
vertex as its colour. Then `J = Residual.restGraph G I` is the graph on the unnamed vertices
`Residual.rest I`, and its initial colours are `Residual.sigRank G I` (the rank of the side and
the sorted names of the neighbours in `K`). The naming of anchors def::sides is the instance
`Phases.sidesRule`. -/
structure NamingRule where
  /-- The naming procedure. -/
  sides : ∀ {n : ℕ}, Graph n → Option (Residual.Input n)
  /-- The decline flag, the names and the sides are equivariant. -/
  sides_smul : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Graph n),
    sides (σ • G) = (sides G).map (σ • ·)
  /-- The names are distinct. -/
  nodup : ∀ {n : ℕ} (G : Graph n) (I : Residual.Input n), sides G = some I → I.names.Nodup

/-- The fixed matrix `A` of the phases on the unnamed part of `G` for the naming `I`. -/
noncomputable def matOf (G : Graph n) (I : Residual.Input n) : Mat n :=
  startMat (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)

/-- The first state of the phases on the unnamed part of `G` for the naming `I`. -/
noncomputable def stateOf (G : Graph n) (I : Residual.Input n) : State n :=
  start (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)

/-- components thm::independent, the output on a successful naming `I`: the named vertices in
their name order, then the unnamed vertices in an admissible order of the phases. -/
def IsOutput (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (G : Graph n)
    (I : Residual.Input n) (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i) ∧
    IsOrder lc (matOf G I) (stateOf G I) I.names.length π

/-- The naming declines the graph. -/
def Fails (N : NamingRule) (G : Graph n) : Prop := N.sides G = none

/-- **components thm::independent, the admissible outputs of the new second procedure**: on a
successful naming, the names and then the phases with the local canonization of model
lem::relations as the local rule; on a decline, the canonization of the whole graph. -/
def IndepOutput (N : NamingRule) (C : Relations.GraphCanonizer) (G : Graph n)
    (τ : Equiv.Perm (Fin n)) : Prop :=
  (∃ I, N.sides G = some I ∧ IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) G I τ) ∨
    (N.sides G = none ∧ τ = C.canon n G)

/-- The labels of a numbering as natural numbers. -/
def lab (π : Equiv.Perm (Fin n)) : Fin n → ℕ := fun v => (π v : ℕ)

/-- The claim of the induction of components lem::order at phase `i`: two
numberings give the same labelled matrix `A` and the same labelled colours `c_i` on the active
sets of phase `i` of two runs. -/
def Claim (π π' : Equiv.Perm (Fin n)) (A A' : Mat n) (s₀ s₀' : State n) (i : ℕ) : Prop :=
  Pieces.SameLabelled (lab π) (lab π') (actAt A s₀ i) (actAt A' s₀' i) A A'
    (colAt A s₀ i) (colAt A' s₀' i)

/-! ### Canonicity of the phases (components lem::order) -/

/-- Distinct vertices have distinct labels. -/
theorem lab_injective (π : Equiv.Perm (Fin n)) : Function.Injective (lab π) :=
  fun _ _ h => π.injective (Fin.ext h)

/-- The matrix of a copy is symmetric on its active set. -/
theorem IsCopy.isSymmOn {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s s' : State n}
    (h : IsCopy σ A A' s s') (hA : IsSymmOn A s.act) : IsSymmOn A' s'.act := by
  intro x hx y hy
  rw [h.act, mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  show A' (σ u) (σ w) = A' (σ w) (σ u)
  rw [h.mat u hu w hw, h.mat w hw u hu, hA u hu w hw]

/-- lem::order, "the removed set is invariant": the instances of records lem::pieces of
phase `i` of a run and of its copy are isomorphic. -/
theorem IsCopy.isIso_removedAt {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) :
    Pieces.IsIso σ (cutAt A s₀ i) (cutAt A' s₀' i) (lastAt A s₀ i) (lastAt A' s₀' i)
      (removedAt A s₀ i) (removedAt A' s₀' i) :=
  ⟨h.removedAt_eq i, fun _ hx => h.lastAt_eq i (removedAt_subset A s₀ i hx),
    fun _ hx _ hy => h.cutAt_eq i (removedAt_subset A s₀ i hx) (removedAt_subset A s₀ i hy)⟩

/-- Positions shifted by the same constant on both sides. -/
theorem sameLabelled_shift {ρ ρ' p p' : Fin n → ℕ} {R R' : Finset (Fin n)} {M M' : Mat n}
    {c c' : Fin n → ℕ} (h : Pieces.SameLabelled ρ ρ' R R' M M' c c') (k : ℕ)
    (hp : ∀ v ∈ R, p v = k + ρ v) (hp' : ∀ v ∈ R', p' v = k + ρ' v) :
    Pieces.SameLabelled p p' R R' M M' c c' := by
  refine ⟨?_, fun x hx x' hx' hxx' => ?_⟩
  · have e1 : R.image p = (R.image ρ).image (k + ·) := by
      rw [image_image]
      exact image_congr fun v hv => hp v hv
    have e2 : R'.image p' = (R'.image ρ').image (k + ·) := by
      rw [image_image]
      exact image_congr fun v hv => hp' v hv
    rw [e1, e2, h.1]
  · have hρ : ρ x = ρ' x' := by
      have := hp x hx
      have := hp' x' hx'
      omega
    obtain ⟨h1, h2⟩ := h.2 x hx x' hx' hρ
    refine ⟨h1, fun y hy y' hy' hyy' => h2 y hy y' hy' ?_⟩
    have := hp y hy
    have := hp' y' hy'
    omega

/-- **lem::order, the removed set** ("its canonical record preserves the matrix `E` on the
removed set and the last colours there, by pieces"): on a run and its copy, two admissible orders
give the same labelled `E_i`, loop bits and last colours `q_i` on the removed set of every
phase. -/
theorem IsOrder.sameLabelled_removed (hlc : ∀ k, IsCanonicalRel (lc k))
    {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n} (hA : IsSymmOn A s₀.act)
    (hc : IsCopy σ A A' s₀ s₀') {off : ℕ} {π π' : Equiv.Perm (Fin n)}
    (hπ : IsOrder lc A s₀ off π) (hπ' : IsOrder lc A' s₀' off π') (i : ℕ) :
    Pieces.SameLabelled (lab π) (lab π') (removedAt A s₀ i) (removedAt A' s₀' i)
      (cutAt A s₀ i) (cutAt A' s₀' i) (lastAt A s₀ i) (lastAt A' s₀' i) := by
  obtain ⟨ρ, hρ, hp⟩ := hπ i
  obtain ⟨ρ', hρ', hp'⟩ := hπ' i
  have hE := (cutAt_isSymmOn hA i).mono (removedAt_subset A s₀ i)
  have hE' := (cutAt_isSymmOn (hc.isSymmOn hA) i).mono (removedAt_subset A' s₀' i)
  have hS := Pieces.IsOrder.sameLabelled hlc hE hE' (hc.isIso_removedAt i) hρ hρ'
  have hcard : #(s₀'.act \ actAt A' s₀' i) = #(s₀.act \ actAt A s₀ i) := by
    rw [hc.actAt_eq, hc.act, ← map_sdiff, card_map]
  refine sameLabelled_shift hS (off + #(s₀.act \ actAt A s₀ i)) hp fun v hv => ?_
  rw [← hcard]
  exact hp' v hv

/-- **lem::order, the block change** ("the change between `E` and the restriction of `A` is
constant on every pair of last colours and is preserved by isomorphisms"): at points of a run and
of its copy with equal last colours, the change between `A` and `E_i` is the same bit. -/
theorem IsCopy.xor_cutAt {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (hc : IsCopy σ A A' s₀ s₀') (hA : IsSymmOn A s₀.act) (i : ℕ) {x y x' y' : Fin n}
    (hx : x ∈ actAt A s₀ i) (hy : y ∈ actAt A s₀ i) (hx' : x' ∈ actAt A' s₀' i)
    (hy' : y' ∈ actAt A' s₀' i) (hxx : lastAt A s₀ i x = lastAt A' s₀' i x')
    (hyy : lastAt A s₀ i y = lastAt A' s₀' i y') :
    xor (A x y) (cutAt A s₀ i x y) = xor (A' x' y') (cutAt A' s₀' i x' y') := by
  rw [hc.actAt_eq, mem_map] at hx' hy'
  obtain ⟨u, hu, rfl⟩ := hx'
  obtain ⟨w, hw, rfl⟩ := hy'
  have hu0 := actAt_subset A s₀ i hu
  have hw0 := actAt_subset A s₀ i hw
  show xor (A x y) (cutAt A s₀ i x y) = xor (A' (σ u) (σ w)) (cutAt A' s₀' i (σ u) (σ w))
  rw [hc.mat u hu0 w hw0, hc.cutAt_eq i hu hw]
  refine cutAt_blockChange hA i x hx u hu y hy w hw ?_ ?_
  · rw [hxx]; exact hc.lastAt_eq i hu
  · rw [hyy]; exact hc.lastAt_eq i hw

/-- **lem::order, the induction step**: the claim at phase `i + 1` gives the claim at phase `i`.
The labels of the removed set and of the survivors are the same on both sides (the removed set
by `IsOrder.sameLabelled_removed`, the survivors by the claim at `i + 1`); matched points have
equal last colours `q_i` (on the survivors `c_{i+1} = q_i`); `E_i` agrees at matched pairs
(inside the removed set by the records, zero across by `cutAt_eq_false_of_removed`; on the
survivors it is not needed); hence `A` agrees by `IsCopy.xor_cutAt`, and `c_i` agrees because
`q_i` refines it. -/
theorem claim_step (hlc : ∀ k, IsCanonicalRel (lc k)) {σ : Equiv.Perm (Fin n)} {A A' : Mat n}
    {s₀ s₀' : State n} (hA : IsSymmOn A s₀.act) (hc : IsCopy σ A A' s₀ s₀') {off : ℕ}
    {π π' : Equiv.Perm (Fin n)} (hπ : IsOrder lc A s₀ off π) (hπ' : IsOrder lc A' s₀' off π')
    (i : ℕ) (h : Claim π π' A A' s₀ s₀' (i + 1)) : Claim π π' A A' s₀ s₀' i := by
  have h' : Pieces.SameLabelled (lab π) (lab π') (actAt A s₀ (i + 1)) (actAt A' s₀' (i + 1)) A A'
      (lastAt A s₀ i) (lastAt A' s₀' i) := h
  have hR := IsOrder.sameLabelled_removed hlc hA hc hπ hπ' i
  have hS : actAt A s₀ i = removedAt A s₀ i ∪ actAt A s₀ (i + 1) := by
    rw [actAt_succ, union_sdiff_of_subset (removedAt_subset A s₀ i)]
  have hS' : actAt A' s₀' i = removedAt A' s₀' i ∪ actAt A' s₀' (i + 1) := by
    rw [actAt_succ, union_sdiff_of_subset (removedAt_subset A' s₀' i)]
  -- matched points lie on the same side of the removal
  have hside : ∀ x ∈ actAt A s₀ i, ∀ x' ∈ actAt A' s₀' i, lab π x = lab π' x' →
      (x ∈ removedAt A s₀ i ∧ x' ∈ removedAt A' s₀' i) ∨
        (x ∈ actAt A s₀ (i + 1) ∧ x' ∈ actAt A' s₀' (i + 1)) := by
    intro x hx x' _ hxx
    rw [hS, mem_union] at hx
    rcases hx with hx | hx
    · refine Or.inl ⟨hx, ?_⟩
      have hm : lab π x ∈ (removedAt A' s₀' i).image (lab π') := by
        rw [← hR.1]
        exact mem_image_of_mem _ hx
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hm
      have hzx' : z = x' := lab_injective π' (hzx.trans hxx)
      rw [← hzx']
      exact hz
    · refine Or.inr ⟨hx, ?_⟩
      have hm : lab π x ∈ (actAt A' s₀' (i + 1)).image (lab π') := by
        rw [← h'.1]
        exact mem_image_of_mem _ hx
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hm
      have hzx' : z = x' := lab_injective π' (hzx.trans hxx)
      rw [← hzx']
      exact hz
  -- matched points have equal last colours
  have hq : ∀ x ∈ actAt A s₀ i, ∀ x' ∈ actAt A' s₀' i, lab π x = lab π' x' →
      lastAt A s₀ i x = lastAt A' s₀' i x' := by
    intro x hx x' hx' hxx
    rcases hside x hx x' hx' hxx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hR.2 x h1 x' h2 hxx).1
    · exact (h'.2 x h1 x' h2 hxx).1
  refine ⟨?_, fun x hx x' hx' hxx => ⟨?_, fun y hy y' hy' hyy => ?_⟩⟩
  · rw [hS, hS', image_union, image_union, hR.1, h'.1]
  · -- the first colours: the last colours refine them, in the run and in its copy
    have hx'' := hx'
    rw [hc.actAt_eq, mem_map] at hx''
    obtain ⟨u, hu, hux⟩ := hx''
    have hux' : σ u = x' := hux
    subst hux'
    have e1 : lastAt A s₀ i x = lastAt A s₀ i u := (hq x hx _ hx' hxx).trans (hc.lastAt_eq i hu)
    have e2 : colAt A s₀ i x = colAt A s₀ i u := lastAt_refinesOn A s₀ i x hx u hu e1
    rw [e2]
    exact (hc.colAt_eq i hu).symm
  · -- the matrix: the same block change on both sides
    have hB := hc.xor_cutAt hA i hx hy hx' hy' (hq x hx x' hx' hxx) (hq y hy y' hy' hyy)
    rcases hside x hx x' hx' hxx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hside y hy y' hy' hyy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hE := (hR.2 x h1 x' h2 hxx).2 y h3 y' h4 hyy
      rw [hE] at hB
      revert hB
      cases A x y <;> cases A' x' y' <;> cases cutAt A' s₀' i x' y' <;> simp
    · rw [(cutAt_eq_false_of_removed A s₀ i h1 h3).1,
        (cutAt_eq_false_of_removed A' s₀' i h2 h4).1] at hB
      simpa using hB
    · rw [(cutAt_eq_false_of_removed A s₀ i h3 h1).2,
        (cutAt_eq_false_of_removed A' s₀' i h4 h2).2] at hB
      simpa using hB
    · exact (h'.2 x h1 x' h2 hxx).2 y h3 y' h4 hyy

/-- lem::order, the end of the induction ("the recursion ends"): the claim holds when no vertex
is active. -/
theorem claim_of_empty (π π' : Equiv.Perm (Fin n)) (A A' : Mat n) (s₀ s₀' : State n) {i : ℕ}
    (h : actAt A s₀ i = ∅) (h' : actAt A' s₀' i = ∅) : Claim π π' A A' s₀ s₀' i := by
  refine ⟨by rw [h, h']; rfl, fun x hx => ?_⟩
  rw [h] at hx
  exact absurd hx (notMem_empty x)

/-- **components lem::order, canonicity of the phases**: two admissible orders of a coloured
matrix and of its copy give the same labelled matrix `A` and the same labelled first colours
(downward induction from phase `b n`). -/
theorem claim_zero (hlc : ∀ k, IsCanonicalRel (lc k)) {σ : Equiv.Perm (Fin n)} {A A' : Mat n}
    {s₀ s₀' : State n} (hA : IsSymmOn A s₀.act) (hc : IsCopy σ A A' s₀ s₀') {off : ℕ}
    {π π' : Equiv.Perm (Fin n)} (hπ : IsOrder lc A s₀ off π) (hπ' : IsOrder lc A' s₀' off π') :
    Claim π π' A A' s₀ s₀' 0 := by
  have key : ∀ d i, i + d = b n → Claim π π' A A' s₀ s₀' i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact claim_of_empty π π' A A' s₀ s₀' (actAt_eq_empty A s₀ (by omega))
        (actAt_eq_empty A' s₀' (by omega))
    | succ d ih =>
      intro i hi
      exact claim_step hlc hA hc hπ hπ' i (ih (i + 1) (by omega))
  exact key (b n) 0 (by omega)

end GraphLinear.Phases
