import GraphLinear.Kernel.Invariance
import GraphLinear.Kernel.Naming

/-!
# Acceptance of the kernel procedure and its invariance

The second test `u ≤ U*` and acceptance of the kernel procedure (`kernel def::trial`) for the
concrete naming of the seeds, without any order parameter: `KernelAccepts G ℓ` is
`KernelAcceptsWith G ℓ (seedName G ℓ)`. Acceptance for every naming injective on the seeds gives
acceptance (the interface of the probability side), and a declined graph declines the concrete
naming. Types, names, messages, colours, `Q`, `u`, the second test and acceptance are invariant
under graph isomorphisms; acceptance does not depend on the decidability instance.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

section Accept

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The second test: `u ≤ U*`. -/
def SecondTest (ℓ : ℕ) : Prop := numAmbiguous G ℓ ≤ ambiguityCap ℓ

/-- The kernel procedure accepts (`kernel def::trial`): both tests pass. -/
def KernelAccepts (ℓ : ℕ) : Prop := FirstTest G ℓ ∧ SecondTest G ℓ

/-- Acceptance is acceptance for the concrete naming. -/
theorem kernelAccepts_iff (ℓ : ℕ) : KernelAccepts G ℓ ↔ KernelAcceptsWith G ℓ (seedName G ℓ) :=
  Iff.rfl

/-- The interface of the probability side: acceptance for every naming injective on the seeds
gives acceptance of the procedure. -/
theorem kernelAccepts_of_forall {ℓ : ℕ}
    (h : ∀ nm : KVert G → ℕ, Set.InjOn nm (seeds G ℓ) → KernelAcceptsWith G ℓ nm) :
    KernelAccepts G ℓ :=
  h _ (seedName_injOn G ℓ)

/-- A declined graph declines a naming injective on the seeds: the concrete one. -/
theorem exists_naming_of_not_kernelAccepts {ℓ : ℕ} (h : ¬ KernelAccepts G ℓ) :
    ∃ nm : KVert G → ℕ, Set.InjOn nm (seeds G ℓ) ∧ ¬ KernelAcceptsWith G ℓ nm :=
  ⟨seedName G ℓ, seedName_injOn G ℓ, h⟩

omit [DecidableRel G.Adj] in
/-- Acceptance does not depend on the decidability instance of the adjacency relation. -/
theorem kernelAccepts_inst (i₁ i₂ : DecidableRel G.Adj) (ℓ : ℕ) :
    @KernelAccepts V _ _ G i₁ ℓ ↔ @KernelAccepts V _ _ G i₂ ℓ := by
  obtain rfl := Subsingleton.elim i₁ i₂
  rfl

end Accept

/-! ### Invariance -/

section Iso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
variable (e : G ≃g G')

/-- The types are invariant. -/
theorem ballCode_iso (ℓ : ℕ) (x : KVert G) :
    ballCode G' ℓ ((kernelIso e).vmap x) = ballCode G ℓ x :=
  (kernelIso e).nodeCode_eq (fun y => by rw [mark_iso]) _ x

/-- The names are invariant. -/
theorem seedName_iso (ℓ : ℕ) (x : KVert G) :
    seedName G' ℓ ((kernelIso e).vmap x) = seedName G ℓ x := by
  have himg : (seeds G' ℓ).image (ballCode G' ℓ) = (seeds G ℓ).image (ballCode G ℓ) := by
    ext c
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(kernelIso e).vmap.symm y, ?_, ?_⟩
      · rw [← mem_seeds_iso e ℓ, Equiv.apply_symm_apply]
        exact hy
      · rw [← ballCode_iso e ℓ, Equiv.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(kernelIso e).vmap y, (mem_seeds_iso e ℓ y).mpr hy, ballCode_iso e ℓ y⟩
  unfold seedName
  rw [himg, ballCode_iso]

/-- The messages are invariant. -/
theorem msg_iso (ℓ : ℕ) (h : KHalf G) : msg G' ℓ ((kernelIso e).hmap h) = msg G ℓ h :=
  msgWith_iso (seedName_iso e ℓ) ℓ h

/-- The colours `χ` are invariant. -/
theorem chi_iso (ℓ : ℕ) (x : KVert G) : chi G' ℓ ((kernelIso e).vmap x) = chi G ℓ x :=
  chiWith_iso (seedName_iso e ℓ) ℓ x

/-- The set `Q` is invariant. -/
theorem mem_ambiguousSet_iso (ℓ : ℕ) (x : KVert G) :
    (kernelIso e).vmap x ∈ ambiguousSet G' ℓ ↔ x ∈ ambiguousSet G ℓ :=
  mem_ambiguousWith_iso (seedName_iso e ℓ) ℓ x

include e in
/-- `u = |Q|` is invariant. -/
theorem numAmbiguous_iso (ℓ : ℕ) : numAmbiguous G' ℓ = numAmbiguous G ℓ :=
  (card_equiv (kernelIso e).vmap fun x => (mem_ambiguousSet_iso e ℓ x).symm).symm

include e in
/-- The second test is invariant. -/
theorem secondTest_iso (ℓ : ℕ) : SecondTest G' ℓ ↔ SecondTest G ℓ := by
  rw [SecondTest, SecondTest, numAmbiguous_iso e]

include e in
/-- Acceptance is invariant. -/
theorem kernelAccepts_iso (ℓ : ℕ) : KernelAccepts G' ℓ ↔ KernelAccepts G ℓ :=
  kernelAcceptsWith_iso (seedName_iso e ℓ) ℓ

end Iso

/-- The types are invariant. -/
theorem isVertexInvariant_ballCode (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G (ballCode G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (ballCode_iso e ℓ) v

/-- The seed names are invariant. -/
theorem isVertexInvariant_seedName (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G (seedName G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (seedName_iso e ℓ) v

/-- The colours `χ` are invariant. -/
theorem isVertexInvariant_chi (ℓ : ℕ) : IsVertexInvariant fun G _ => onKernel G (chi G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (chi_iso e ℓ) v

/-- The set `Q` is invariant. -/
theorem isVertexInvariant_ambiguousSet (ℓ : ℕ) :
    IsVertexInvariant fun G _ => onKernel G fun x => decide (x ∈ ambiguousSet G ℓ) := by
  intro V W _ _ _ _ G G' _ _ e v
  exact onKernel_iso e (fun x => by simp only [mem_ambiguousSet_iso]) v

/-- `u = |Q|` is invariant. -/
theorem isGraphInvariant_numAmbiguous (ℓ : ℕ) : IsGraphInvariant fun G _ => numAmbiguous G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  exact numAmbiguous_iso e ℓ

/-- The second test is invariant. -/
theorem isGraphInvariant_secondTest (ℓ : ℕ) : IsGraphInvariant fun G _ => SecondTest G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  exact propext (secondTest_iso e ℓ)

/-- Acceptance is invariant. -/
theorem isGraphInvariant_kernelAccepts (ℓ : ℕ) :
    IsGraphInvariant fun G _ => KernelAccepts G ℓ := by
  intro V W _ _ _ _ G G' _ _ e
  exact propext (kernelAccepts_iso e ℓ)

end GraphLinear.Kernel
