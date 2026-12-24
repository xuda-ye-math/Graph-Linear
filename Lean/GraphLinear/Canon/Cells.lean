import GraphLinear.Canon.Basic
import GraphLinear.Refine.Canonical
import Mathlib.Data.Finset.Sort

/-!
# Ordered cell sizes and the bridge to the `≃g` form of invariance

The ordered cell sizes of a colouring list the sizes of its cells in increasing order of colour
(Paper §3.1); for an invariant colouring rule they are an isomorphism invariant, whatever the
order of the vertices inside the cells. Cells and singletons are those of `Refine`.

For graphs, invariance of a colouring rule under the permutation action is the `≃g` form
`Refine.IsInvariantColouring` of the refinement files, and the labelling by colour order of a
discrete invariant colouring is a canonical labelling rule on the graphs where it is discrete.
-/

namespace GraphLinear

open Finset

variable {N n : ℕ}

/-! ### Ordered cell sizes -/

/-- The sizes of the cells, listed in increasing order of colour (Paper §3.1). -/
def orderedCellSizes (χ : Fin N → ℕ) : List ℕ :=
  ((univ.image χ).sort (· ≤ ·)).map fun c => #(Refine.cell χ c)

theorem orderedCellSizes_comp_perm (χ : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    orderedCellSizes (fun v => χ (σ v)) = orderedCellSizes χ := by
  have himage : univ.image (fun v => χ (σ v)) = univ.image χ := by
    ext c
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨σ v, hv⟩, fun ⟨v, hv⟩ => ⟨σ⁻¹ v, by simpa using hv⟩⟩
  have hcell : ∀ c, #(Refine.cell (fun v => χ (σ v)) c) = #(Refine.cell χ c) := fun c => by
    refine card_bij (fun v _ => σ v) (fun v hv => ?_) (fun v _ w _ h => σ.injective h)
      (fun w hw => ⟨σ⁻¹ w, ?_, by simp⟩)
    · simpa [Refine.mem_cell] using hv
    · simpa [Refine.mem_cell] using hw
  simp only [orderedCellSizes, himage, hcell]

/-- The ordered cell sizes of an invariant colouring are an isomorphism invariant, whatever
the order of the vertices inside the cells. -/
theorem IsInvariantColouring.orderedCellSizes {α : Type*} [MulAction (Equiv.Perm (Fin N)) α]
    {χ : α → Fin N → ℕ} (h : IsInvariantColouring χ) :
    IsInvariant N (fun x => GraphLinear.orderedCellSizes (χ x)) := by
  intro σ x
  have hχ : χ (σ • x) = fun w => χ x (σ⁻¹ w) := funext fun w => by
    simpa using h σ x (σ⁻¹ w)
  simp only [hχ]
  exact orderedCellSizes_comp_perm (χ x) σ⁻¹

/-! ### The `≃g` form -/

/-- For graphs, invariance under the permutation action is the `≃g` form of invariance. -/
theorem isInvariantColouring_iff_refine {γ : Type*} [LinearOrder γ] (χ : Graph n → Fin n → γ) :
    IsInvariantColouring χ ↔ Refine.IsInvariantColouring χ := by
  constructor
  · intro h G H φ v
    have := h φ.toEquiv G v
    rw [φ.toEquiv_smul] at this
    exact this
  · intro h σ G v
    exact h G (σ • G) (smulIso σ G) v

/-- The canonical form of `Refine` is the relabelling by the labelling of the colouring. -/
theorem Refine.canonForm_eq_smul {γ : Type*} [LinearOrder γ] (G : Graph n) (c : Fin n → γ) :
    Refine.canonForm G c = Refine.labelling c • G := rfl

/-- The labelling by colour order of an invariant colouring rule is canonical on the graphs whose
colouring is discrete. -/
theorem isCanonicalOn_labelling {γ : Type*} [LinearOrder γ] {χ : Graph n → Fin n → γ}
    (hχ : IsInvariantColouring χ) :
    IsCanonicalOn {G | Refine.IsDiscrete (χ G)} (fun G => Refine.labelling (χ G)) :=
  fun σ _ hG => Refine.canonForm_perm ((isInvariantColouring_iff_refine χ).1 hχ) hG σ

end GraphLinear
