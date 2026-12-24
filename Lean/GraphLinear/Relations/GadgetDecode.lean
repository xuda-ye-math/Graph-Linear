import GraphLinear.Relations.GadgetIso
import GraphLinear.Relations.Local

/-!
# Decoding relabelled gadgets and the canonicity of the local canonization

Model lem::relations, the canonization of coloured structures through the gadget. Reading the
original vertices of a relabelled gadget in the order of their labels recovers a relabelled copy
of the structure, and this copy is a function of the relabelled gadget alone (`exists_decode`):
two relabelled gadgets that coincide differ by a gadget isomorphism, which restricts to a
colour-preserving isomorphism (`gadget_restrict`). With a canonical labelling of graphs this
makes `colouredCanon` canonical on structures with colours below `K`, and `localCanon`, which
compresses the colours first, canonical on all coloured structures.
-/

namespace GraphLinear.Relations

variable {u : ℕ}

/-- For injective labels, renaming the vertices first and then reading them off in the order of
their labels composes the two orders. -/
theorem readOff_comp {M : ℕ} {g : Fin u → Fin M} (hg : Function.Injective g)
    (σ : Equiv.Perm (Fin u)) : readOff (fun x => g (σ x)) = readOff g * σ := by
  have h := Tuple.comp_perm_comp_sort_eq_comp_sort (f := g) (σ := σ)
  have h' : σ * Tuple.sort (g ∘ σ) = Tuple.sort g := by
    ext1 x
    exact hg (congrFun h x)
  have h2 : Tuple.sort (g ∘ σ) = σ⁻¹ * Tuple.sort g := eq_inv_mul_of_mul_eq h'
  show (Tuple.sort (g ∘ σ))⁻¹ = (Tuple.sort g)⁻¹ * σ
  rw [h2, mul_inv_rev, inv_inv]

/-- Two relabellings of gadgets that coincide read off the same structure. -/
theorem readOff_smul_eq_of_smul_gadget_eq {K : ℕ} {X Y : Coloured u} (hX : X.Bounded K)
    (hY : Y.Bounded K) {π π' : Equiv.Perm (Fin (gadgetSize u K))}
    (h : π • gadget K X = π' • gadget K Y) :
    readOff (fun x => π (origSlot K x)) • X = readOff (fun x => π' (origSlot K x)) • Y := by
  have h' : (π'⁻¹ * π) • gadget K X = gadget K Y := by rw [mul_smul, h, inv_smul_smul]
  obtain ⟨σ, rfl, hσ⟩ := gadget_restrict hX hY _ h'
  have hg : (fun x => π (origSlot K x)) = fun x => (fun y => π' (origSlot K y)) (σ x) := by
    funext x
    have := congrArg π' (hσ x)
    simpa [Equiv.Perm.mul_apply] using this
  have hinj : Function.Injective fun y => π' (origSlot K y) :=
    π'.injective.comp (origSlot_injective K)
  rw [hg, readOff_comp hinj, mul_smul]

open Classical in
/-- A decoder of relabelled gadgets: on a relabelled gadget of a structure with colours below
`K`, the structure read off in the order of the labels of the original vertices. -/
noncomputable def decodeGadget (u K : ℕ) (H : Graph (gadgetSize u K)) : Coloured u :=
  if h : ∃ q : Coloured u × Equiv.Perm (Fin (gadgetSize u K)),
      q.1.Bounded K ∧ q.2 • gadget K q.1 = H then
    readOff (fun x => h.choose.2 (origSlot K x)) • h.choose.1
  else ⟨fun _ => 0, fun _ _ => 0⟩

/-- Reading the original vertices of any relabelled gadget in order of their labels recovers the
structure: the result is a function of the relabelled gadget alone. -/
theorem exists_decode (u K : ℕ) :
    ∃ decode : Graph (gadgetSize u K) → Coloured u, ∀ X : Coloured u, X.Bounded K →
      ∀ π : Equiv.Perm (Fin (gadgetSize u K)),
        decode (π • gadget K X) = readOff (fun x => π (origSlot K x)) • X := by
  refine ⟨decodeGadget u K, fun X hX π => ?_⟩
  have hex : ∃ q : Coloured u × Equiv.Perm (Fin (gadgetSize u K)),
      q.1.Bounded K ∧ q.2 • gadget K q.1 = π • gadget K X := ⟨(X, π), hX, rfl⟩
  rw [decodeGadget, dite_eq_left hex]
  exact readOff_smul_eq_of_smul_gadget_eq hex.choose_spec.1 hX hex.choose_spec.2

/-- Gadgets of structures with colours below `K` are isomorphic exactly when the structures
are. -/
theorem gadget_iso_iff {K : ℕ} {X Y : Coloured u} (hX : X.Bounded K) (hY : Y.Bounded K) :
    (∃ τ : Equiv.Perm (Fin (gadgetSize u K)), τ • gadget K X = gadget K Y) ↔
      ∃ σ : Equiv.Perm (Fin u), σ • X = Y := by
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨σ, hσ, -⟩ := gadget_restrict hX hY τ h
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨τ, -, hτ⟩ := gadget_lift K X σ
    exact ⟨τ, hτ⟩

/-- Labelling through the gadget is canonical on the structures with colours below `K`. -/
theorem colouredCanon_isCanonicalOn (C : GraphCanonizer) (K : ℕ) :
    IsCanonicalOn {X : Coloured u | X.Bounded K} (colouredCanon C K) := by
  intro σ X hX
  obtain ⟨τ, -, hτ⟩ := gadget_lift K X σ
  have hσX : (σ • X).Bounded K := (Coloured.bounded_smul_iff K σ X).2 hX
  have key : C.canon _ (gadget K (σ • X)) • gadget K (σ • X) =
      C.canon _ (gadget K X) • gadget K X := by
    rw [← hτ]
    exact C.isCanonical _ τ (gadget K X)
  exact readOff_smul_eq_of_smul_gadget_eq hσX hX key

/-- The local canonization of model lem::relations is canonical on all coloured structures. -/
theorem localCanon_isCanonical (C : GraphCanonizer) : IsCanonical (localCanon C (u := u)) :=
  isCanonical_comp_compress (colouredCanon_isCanonicalOn C _)

end GraphLinear.Relations
