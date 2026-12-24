import GraphLinear.Canon.Basic
import GraphLinear.Forest.Free

/-!
# Local instances of marked graphs

The local instance of a marked graph on the vertices `ι 0, …, ι (k - 1)` (`MGraph.restrict`):
the graph pulled back along `ι`, with the marks of the listed vertices. Another enumeration of the
same vertices relabels the local instance (`restrict_comp_perm`), a global relabelling carried
along the enumeration leaves it unchanged (`restrict_smul`), and in consequence the labelled
local instance of a canonical labelling relation depends only on the set of the listed vertices,
also across relabelled marked graphs (relocation: `smul_restrict_eq`,
`smul_restrict_eq_of_smul`). These are the analogues for marked graphs of
`Coloured.restrict_comp_perm`, `Coloured.restrict_smul` and `Relations.canonForm_restrict_eq`.
-/

namespace GraphLinear.Forest.MGraph

variable {n k : ℕ}

/-- The local instance of a marked graph on the vertices `ι 0, …, ι (k - 1)`. -/
def restrict (X : MGraph n) (ι : Fin k → Fin n) : MGraph k :=
  ⟨X.graph.comap ι, fun a => X.mark (ι a)⟩

@[simp] theorem restrict_adj (X : MGraph n) (ι : Fin k → Fin n) (a b : Fin k) :
    (X.restrict ι).graph.Adj a b ↔ X.graph.Adj (ι a) (ι b) := Iff.rfl

@[simp] theorem restrict_mark (X : MGraph n) (ι : Fin k → Fin n) (a : Fin k) :
    (X.restrict ι).mark a = X.mark (ι a) := rfl

/-- Another enumeration of the same local vertices relabels the local instance. -/
theorem restrict_comp_perm (X : MGraph n) (ι : Fin k → Fin n) (τ : Equiv.Perm (Fin k)) :
    X.restrict (fun a => ι (τ a)) = τ⁻¹ • X.restrict ι := by
  refine MGraph.ext ?_ (funext fun a => ?_)
  · ext a b
    rw [MGraph.smul_graph, smul_adj, inv_inv]
    rfl
  · rw [MGraph.smul_mark, inv_inv]
    rfl

/-- A global relabelling carried along the enumeration leaves the local instance unchanged. -/
theorem restrict_smul (X : MGraph n) (ι : Fin k → Fin n) (σ : Equiv.Perm (Fin n)) :
    (σ • X).restrict (fun a => σ (ι a)) = X.restrict ι := by
  refine MGraph.ext ?_ (funext fun a => ?_)
  · ext a b
    rw [restrict_adj, restrict_adj, MGraph.smul_graph, smul_adj_apply]
  · rw [restrict_mark, restrict_mark, MGraph.smul_mark]
    simp

/-- Relocation: for a canonical labelling relation, admissible labellings of the local instances
along two enumerations of the same vertices give the same labelled local instance. -/
theorem smul_restrict_eq {R : MGraph k → Equiv.Perm (Fin k) → Prop} (hR : IsCanonicalRel R)
    (X : MGraph n) {ι ι' : Fin k → Fin n} (hι : Function.Injective ι)
    (hι' : Function.Injective ι') (hrange : Set.range ι = Set.range ι')
    {π π' : Equiv.Perm (Fin k)} (h : R (X.restrict ι) π) (h' : R (X.restrict ι') π') :
    π' • X.restrict ι' = π • X.restrict ι := by
  have hmem : ∀ a, ι' a ∈ Set.range ι := fun a => by
    rw [hrange]
    exact Set.mem_range_self a
  let f : Fin k → Fin k := fun a => (Equiv.ofInjective ι hι).symm ⟨ι' a, hmem a⟩
  have hf : ∀ a, ι (f a) = ι' a := fun a => Equiv.apply_ofInjective_symm hι _
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1
    fun a b hab => hι' (by rw [← hf a, ← hf b, hab]))
  have hτ : ∀ a, ι (τ a) = ι' a := hf
  have hX : X.restrict ι' = τ⁻¹ • X.restrict ι := by
    rw [← restrict_comp_perm]
    congr 1
    funext a
    exact (hτ a).symm
  rw [hX] at h' ⊢
  exact hR τ⁻¹ π π' (X.restrict ι) h h'

/-- Relocation across a relabelling: if `σ • X = X'` and `ι'` lists the images under `σ` of the
vertices listed by `ι`, admissible labellings of the two local instances give the same labelled
local instance. -/
theorem smul_restrict_eq_of_smul {R : MGraph k → Equiv.Perm (Fin k) → Prop}
    (hR : IsCanonicalRel R) {X X' : MGraph n} (σ : Equiv.Perm (Fin n)) (hX : σ • X = X')
    {ι ι' : Fin k → Fin n} (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hrange : Set.range ι' = σ '' Set.range ι) {π π' : Equiv.Perm (Fin k)}
    (h : R (X.restrict ι) π) (h' : R (X'.restrict ι') π') :
    π' • X'.restrict ι' = π • X.restrict ι := by
  have he : X'.restrict (fun a => σ (ι a)) = X.restrict ι := by
    rw [← hX, restrict_smul]
  have hσι : Function.Injective fun a => σ (ι a) := σ.injective.comp hι
  have hr : Set.range (fun a => σ (ι a)) = Set.range ι' := by
    rw [hrange, ← Set.range_comp]
    rfl
  rw [← he] at h ⊢
  exact smul_restrict_eq hR X' hσι hι' hr h h'

end GraphLinear.Forest.MGraph
