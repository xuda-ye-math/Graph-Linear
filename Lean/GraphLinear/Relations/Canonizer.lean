import GraphLinear.Canon.Basic
import GraphLinear.Relations.Gadget

/-!
# The external canonization as a hypothesis

The canonization result of model lem::relations enters as a hypothesis without cost: a canonical
labelling rule for simple graphs of every order (`GraphCanonizer`), the weakest form. A
canonizer of binary relations yields one (`RelationCanonizer.toGraphCanonizer`). Without a cost
bound the hypothesis is a theorem (`nonempty_graphCanonizer`); it matters only on the machine.
Coloured structures with colours below `K` are labelled through the gadget: canonize
`gadget K X` and read the original vertices in the order of their labels (`colouredCanon`).
-/

namespace GraphLinear.Relations

variable {u : ℕ}

/-- The external canonization, as a hypothesis without cost: a canonical labelling rule for
graphs on `Fin N` for every `N`. -/
structure GraphCanonizer where
  /-- The labelling rule on graphs of every order. -/
  canon : ∀ N : ℕ, Graph N → Equiv.Perm (Fin N)
  /-- The rule is canonical. -/
  isCanonical : ∀ N : ℕ, IsCanonical (canon N)

/-- The same hypothesis for binary relations. -/
structure RelationCanonizer where
  /-- The labelling rule on binary relations of every order. -/
  canon : ∀ N : ℕ, Coloured N → Equiv.Perm (Fin N)
  /-- The rule is canonical on binary relations. -/
  isCanonical : ∀ N : ℕ, IsCanonicalOn {X : Coloured N | X.IsRelation} (canon N)

open scoped Classical in
/-- A canonizer of binary relations canonizes graphs (the graph form is the weaker hypothesis). -/
theorem RelationCanonizer.isCanonical_graph (R : RelationCanonizer) (N : ℕ) :
    IsCanonical (fun G : Graph N => R.canon N (Coloured.ofGraph G (fun _ => 0))) :=
  IsCanonicalOn.comp (F := fun G : Graph N => Coloured.ofGraph G fun _ => 0)
    (fun σ G => Coloured.ofGraph_smul σ G (fun _ => 0))
    (fun _ _ h => Coloured.ofGraph_injective _ h)
    (fun G => Coloured.isRelation_ofGraph G) (R.isCanonical N)

open scoped Classical in
/-- The graph canonizer obtained from a canonizer of binary relations. -/
noncomputable def RelationCanonizer.toGraphCanonizer (R : RelationCanonizer) : GraphCanonizer :=
  ⟨fun N G => R.canon N (Coloured.ofGraph G (fun _ => 0)), R.isCanonical_graph⟩

/-- Without cost the hypothesis is a theorem. -/
theorem nonempty_graphCanonizer : Nonempty GraphCanonizer :=
  ⟨⟨fun N => (exists_isCanonical (N := N) (α := Graph N)).choose,
    fun N => (exists_isCanonical (N := N) (α := Graph N)).choose_spec⟩⟩

/-- Canonical labelling of a coloured structure with colours below `K` through the gadget: the
original vertices in the order of their labels in the canonical labelling of the gadget. -/
def colouredCanon (C : GraphCanonizer) (K : ℕ) (X : Coloured u) : Equiv.Perm (Fin u) :=
  readOff (fun x => C.canon _ (gadget K X) (origSlot K x))

end GraphLinear.Relations
