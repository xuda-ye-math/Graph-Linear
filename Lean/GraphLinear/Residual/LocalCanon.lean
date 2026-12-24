import GraphLinear.Relations.GadgetDecode
import GraphLinear.Residual.Exists

/-!
# The completion with the local canonization

The completion of records prop::residual with the local canonization of model lem::relations as
its local rule: the relation `ρ = localCanon C Y` is a canonical labelling relation, so on an
input with duplicate-free names admissible outputs exist and all of them give the same labelled
graph, also across relabelled inputs.
-/

namespace GraphLinear.Residual

variable {n : ℕ}

/-- The local canonization of model lem::relations, as a relation for `IsOutput`. -/
theorem localCanon_isCanonicalRel (C : Relations.GraphCanonizer) (k : ℕ) :
    IsCanonicalRel (fun (Y : Coloured k) ρ => ρ = Relations.localCanon C Y) :=
  (isCanonical_iff_rel _).1 (Relations.localCanon_isCanonical C)

/-- With the local canonization an admissible output exists. -/
theorem exists_isOutput_localCanon (C : Relations.GraphCanonizer) (G : Graph n)
    [DecidableRel G.Adj] {I : Input n} (hI : I.names.Nodup) :
    ∃ π, IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) G I π :=
  exists_isOutput (lc := fun _ Y ρ => ρ = Relations.localCanon C Y) (fun _ _ => ⟨_, rfl⟩) G hI

/-- With the local canonization, admissible outputs on an input and on a relabelled copy give
the same labelled graph. -/
theorem IsOutput.smul_eq_localCanon (C : Relations.GraphCanonizer) {G : Graph n}
    {I : Input n} {σ π π' : Equiv.Perm (Fin n)} [DecidableRel G.Adj]
    [DecidableRel (σ • G).Adj] (hI : I.names.Nodup)
    (h : IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) G I π)
    (h' : IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) (σ • G) (σ • I) π') :
    π' • σ • G = π • G :=
  IsOutput.smul_eq (localCanon_isCanonicalRel C) hI h h'

end GraphLinear.Residual
