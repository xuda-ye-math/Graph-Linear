import GraphLinear.Canon.Action

/-!
# Coloured structures

A coloured structure on `Fin N` gives a colour to every vertex and to every ordered pair of
vertices, the diagonal included (model def::canonical). Binary relations are the structures with
vertex colours `0` and pair colours in `{0, 1}`; a graph with vertex colours is the structure whose
pair colour is the adjacency indicator. Permutations act by carrying the colours of `v` and of
`(v, w)` to `σ v` and `(σ v, σ w)`; a permutation is a colour-preserving isomorphism from `X` to
`Y` exactly when `σ • X = Y`. The restriction to an enumeration of some vertices is the local
instance on these vertices.
-/

namespace GraphLinear

/-- A coloured structure on `Fin N`: a colour for every vertex and a colour for every ordered
pair of vertices, the diagonal included. -/
@[ext] structure Coloured (N : ℕ) where
  /-- The colour of a vertex. -/
  vc : Fin N → ℕ
  /-- The colour of an ordered pair. -/
  pc : Fin N → Fin N → ℕ

namespace Coloured

variable {N n u : ℕ}

/-- Relabelling of coloured structures: `σ • X` carries the colours of `X` at `v` and at
`(v, w)` to `σ v` and `(σ v, σ w)`. -/
instance : MulAction (Equiv.Perm (Fin N)) (Coloured N) where
  smul σ X := ⟨fun v => X.vc (σ⁻¹ v), fun v w => X.pc (σ⁻¹ v) (σ⁻¹ w)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_vc (σ : Equiv.Perm (Fin N)) (X : Coloured N) (v : Fin N) :
    (σ • X).vc v = X.vc (σ⁻¹ v) := rfl

@[simp] theorem smul_pc (σ : Equiv.Perm (Fin N)) (X : Coloured N) (v w : Fin N) :
    (σ • X).pc v w = X.pc (σ⁻¹ v) (σ⁻¹ w) := rfl

/-- A colour-preserving isomorphism in pointwise form. -/
theorem smul_eq_iff (σ : Equiv.Perm (Fin N)) (X Y : Coloured N) :
    σ • X = Y ↔ (∀ v, Y.vc (σ v) = X.vc v) ∧ ∀ v w, Y.pc (σ v) (σ w) = X.pc v w := by
  constructor
  · rintro rfl
    exact ⟨fun v => by simp, fun v w => by simp⟩
  · rintro ⟨hv, hp⟩
    ext v
    · simpa using (hv (σ⁻¹ v)).symm
    · rename_i w
      simpa using (hp (σ⁻¹ v) (σ⁻¹ w)).symm

/-- The coloured structure of a graph with vertex colours `c`: pair colour `1` on adjacent
ordered pairs and `0` elsewhere (the diagonal is `0`). -/
def ofGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : Fin N → ℕ) : Coloured N :=
  ⟨c, fun v w => if G.Adj v w then 1 else 0⟩

@[simp] theorem ofGraph_vc (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : Fin N → ℕ)
    (v : Fin N) : (ofGraph G c).vc v = c v := rfl

@[simp] theorem ofGraph_pc (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : Fin N → ℕ)
    (v w : Fin N) : (ofGraph G c).pc v w = if G.Adj v w then 1 else 0 := rfl

/-- The pair colours of `ofGraph` do not depend on the decision procedure for adjacency. -/
theorem ofGraph_congr (G : SimpleGraph (Fin N)) (i i' : DecidableRel G.Adj) (c : Fin N → ℕ) :
    @ofGraph N G i c = @ofGraph N G i' c := by
  rw [Subsingleton.elim i i']

theorem ofGraph_smul (σ : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    [DecidableRel (σ • G).Adj] (c : Fin N → ℕ) :
    ofGraph (σ • G) (fun v => c (σ⁻¹ v)) = σ • ofGraph G c := by
  ext v
  · rfl
  · rename_i w
    simp only [ofGraph_pc, smul_pc]
    exact if_congr (smul_adj σ G v w) rfl rfl

theorem ofGraph_injective (c : Fin N → ℕ) {G H : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : ofGraph G c = ofGraph H c) : G = H := by
  ext v w
  have := congrArg (fun X => X.pc v w) h
  simp only [ofGraph_pc] at this
  by_cases hG : G.Adj v w <;> by_cases hH : H.Adj v w <;> simp_all

/-- A binary relation: all vertex colours `0` and all pair colours in `{0, 1}`. -/
def IsRelation (X : Coloured N) : Prop := (∀ v, X.vc v = 0) ∧ ∀ v w, X.pc v w ≤ 1

theorem isRelation_ofGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (ofGraph G fun _ => 0).IsRelation :=
  ⟨fun _ => rfl, fun v w => by simp only [ofGraph_pc]; split_ifs <;> omega⟩

/-- All colours are below `K`. -/
def Bounded (K : ℕ) (X : Coloured N) : Prop := (∀ v, X.vc v < K) ∧ ∀ v w, X.pc v w < K

theorem bounded_smul_iff (K : ℕ) (σ : Equiv.Perm (Fin N)) (X : Coloured N) :
    (σ • X).Bounded K ↔ X.Bounded K := by
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨fun v => by simpa using hv (σ v), fun v w => by simpa using hp (σ v) (σ w)⟩
  · rintro ⟨hv, hp⟩
    exact ⟨fun v => hv _, fun v w => hp _ _⟩

/-- The local instance on the vertices `ι 0, …, ι (u - 1)` of a structure on `Fin n`. -/
def restrict (X : Coloured n) (ι : Fin u → Fin n) : Coloured u :=
  ⟨fun a => X.vc (ι a), fun a b => X.pc (ι a) (ι b)⟩

/-- Another enumeration of the same local vertices relabels the local instance. -/
theorem restrict_comp_perm (X : Coloured n) (ι : Fin u → Fin n) (τ : Equiv.Perm (Fin u)) :
    X.restrict (fun a => ι (τ a)) = τ⁻¹ • X.restrict ι := rfl

/-- A global relabelling carried along the enumeration leaves the local instance unchanged. -/
theorem restrict_smul (X : Coloured n) (ι : Fin u → Fin n) (σ : Equiv.Perm (Fin n)) :
    (σ • X).restrict (fun a => σ (ι a)) = X.restrict ι := by
  ext <;> simp [restrict]

end Coloured

end GraphLinear
