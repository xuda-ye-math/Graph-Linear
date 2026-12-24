import GraphLinear.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Relabelling graphs by permutations

Permutations of the vertex type act on simple graphs: `σ • G` has the edge `{σ a, σ b}` for every
edge `{a, b}` of `G`. Products act on the left, `(σ * τ) • G = σ • τ • G`. A permutation `σ` is an
isomorphism from `G` to `H` in the sense of model def::input exactly when `σ • G = H`; the
product `π_G π_H⁻¹` of model def::input, which applies the left factor first, is
`π_G.trans π_H.symm = π_H⁻¹ * π_G`.

The action is Mathlib's `Equiv.simpleGraph`, equivalently the pushforward `SimpleGraph.map`
along `σ`, and `Nonempty (G ≃g H)` holds exactly when some permutation carries `G` to `H`.
-/

namespace GraphLinear

variable {V : Type*}

/-- Permutations of `V` act on simple graphs on `V` by relabelling: `σ • G` has the edge
`{σ a, σ b}` for every edge `{a, b}` of `G`. -/
instance instMulActionPermSimpleGraph : MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul σ G := σ.simpleGraph G
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is Mathlib's relabelling `Equiv.simpleGraph`. -/
theorem smul_eq_simpleGraph (σ : Equiv.Perm V) (G : SimpleGraph V) :
    σ • G = σ.simpleGraph G := rfl

theorem smul_adj (σ : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (σ • G).Adj a b ↔ G.Adj (σ⁻¹ a) (σ⁻¹ b) := Iff.rfl

@[simp] theorem smul_adj_apply (σ : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (σ • G).Adj (σ a) (σ b) ↔ G.Adj a b := by
  simp [smul_adj]

/-- Adjacency in a relabelled graph is decidable when it is decidable in the graph. -/
instance decidableRelSmulAdj (σ : Equiv.Perm V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (σ • G).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (σ⁻¹ a) (σ⁻¹ b)))

/-- `σ` is an isomorphism from `G` to `H` in the sense of model def::input exactly when the
relabelled graph `σ • G` is `H`. -/
theorem smul_eq_iff_adj (σ : Equiv.Perm V) (G H : SimpleGraph V) :
    σ • G = H ↔ ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j) := by
  constructor
  · rintro rfl i j
    exact (smul_adj_apply σ G i j).symm
  · intro h
    ext a b
    rw [smul_adj, h (σ⁻¹ a) (σ⁻¹ b)]
    simp

/-- The relabelled graph is the pushforward of `G` along `σ`. -/
theorem smul_eq_map (σ : Equiv.Perm V) (G : SimpleGraph V) :
    σ • G = G.map σ.toEmbedding := by
  ext a b
  rw [smul_adj, SimpleGraph.map_adj]
  constructor
  · intro h
    exact ⟨σ⁻¹ a, σ⁻¹ b, h, by simp, by simp⟩
  · rintro ⟨a', b', h, rfl, rfl⟩
    simpa using h

/-- The permutation `σ` as an isomorphism from `G` onto `σ • G`. -/
def smulIso (σ : Equiv.Perm V) (G : SimpleGraph V) : G ≃g σ • G where
  toEquiv := σ
  map_rel_iff' := smul_adj_apply σ G _ _

@[simp] theorem smulIso_apply (σ : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    smulIso σ G v = σ v := rfl

/-- The underlying permutation of an isomorphism carries its source to its target. -/
theorem _root_.SimpleGraph.Iso.toEquiv_smul {G H : SimpleGraph V} (φ : G ≃g H) :
    φ.toEquiv • G = H :=
  (smul_eq_iff_adj _ G H).2 fun _ _ => φ.map_adj_iff.symm

/-- The isomorphism with underlying permutation `σ` when `σ • G = H`. -/
def isoOfSmulEq {σ : Equiv.Perm V} {G H : SimpleGraph V} (h : σ • G = H) : G ≃g H where
  toEquiv := σ
  map_rel_iff' := ((smul_eq_iff_adj σ G H).1 h _ _).symm

@[simp] theorem isoOfSmulEq_apply {σ : Equiv.Perm V} {G H : SimpleGraph V} (h : σ • G = H)
    (v : V) : isoOfSmulEq h v = σ v := rfl

/-- The relation `σ • G = H` is Mathlib's notion of isomorphism with underlying map `σ`. -/
theorem nonempty_iso_iff (G H : SimpleGraph V) :
    Nonempty (G ≃g H) ↔ ∃ σ : Equiv.Perm V, σ • G = H :=
  ⟨fun ⟨φ⟩ => ⟨φ.toEquiv, φ.toEquiv_smul⟩, fun ⟨_, h⟩ => ⟨isoOfSmulEq h⟩⟩

/-- Relabelling commutes with the complement. -/
theorem smul_compl (σ : Equiv.Perm V) (G : SimpleGraph V) : σ • Gᶜ = (σ • G)ᶜ := by
  ext a b
  simp [smul_adj, SimpleGraph.compl_adj]

end GraphLinear
