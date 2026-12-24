import GraphLinear.HEGraph.Suppress
import GraphLinear.Pairing.Uniform

/-!
# The configuration model

The configuration (pairing) model on a degree sequence `d : V → ℕ`: the half-edges
`Half d = Σ v, Fin (d v)` (`d v` distinct half-edges at each vertex `v`), the pairings (perfect
matchings) of the half-edges as the fixed-point-free involutions, and the uniform pairing law as
counting (`pairProb`). The multigraph of a pairing is the half-edge multigraph `configHE σ`
(vertex of a half-edge = first coordinate, opposite = partner), and its kernel is the
suppression of its vertices of degree two, the same construction as the kernel of a graph.

A pairing is simple when it has no loop and no two edges with the same ends; its graph `toGraph σ`
then realizes `d`, and its multigraph is isomorphic to the dart multigraph of its graph by the
identity on vertices (`nonempty_iso_ofGraph`). Defects are counted with weights: two per loop (its
two half-edges) and four per unordered pair of parallel nonloop edges (the ordered pairs of
distinct half-edges at a common vertex whose partners lie at a common other vertex).
-/

namespace GraphLinear

open Finset HEGraph

section Config

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The half-edges of the configuration model on the degree sequence `d`: `d v` distinct
half-edges at each vertex `v`. -/
abbrev Half (d : V → ℕ) := Σ v : V, Fin (d v)

/-- The pairings (perfect matchings) of a finite type: the fixed-point-free involutions. -/
abbrev Pairing (α : Type*) := {σ : Equiv.Perm α // ∀ x, σ (σ x) = x ∧ σ x ≠ x}

open scoped Classical in
/-- The probability of an event under the uniform pairing (zero if there is no pairing). -/
noncomputable def pairProb {α : Type*} [Fintype α] [DecidableEq α] (E : Pairing α → Prop) : ℝ :=
  (#(univ.filter E) : ℝ) / Fintype.card (Pairing α)

namespace Pairing

variable {d : V → ℕ}

/-- The multigraph of a pairing as a half-edge multigraph: the vertex of a half-edge is its first
coordinate, the opposite half-edge is its partner. -/
def configHE (σ : Pairing (Half d)) : HEGraph V (Half d) where
  vtx := Sigma.fst
  opp := σ.1
  opp_opp x := (σ.2 x).1
  opp_ne x := (σ.2 x).2

/-- The degree of a vertex in the multigraph of a pairing is its prescribed degree. -/
theorem configHE_degree (σ : Pairing (Half d)) (v : V) : (configHE σ).degree v = d v := by
  show #(univ.filter fun x : Half d => x.1 = v) = d v
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype v), Fintype.card_fin]

/-- The kernel of a pairing (`pairing lem::cycles`): the suppression of the vertices of degree
zero or two of its multigraph, the construction of the kernel of a graph
(`GraphLinear.Kernel.kernel`). -/
noncomputable abbrev pairKernel (σ : Pairing (Half d)) := (configHE σ).suppress

/-- A pairing is simple when it has no loop and no two edges with the same two ends. -/
def IsSimple (σ : Pairing (Half d)) : Prop :=
  (∀ x, (σ.1 x).1 ≠ x.1) ∧ ∀ x y : Half d, x ≠ y → x.1 = y.1 → (σ.1 x).1 ≠ (σ.1 y).1

instance (σ : Pairing (Half d)) : Decidable (IsSimple σ) := by
  unfold IsSimple
  infer_instance

/-- The simple graph of a pairing: `u ~ v` when `u ≠ v` and some half-edge at `u` is paired with
a half-edge at `v`. -/
def toGraph (σ : Pairing (Half d)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ x : Half d, x.1 = u ∧ (σ.1 x).1 = v

/-- The half-edges on loops (two per loop). -/
def loopHalves (σ : Pairing (Half d)) : Finset (Half d) := univ.filter fun x => (σ.1 x).1 = x.1

/-- The ordered pairs of distinct half-edges at a common vertex whose partners lie at a common
other vertex (four per unordered pair of parallel nonloop edges). -/
def parallelPairs (σ : Pairing (Half d)) : Finset (Half d × Half d) :=
  univ.filter fun xy => xy.1 ≠ xy.2 ∧ xy.1.1 = xy.2.1 ∧ (σ.1 xy.1).1 = (σ.1 xy.2).1 ∧
    (σ.1 xy.1).1 ≠ xy.1.1

/-- The weighted number of defects: two per loop, four per pair of parallel nonloop edges. -/
def defects (σ : Pairing (Half d)) : ℕ := #(loopHalves σ) + #(parallelPairs σ)

/-- A pairing is simple exactly when it has no defect. -/
theorem isSimple_iff_defects_eq_zero (σ : Pairing (Half d)) : IsSimple σ ↔ defects σ = 0 := by
  unfold IsSimple defects loopHalves parallelPairs
  rw [Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff, filter_eq_empty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x _ => h1 x, fun xy _ hxy => h2 xy.1 xy.2 hxy.1 hxy.2.1 hxy.2.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => h1 (mem_univ x), fun x y hxy hv hw => ?_⟩
    by_cases hl : (σ.1 x).1 = x.1
    · exact h1 (mem_univ x) hl
    · exact h2 (mem_univ (x, y)) ⟨hxy, hv, hw, hl⟩

/-- The graph of a simple pairing realizes `d`. -/
theorem toGraph_mem_realizations {σ : Pairing (Half d)} (hσ : IsSimple σ) :
    toGraph σ ∈ realizations d := by
  refine mem_realizations.mpr fun v => ?_
  have hset : (toGraph σ).neighborSet v = (fun x : Half d => (σ.1 x).1) '' {x | x.1 = v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, toGraph, SimpleGraph.fromRel_adj, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, ⟨x, hx, hxw⟩ | ⟨y, hy, hyv⟩⟩
      · exact ⟨x, hx, hxw⟩
      · exact ⟨σ.1 y, hyv, by rw [(σ.2 y).1]; exact hy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hσ.1 x (h.symm.trans hx.symm), Or.inl ⟨x, hx, rfl⟩⟩
  have hinj : Set.InjOn (fun x : Half d => (σ.1 x).1) {x | x.1 = v} := by
    intro x hx y hy hxy
    by_contra hne
    exact hσ.2 x y hne (hx.trans hy.symm) hxy
  rw [hset, hinj.ncard_image, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  exact configHE_degree σ v

omit [Fintype V] in
/-- The multigraph of a simple pairing is isomorphic to the dart multigraph of its graph, by the
identity on vertices. -/
theorem nonempty_iso_ofGraph {σ : Pairing (Half d)} (hσ : IsSimple σ) :
    Nonempty ((configHE σ).Iso (ofGraph (toGraph σ))) := by
  have hadj : ∀ x : Half d, (toGraph σ).Adj x.1 (σ.1 x).1 := fun x =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hσ.1 x h.symm, Or.inl ⟨x, rfl, rfl⟩⟩
  let f : Half d → (toGraph σ).Dart := fun x => ⟨(x.1, (σ.1 x).1), hadj x⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun e => ?_⟩
    · have h1 : x.1 = y.1 := congrArg (fun e : (toGraph σ).Dart => e.toProd.1) hxy
      have h2 : (σ.1 x).1 = (σ.1 y).1 := congrArg (fun e : (toGraph σ).Dart => e.toProd.2) hxy
      by_contra hne
      exact hσ.2 x y hne h1 h2
    · obtain ⟨⟨u, w⟩, he⟩ := e
      obtain ⟨-, ⟨x, hx, hxw⟩ | ⟨y, hy, hyu⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).mp he
      · exact ⟨x, SimpleGraph.Dart.ext _ _ (Prod.ext hx hxw)⟩
      · refine ⟨σ.1 y, SimpleGraph.Dart.ext _ _ (Prod.ext hyu ?_)⟩
        show (σ.1 (σ.1 y)).1 = w
        rw [(σ.2 y).1]
        exact hy
  exact ⟨{ vmap := Equiv.refl V
           hmap := Equiv.ofBijective f hf
           vtx_hmap := fun x => rfl
           opp_hmap := fun x => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by
             show x.1 = (σ.1 (σ.1 x)).1
             rw [(σ.2 x).1])) }⟩

/-- The number `h` of half-edges at vertices of degree other than two (the half-edges that
survive the suppression). -/
def keptMass (d : V → ℕ) : ℕ := #(univ.filter fun x : Half d => d x.1 ≠ 2)

/-- Conjugation of a pairing by a permutation of the half-edges. -/
def conj {α : Type*} (τ : Equiv.Perm α) (σ : Pairing α) : Pairing α :=
  ⟨τ * σ.1 * τ⁻¹, fun x => by
    refine ⟨by simp [Equiv.Perm.mul_apply, (σ.2 _).1], fun h => (σ.2 (τ⁻¹ x)).2 ?_⟩
    have := congrArg (fun y => τ⁻¹ y) h
    simpa [Equiv.Perm.mul_apply] using this⟩

end Pairing

end Config

end GraphLinear
