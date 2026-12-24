import GraphLinear.Pairing.Config

/-!
# The fibres of the graph of a simple pairing

The step of `pairing lem::simple` that compares the uniform pairing with the uniform realization:
every realization `H` of a degree sequence `d` is the graph of exactly `∏_v d_v!` simple
pairings (`card_toGraph_eq`). A labelling `β` of the half-edges at each vertex `v` by the
neighbours of `v` in `H` (a bijection `Fin (d v) ≃ N_H(v)`) identifies the half-edges with the
darts of `H` (`labelDartEquiv`); reversing the darts gives a simple pairing with graph `H`
(`ofLabels`). Conversely the partners of the half-edges of a simple pairing label them
(`partnerLabels`), and the two constructions are inverse.
-/

namespace GraphLinear.Pairing

open Finset

variable {V : Type*} {d : V → ℕ}

section Labels

variable (H : SimpleGraph V)

/-- A labelling of the half-edges at each vertex `v` by the neighbours of `v` in `H` identifies
the half-edges with the darts of `H`: the half-edge `(v, i)` goes to the dart from `v` to its
label. -/
def labelDartEquiv (β : ∀ v, Fin (d v) ≃ H.neighborSet v) : Half d ≃ H.Dart where
  toFun x := ⟨(x.1, (β x.1 x.2 : V)), (β x.1 x.2).2⟩
  invFun e := ⟨e.fst, (β e.fst).symm ⟨e.snd, e.adj⟩⟩
  left_inv x := by
    obtain ⟨v, i⟩ := x
    show (⟨v, (β v).symm (β v i)⟩ : Half d) = ⟨v, i⟩
    rw [Equiv.symm_apply_apply]
  right_inv e := SimpleGraph.Dart.ext _ _ (by simp)

/-- The pairing of a labelling `β`: the half-edge at `v` with label `w` is paired with the
half-edge at `w` with label `v` (the reversal of the darts of `H`). -/
def ofLabels (β : ∀ v, Fin (d v) ≃ H.neighborSet v) : Pairing (Half d) :=
  ⟨{ toFun := fun x => (labelDartEquiv H β).symm (labelDartEquiv H β x).symm
     invFun := fun x => (labelDartEquiv H β).symm (labelDartEquiv H β x).symm
     left_inv := fun x => by simp
     right_inv := fun x => by simp },
    fun x => ⟨by simp, fun h => SimpleGraph.Dart.symm_ne (labelDartEquiv H β x) (by
      rw [← Equiv.apply_symm_apply (labelDartEquiv H β) (labelDartEquiv H β x).symm]
      exact congrArg (labelDartEquiv H β) h)⟩⟩

/-- The partner of a half-edge in the pairing of a labelling lies at its label. -/
theorem ofLabels_fst (β : ∀ v, Fin (d v) ≃ H.neighborSet v) (x : Half d) :
    ((ofLabels H β).1 x).1 = β x.1 x.2 := rfl

/-- The pairing of a labelling is simple. -/
theorem isSimple_ofLabels (β : ∀ v, Fin (d v) ≃ H.neighborSet v) : IsSimple (ofLabels H β) := by
  refine ⟨fun x => (H.ne_of_adj (β x.1 x.2).2).symm, fun x y hxy hv => ?_⟩
  obtain ⟨v, i⟩ := x
  obtain ⟨w, j⟩ := y
  obtain rfl : v = w := hv
  rw [ofLabels_fst, ofLabels_fst]
  intro h
  have hij : i = j := (β v).injective (Subtype.ext h)
  exact hxy (by rw [hij])

/-- The graph of the pairing of a labelling of `H` is `H`. -/
theorem toGraph_ofLabels (β : ∀ v, Fin (d v) ≃ H.neighborSet v) : toGraph (ofLabels H β) = H := by
  ext u w
  rw [toGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨⟨v, i⟩, rfl, rfl⟩ | ⟨⟨v, i⟩, rfl, rfl⟩⟩
    · exact (β v i).2
    · exact H.adj_symm (β v i).2
  · intro h
    refine ⟨H.ne_of_adj h, Or.inl ⟨⟨u, (β u).symm ⟨w, h⟩⟩, rfl, ?_⟩⟩
    rw [ofLabels_fst]
    simp

/-- Distinct labellings give distinct pairings. -/
theorem ofLabels_injective : Function.Injective (ofLabels (d := d) H) := by
  intro β β' h
  funext v
  refine Equiv.ext fun i => Subtype.ext ?_
  exact congrArg (fun σ : Pairing (Half d) => (σ.1 ⟨v, i⟩).1) h

/-- In a pairing without loops, every half-edge is paired with a half-edge at a neighbour of its
vertex in the graph of the pairing. -/
theorem adj_toGraph {σ : Pairing (Half d)} (hσ : ∀ x, (σ.1 x).1 ≠ x.1) (x : Half d) :
    (toGraph σ).Adj x.1 (σ.1 x).1 :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hσ x h.symm, Or.inl ⟨x, rfl, rfl⟩⟩

end Labels

section Partners

variable [Fintype V] [DecidableEq V]

/-- The labelling of a simple pairing: the half-edge `(v, i)` is labelled by the vertex of its
partner, a neighbour of `v` in the graph of the pairing. -/
noncomputable def partnerLabels {σ : Pairing (Half d)} (hσ : IsSimple σ) (v : V) :
    Fin (d v) ≃ (toGraph σ).neighborSet v :=
  Equiv.ofBijective (fun i => ⟨(σ.1 ⟨v, i⟩).1, adj_toGraph hσ.1 ⟨v, i⟩⟩) <| by
    refine Function.Injective.bijective_of_nat_card_le (fun i j hij => ?_) ?_
    · by_contra hne
      refine hσ.2 ⟨v, i⟩ ⟨v, j⟩ (fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)) rfl ?_
      exact congrArg Subtype.val hij
    · rw [Nat.card_coe_set_eq, mem_realizations.mp (toGraph_mem_realizations hσ) v,
        Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A simple pairing is the pairing of its labelling. -/
theorem ofLabels_partnerLabels {σ : Pairing (Half d)} (hσ : IsSimple σ) :
    ofLabels (toGraph σ) (partnerLabels hσ) = σ := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  show (labelDartEquiv _ (partnerLabels hσ)).symm
    (labelDartEquiv _ (partnerLabels hσ) x).symm = σ.1 x
  rw [Equiv.symm_apply_eq]
  refine SimpleGraph.Dart.ext _ _ (Prod.ext rfl ?_)
  show x.1 = (σ.1 (σ.1 x)).1
  rw [(σ.2 x).1]

end Partners

open scoped Classical in
/-- `pairing lem::simple`, the fibres: every realization `H` of `d` is the graph of exactly
`∏_v d_v!` simple pairings, one for each family of bijections between the half-edges at `v` and
the neighbours of `v` in `H`. -/
theorem card_toGraph_eq {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) (H : SimpleGraph V) :
    H ∈ realizations d →
      #(univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ toGraph σ = H) =
        ∏ v, (d v).factorial := by
  intro hH
  have himg : (univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ toGraph σ = H) =
      univ.image (ofLabels H) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hσ, rfl⟩
      exact ⟨partnerLabels hσ, ofLabels_partnerLabels hσ⟩
    · rintro ⟨β, rfl⟩
      exact ⟨isSimple_ofLabels H β, toGraph_ofLabels H β⟩
  rw [himg, card_image_of_injective _ (ofLabels_injective H), card_univ, Fintype.card_pi]
  refine prod_congr rfl fun v _ => ?_
  have hc : Fintype.card (H.neighborSet v) = d v := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mem_realizations.mp hH v]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])),
    Fintype.card_fin]

end GraphLinear.Pairing
