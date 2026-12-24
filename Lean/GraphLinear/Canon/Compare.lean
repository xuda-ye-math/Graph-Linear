import GraphLinear.Canon.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Comparing canonical copies

The logic of model lem::exact_comparison. Equal labelled graphs `π_G • G = π_H • H` give the
isomorphism `σ = π_G π_H⁻¹` (left factor first, `σ i = π_H⁻¹ (π_G i)`), whatever rule produced
the two numberings. Isomorphic inputs give equal invariant tests and, for a canonical rule, equal
labelled graphs. So the comparison that rejects on a differing test and otherwise compares the
canonical copies decides isomorphism and returns a witness. The same holds for relations
(procedures with ties) and for rules computed on presentations of the inputs.
-/

namespace GraphLinear.Compare

variable {n : ℕ}

/-- The witness `σ = π_G π_H⁻¹` (left factor first): `σ i = π_H⁻¹ (π_G i)`. -/
def witness (πG πH : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := πG.trans πH.symm

theorem witness_apply (πG πH : Equiv.Perm (Fin n)) (i : Fin n) :
    witness πG πH i = πH.symm (πG i) := rfl

theorem witness_eq_mul (πG πH : Equiv.Perm (Fin n)) : witness πG πH = πH⁻¹ * πG := rfl

/-- Equal labelled graphs give the isomorphism `σ = π_G π_H⁻¹`, whatever rule produced the two
numberings. -/
theorem witness_smul {πG πH : Equiv.Perm (Fin n)} {G H : Graph n} (h : πG • G = πH • H) :
    witness πG πH • G = H := by
  rw [witness_eq_mul, mul_smul, h, inv_smul_smul]

theorem witness_adj {πG πH : Equiv.Perm (Fin n)} {G H : Graph n} (h : πG • G = πH • H)
    (i j : Fin n) : G.Adj i j ↔ H.Adj (witness πG πH i) (witness πG πH j) :=
  (smul_eq_iff_adj _ G H).1 (witness_smul h) i j

/-- Isomorphic inputs give equal canonical copies. -/
theorem canon_eq_of_iso {c : Graph n → Equiv.Perm (Fin n)} (hc : IsCanonical c)
    {σ : Equiv.Perm (Fin n)} {G H : Graph n} (h : σ • G = H) : c G • G = c H • H :=
  (hc.smul_eq_smul_iff G H).2 ⟨σ, h⟩

/-- Isomorphic inputs give equal invariant tests. -/
theorem test_eq_of_iso {γ : Type*} {t : Graph n → γ} (ht : IsInvariant n t)
    {σ : Equiv.Perm (Fin n)} {G H : Graph n} (h : σ • G = H) : t G = t H := by
  rw [← h, ht]

/-- The number of edges, the first test of the comparison. -/
noncomputable def edgeCount (G : Graph n) : ℕ := G.edgeSet.ncard

theorem edgeCount_eq_card_edgeFinset (G : Graph n) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := by
  rw [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

theorem isInvariant_edgeCount : IsInvariant n (edgeCount (n := n)) := by
  intro σ G
  rw [edgeCount, edgeCount, smul_eq_map, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ σ.toEmbedding.sym2Map.injective]

/-- The decision of the comparison at the mathematical level: reject on a differing test, else
compare the canonical copies and return the witness. -/
noncomputable def compareSpec {γ : Type*} (t : Graph n → γ) (c : Graph n → Equiv.Perm (Fin n))
    (G H : Graph n) : Option (Equiv.Perm (Fin n)) := by
  classical
  exact if t G = t H ∧ c G • G = c H • H then some (witness (c G) (c H)) else none

theorem compareSpec_eq_some {γ : Type*} {t : Graph n → γ} {c : Graph n → Equiv.Perm (Fin n)}
    {G H : Graph n} {σ : Equiv.Perm (Fin n)} (h : compareSpec t c G H = some σ) : σ • G = H := by
  unfold compareSpec at h
  split_ifs at h with hcond
  obtain rfl := Option.some_inj.1 h
  exact witness_smul hcond.2

theorem compareSpec_eq_none_iff {γ : Type*} {t : Graph n → γ}
    {c : Graph n → Equiv.Perm (Fin n)} (hc : IsCanonical c) (ht : IsInvariant n t)
    (G H : Graph n) : compareSpec t c G H = none ↔ ¬ ∃ σ : Equiv.Perm (Fin n), σ • G = H := by
  unfold compareSpec
  split_ifs with hcond
  · simp only [false_iff, not_not]
    exact ⟨witness _ _, witness_smul hcond.2⟩
  · simp only [true_iff]
    rintro ⟨σ, hσ⟩
    exact hcond ⟨test_eq_of_iso ht hσ, canon_eq_of_iso hc hσ⟩

/-- The relation form used by the algorithm (ties and coset representatives allowed): any
admissible outputs on isomorphic inputs give equal labelled graphs, and equal labelled graphs
give the witness. -/
theorem exact_comparison_rel {R : Graph n → Equiv.Perm (Fin n) → Prop} (hR : IsCanonicalRel R)
    {G H : Graph n} {πG πH : Equiv.Perm (Fin n)} (hG : R G πG) (hH : R H πH) :
    (∃ σ : Equiv.Perm (Fin n), σ • G = H) ↔ πG • G = πH • H := by
  constructor
  · rintro ⟨σ, h⟩
    exact (hR.smul_eq_of_iso hG hH h).symm
  · intro h
    exact ⟨witness πG πH, witness_smul h⟩

/-- The comparison at the level of presentations: for a canonical rule `c` and an invariant
test `t` computed on presentations, the presented graphs are isomorphic exactly when the tests
and the labelled graphs agree, and then the witness is an isomorphism. -/
theorem exact_comparison_pres {P γ : Type*} {obj : P → Graph n} {c : P → Equiv.Perm (Fin n)}
    (hc : IsCanonicalOnPresentations obj c) {t : P → γ} (ht : IsInvariantOn (N := n) obj t)
    (p q : P) :
    ((∃ σ : Equiv.Perm (Fin n), σ • obj p = obj q) ↔ t p = t q ∧ c p • obj p = c q • obj q) ∧
      (c p • obj p = c q • obj q → witness (c p) (c q) • obj p = obj q) := by
  refine ⟨⟨fun ⟨σ, h⟩ => ⟨ht σ p q h, ?_⟩, fun h => ⟨_, witness_smul h.2⟩⟩, witness_smul⟩
  exact (hc.smul_eq_of_iso ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩ h).symm

end GraphLinear.Compare
