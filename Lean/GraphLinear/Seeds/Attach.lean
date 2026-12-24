import GraphLinear.Seeds.Events
import GraphLinear.Seeds.Exposure

/-!
# Transfers through the exposure (`seeds def::exposure`)

A completion `attach r f` of revealed data has the core graph of `r`, so its kernel is the kernel
of `r` up to the identity on vertices and darts (`kernel_congr`), and the leaf count of a core
vertex is the number of vertices attached to it (leaf identification). Hence acceptance of the
kernel procedure, the number of candidates, the distinctness of the marked types and the bits at
distance `R` of a completion are those of the FIXED kernel of `r` with the attachment counts in
place of the leaf counts.
-/

namespace GraphLinear.Seeds

open Finset Scales Decomp Kernel HEGraph
open scoped Classical

variable {n : ℕ}

/-- `seeds lem::occupancy`, leaf identification: in a completion the leaf count of a core vertex
is the number of vertices of `I` attached to it (a neighbour of a core vertex outside `I` has
another neighbour, in the core or outside it). -/
theorem leafCount_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) {v : Fin n} (hv : v ∈ core r) :
    leafCount (attach r f) v = countsOf f v := by
  have hdeg2 : ∀ {w a b : Fin n}, a ≠ b → (attach r f).Adj w a → (attach r f).Adj w b →
      2 ≤ (attach r f).degree w := by
    intro w a b hab ha hb
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({a, b} : Finset (Fin n)) ⊆ (attach r f).neighborFinset w := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb
    exact (card_pair hab).symm.le.trans (card_le_card hsub)
  unfold leafCount countsOf
  congr 1
  ext w
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_univ, true_and]
  constructor
  · rintro ⟨hadj, hdeg⟩
    rcases hadj with h | ⟨_, h | h⟩
    · exfalso
      by_cases hwc : w ∈ core r
      · have h2 := two_le_coreDeg (attach r f) (show w ∈ core (attach r f) by
          rw [core_attach hr hf]; exact hwc)
        have h3 := coreDeg_le_degree (attach r f) w
        omega
      · have hwI : w ∉ isoSet r := fun hwI => not_adj_of_isRevealed hr hwI hv h.symm
        rw [mem_isoSet] at hwI
        push Not at hwI
        obtain ⟨u, hu, hwu⟩ := hwI hwc
        have hne : u ≠ v := fun e => hu (e ▸ hv)
        have := hdeg2 hne (Or.inl hwu) (Or.inl h.symm)
        omega
    · exact absurd hv (mem_isoSet.mp (mem_isoSet_of_eq_some hf h)).1
    · exact h
  · intro h
    have hwI := mem_isoSet_of_eq_some hf h
    have hvw : v ≠ w := fun e => (mem_isoSet.mp hwI).1 (e ▸ hv)
    refine ⟨Or.inr ⟨hvw, Or.inr h⟩, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
    refine ⟨v, ?_⟩
    ext x
    rw [SimpleGraph.mem_neighborFinset, mem_singleton]
    constructor
    · rintro (hx | ⟨_, hx | hx⟩)
      · exfalso
        by_cases hxc : x ∈ core r
        · exact not_adj_of_isRevealed hr hwI hxc hx
        · exact (mem_isoSet.mp hwI).2 x hxc hx
      · rw [h] at hx
        exact (Option.some_injective _ hx).symm
      · exact absurd (mem_core_of_eq_some hf hx) (mem_isoSet.mp hwI).1
    · rintro rfl
      exact Or.inr ⟨hvw.symm, Or.inl h⟩

/-- The exposure statement for acceptance (`seeds def::exposure`): acceptance of a completion is
acceptance on the FIXED kernel of `r` with the attachment counts as leaf counts. Proved from
`acceptsWithOf_suppress_congr`, `coreGraph_attach` and `leafCount_attach`. -/
theorem kernelAcceptsWith_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) (ℓ' : ℕ) (nm : Fin n → ℕ) :
    KernelAcceptsWith (attach r f) ℓ' (fun x => nm x.1) ↔
      (kernel r).AcceptsWithOf (fun x => countsOf f x.1) n ℓ' (fun x => nm x.1) := by
  have h := acceptsWithOf_suppress_congr (coreGraph_attach hr hf)
    (d₁ := leafCount (attach r f)) (d₂ := countsOf f) (fun v hv => leafCount_attach hr hf
      (by rw [← core_attach hr hf]
          exact kVert_mem_core (attach r f) ⟨v, hv⟩)) n ℓ' nm
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  unfold KernelAcceptsWith
  rw [hn]
  exact h

/-- The kernel of a completion is the kernel of `r`, by an isomorphism that is the identity on
the underlying vertices and keeps the leaf counts as attachment counts. -/
theorem exists_kernelIso_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) :
    ∃ φ : (kernel (attach r f)).Iso (kernel r), ∀ x, (φ.vmap x).1 = x.1 ∧
      countsOf f (φ.vmap x).1 = kLeafCount (attach r f) x := by
  obtain ⟨φ, hφ, -⟩ := kernel_congr (attach r f) (H := coreGraph r) (coreGraph_attach hr hf)
  refine ⟨φ, fun x => ⟨hφ x, ?_⟩⟩
  rw [hφ x, kLeafCount, leafCount_attach hr hf]
  rw [← core_attach hr hf]
  exact kVert_mem_core (attach r f) x

/-- `seeds lem::first`, step 2 (transfer through the exposure): the number of candidates of a
completion is the number of kernel vertices of `r` with at least `s` attached vertices. -/
theorem numCandidates_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) (ℓ' : ℕ) :
    numCandidates (attach r f) ℓ' =
      #(univ.filter fun x : KVert r => bitsOf (leafThreshold ℓ') (countsOf f) x.1 = true) := by
  obtain ⟨φ, hφ⟩ := exists_kernelIso_attach hr hf
  have h := φ.card_candidatesOf ℓ' (d1' := fun x => countsOf f x.1) fun x => (hφ x).2
  unfold numCandidates candidates
  rw [← h]
  simp [candidatesOf, bitsOf]

/-- `seeds lem::distinct`, step 4 (transfer through the exposure): the kernel of a completion is
the kernel of `r` (identity on vertices, `kernel_congr`), with marks `countsOf f ≥ 1`. -/
theorem typesDistinct_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) (a b' : ℕ) :
    TypesDistinct (kernel (attach r f)) (mark (attach r f)) a b' ↔
      TypesDistinct (kernel r) (fun x => bitsOf 1 (countsOf f) x.1) a b' := by
  obtain ⟨φ, hφ⟩ := exists_kernelIso_attach hr hf
  refine (φ.typesDistinct_iff (fun x => ?_) a b').symm
  rw [mark, markOf_eq_bitsOf]
  unfold bitsOf
  rw [(hφ x).2]

/-- `seeds lem::reach`, step 3 (transfer through the exposure). -/
theorem reachBits_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) (t R : ℕ) :
    ReachBits (kernel (attach r f)) (fun x => bitsOf t (kLeafCount (attach r f)) x) R ↔
      ReachBits (kernel r) (fun x => bitsOf t (countsOf f) x.1) R := by
  obtain ⟨φ, hφ⟩ := exists_kernelIso_attach hr hf
  refine (φ.reachBits_iff (fun x => ?_) R).symm
  simp only [bitsOf, (hφ x).2]

end GraphLinear.Seeds
