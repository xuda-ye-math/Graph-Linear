import GraphLinear.HEGraph.SuppressIso
import GraphLinear.Pairing.Cycles
import GraphLinear.Pairing.Simple

/-!
# Disjoint short cycles in the kernel of a uniform realization

The first step of `pairing prop::balls`: for a degree sequence `d` with all degrees at most
`L ≥ 3` and sum `M > 3 L⁴`, the kernel of a uniform realization of `d` has `t` disjoint cycles of
length at most `q` with probability at most `(q (3L)^q)^t / t! · 2 (6L² + 1) M^(12 L²)`. By the
uniformity of `pairing lem::simple`, the count over realizations is `1/∏ d_v!` of the count over
simple pairings, whose kernels are the kernels of their graphs (`nonempty_iso_kernelOf_toGraph`);
that count is at most the count over all pairings, bounded by `pairing lem::cycles`, and all
pairings are at most `simpleCost L M` times the simple ones.
-/

namespace GraphLinear

open Finset HEGraph Kernel Decomp

/-- The kernel of a simple graph `H`, read as a core graph: the suppression of the vertices of
degree zero or two of its dart multigraph. The kernel of `G` is `kernelOf (coreGraph G)`. -/
noncomputable def kernelOf {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] := (ofGraph H).suppress

namespace Pairing

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The kernel of `G` is the kernel of its core graph, by definition. -/
theorem kernel_eq_kernelOf (G : SimpleGraph V) [DecidableRel G.Adj] :
    kernel G = kernelOf (coreGraph G) := rfl

/-- Kernels of equal graphs are isomorphic, whatever the decidability instances. -/
theorem nonempty_iso_kernelOf {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] (h : H₁ = H₂) : Nonempty ((kernelOf H₁).Iso (kernelOf H₂)) :=
  ⟨(suppress_ofGraph_congr h).choose⟩

/-- The kernel of a simple pairing is isomorphic to the kernel of its graph
(`nonempty_iso_ofGraph` and `suppress_iso`). -/
theorem nonempty_iso_kernelOf_toGraph {d : V → ℕ} {σ : Pairing (Half d)} (hσ : IsSimple σ)
    [DecidableRel (toGraph σ).Adj] : Nonempty ((pairKernel σ).Iso (kernelOf (toGraph σ))) := by
  obtain ⟨φ⟩ := nonempty_iso_ofGraph hσ
  obtain ⟨ψ, -, -⟩ := suppress_iso φ
  exact ⟨ψ⟩

/-- Degrees in the kernel of `H` are degrees in `H`, so its maximum degree is at most any bound
on the degrees of `H`. -/
theorem maxDegree_kernelOf_le {H : SimpleGraph V} [DecidableRel H.Adj] {L : ℕ}
    (h : ∀ v, H.degree v ≤ L) : (kernelOf H).maxDegree ≤ L :=
  maxDegree_le _ fun x => by
    show (ofGraph H).suppress.degree x ≤ L
    rw [suppress_degree, ofGraph_degree]
    exact h x.1

omit [DecidableEq V] in
/-- A degree sequence with `B` entries at least three has sum at least `3B`. -/
theorem three_mul_card_le_sum (d : V → ℕ) : 3 * #(univ.filter fun v => 3 ≤ d v) ≤ ∑ v, d v := by
  calc 3 * #(univ.filter fun v => 3 ≤ d v) = ∑ v ∈ univ.filter (fun v => 3 ≤ d v), 3 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ univ.filter (fun v => 3 ≤ d v), d v := sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ ∑ v, d v := sum_le_sum_of_subset (filter_subset _ _)

omit [DecidableEq V] in
/-- A degree sequence bounded by `L` has sum at most `|V| L`. -/
theorem sum_le_card_mul {d : V → ℕ} {L : ℕ} (hd : ∀ v, d v ≤ L) :
    ∑ v, d v ≤ Fintype.card V * L := by
  calc ∑ v, d v ≤ ∑ _v : V, L := sum_le_sum fun v _ => hd v
    _ = Fintype.card V * L := by rw [sum_const, card_univ, smul_eq_mul]

end General

open scoped Classical in
/-- The uniform estimate of `pairing prop::balls`. For degrees at most `L ≥ 3` with sum
`M > 3 L⁴`, the uniform realization of `d` has a kernel with `t` disjoint cycles of length at
most `q` with probability at most `(q (3L)^q)^t / t! · 2 (6L² + 1) M^(12 L²)`: by
`lem::simple` the count over realizations is `1/∏ d_v!` of the count over simple pairings
(whose kernels are the kernels of their graphs), which is at most the count over all pairings,
bounded by `lem::cycles`, and all pairings are at most `simpleCost L M` times the simple ones. -/
theorem card_hasDisjointShortCycles_le (hS : SimpleSteps) (hC : CycleSteps) {V : Type}
    [Fintype V] [DecidableEq V] {d : V → ℕ} {L : ℕ} (hL : 3 ≤ L) (hd : ∀ v, d v ≤ L)
    (hM : 3 * L ^ 4 < ∑ v, d v) (q t : ℕ) :
    (#((realizations d).filter fun H => (kernelOf H).HasDisjointShortCycles q t) : ℝ) ≤
      ((q : ℝ) * (3 * L : ℝ) ^ q) ^ t / t.factorial * simpleCost L (∑ v, d v) *
        #(realizations d) := by
  set X : ℝ := ((q : ℝ) * (3 * L : ℝ) ^ q) ^ t / t.factorial with hX
  set E : SimpleGraph V → Prop := fun H => (kernelOf H).HasDisjointShortCycles q t with hE
  set P := Fintype.card (Pairing (Half d))
  set A := #(univ.filter fun σ : Pairing (Half d) => (pairKernel σ).HasDisjointShortCycles q t)
  set S := #(univ.filter fun σ : Pairing (Half d) => IsSimple σ)
  -- simple pairings whose graph has the property have kernels with the property
  have h2 : #(univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ E (toGraph σ)) ≤ A := by
    refine card_le_card fun σ hσ => ?_
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    have key : ∀ i : DecidableRel (toGraph σ).Adj,
        (@kernelOf _ _ _ (toGraph σ) i).HasDisjointShortCycles q t →
          (pairKernel σ).HasDisjointShortCycles q t := fun i hK => by
      obtain ⟨ψ⟩ := @nonempty_iso_kernelOf_toGraph _ _ _ _ σ hσ.1 i
      exact (ψ.hasDisjointShortCycles_iff q t).mp hK
    exact key _ hσ.2
  -- `lem::cycles` as a count
  have h3 : (A : ℝ) ≤ X * P := by
    have hc := hC.cycles (by omega : 1 ≤ L) hd q t
    unfold pairProb at hc
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · have : A = 0 := by
        have := (card_filter_le (univ : Finset (Pairing (Half d)))
          fun σ => (pairKernel σ).HasDisjointShortCycles q t).trans (card_univ.le)
        omega
      rw [this, h0]
      simp
    · rwa [div_le_iff₀ (by exact_mod_cast hpos)] at hc
  have h4 := hS.card_pairing_le_simpleCost hL hd hM
  have h1 := hS.card_isSimple_toGraph_mem (d := d) E
  have h5 := hS.card_isSimple_toGraph_mem (d := d) fun _ => True
  simp only [and_true, filter_true] at h5
  have hfac : (0 : ℝ) < ∏ v, ((d v).factorial : ℝ) :=
    prod_pos fun v _ => by exact_mod_cast Nat.factorial_pos _
  have key : (∏ v, ((d v).factorial : ℝ)) *
      #((realizations d).filter fun H => (kernelOf H).HasDisjointShortCycles q t) ≤
      (∏ v, ((d v).factorial : ℝ)) * (X * simpleCost L (∑ v, d v) * #(realizations d)) := by
    calc (∏ v, ((d v).factorial : ℝ)) *
          #((realizations d).filter fun H => (kernelOf H).HasDisjointShortCycles q t)
        = (#(univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ E (toGraph σ)) : ℝ) := by
          rw [h1]
          push_cast
          ring
      _ ≤ A := by exact_mod_cast h2
      _ ≤ X * P := h3
      _ ≤ X * (simpleCost L (∑ v, d v) * S) := by
          gcongr
          exact_mod_cast h4
      _ = (∏ v, ((d v).factorial : ℝ)) * (X * simpleCost L (∑ v, d v) * #(realizations d)) := by
          rw [show S = (∏ v, (d v).factorial) * #(realizations d) from h5]
          push_cast
          ring
  exact le_of_mul_le_mul_left key hfac

end Pairing

end GraphLinear
