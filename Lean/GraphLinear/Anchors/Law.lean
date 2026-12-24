import GraphLinear.Anchors.Mask
import GraphLinear.Random.CondBounded

/-!
# The data of the conditional law (`anchors lem::success`)

`Naming.NamesDecline c N₀` is the statement of `propagation prop::names` (iii) with the
constants `c`, `N₀` (the naming procedure on a reservoir of order `N` with a weight of one-bit
bounds `[d / (4 N), 4 d / N]` declines with relative weight `exp (-c N^(2/3))`); it is a
hypothesis of the success of the anchors.

One configuration of a side: a side `S` with its set `A` of even internal degree, the set
`W ⊆ S` of the naming, a connected graph `H` of masked pairs with vertex set `τ ⊆ S` disjoint
from `W`, and `L' ⊆ τ` (`Anchor`). The free positions: the auxiliary bits of the rows
`W × L'` and the fair bits of `H` (`rowPos`). `innerWeight` is the weight of the parity event
summed over these positions. A row of `m` auxiliary bits of rate `α` has an even number of ones
with probability `(1 + (1 - 2 α)^m) / 2` (`rowProb`); for `α = d / N`, `m ≥ N / 64` both parities
have probability in `[1/3, 2/3]` (`row_bias_le`, `rowProb_bounds`). The outcome of the naming
procedure on `W` reads only the pairs inside `W` (`batches_detBy`).
-/

namespace GraphLinear

open Finset

namespace Naming

open GraphLinear.Refine GraphLinear.Random
open scoped Classical

/-- The statement of `propagation prop::names` (iii) with the constants `c`, `N₀`, a hypothesis
of the success of the anchors. For `N ≥ N₀`, a reservoir
`(W, P)` of order `N` (`Naming.Reservoir`), a fixed graph `F` and a weight `w` on the subgraphs
of the pairs inside `W` with the one-bit conditional bounds `[d / (4 N), 4 d / N]`
(`Random.CondBounded`, `propagation def::reservoir`), the naming procedure on `F xor X` declines
with relative weight at most `exp (-c N^(2/3))`. -/
def NamesDecline (c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ (n : ℕ) (W : Finset (Fin n)) (P : Cells n) (F : Graph n) (w : Graph n → ℝ),
    Reservoir N W P →
    Random.CondBounded (crossBlock W W) w (dAux / (4 * N)) (4 * dAux / N) →
    ∑ X, w X * (if batches (symmDiff F X) W P N = none then 1 else 0) ≤
      Real.exp (-c * (N : ℝ) ^ ((2 : ℝ) / 3)) * ∑ X, w X

end Naming

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The hypotheses on one configuration. -/
structure Anchor (S W L' τ : Finset (Fin n)) (H : Graph n) : Prop where
  /-- `W` lies in the side. -/
  subW : W ⊆ S
  /-- The vertices of `H` lie in the side. -/
  subτ : τ ⊆ S
  /-- `W` avoids the vertices of `H`. -/
  disj : Disjoint W τ
  /-- The rows end at vertices of `H`. -/
  subL : L' ⊆ τ
  /-- `H` is connected on `τ`. -/
  conn : ConnectedOn H τ

/-- The positions of the free rows `W × L'` (auxiliary bits) and of the fair bits of `H`. -/
noncomputable def rowPos (W L' : Finset (Fin n)) (H : Graph n) : Finset (Layer × Pair n) :=
  layerPos Layer.aux (crossBlock W L') ∪ layerPos Layer.fair H

/-- The weight of the parity event on the outcomes where the pairs of `H` are masked. -/
noncomputable def parWeight (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (S A : Finset (Fin n))
    (H : Graph n) : Bits n → ℝ :=
  fun y => Trials.weight (rates α β pe) y * (ParEv S A ∩ MaskEv H).indicator 1 y

/-- The weight of the parity event summed over the rows and the fair bits: the conditional
weight of the bits inside `W` given the parities and the fixed data. -/
noncomputable def innerWeight (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (S A W L' : Finset (Fin n))
    (H : Graph n) : Bits n → ℝ :=
  fibreSum (rowPos W L' H) (parWeight α β pe S A H)

/-- The probability that a row of `m` auxiliary bits of rate `α` has the required parity:
`(1 + (1 - 2 α)^m) / 2` for an even number of ones, `(1 - (1 - 2 α)^m) / 2` for an odd one. -/
noncomputable def rowProb (α : ℝ) (m : ℕ) (even : Prop) [Decidable even] : ℝ :=
  if even then (1 + (1 - 2 * α) ^ m) / 2 else (1 - (1 - 2 * α) ^ m) / 2

/-- **`lem::success`, the row parities**: a row has both parities with probability in `[1/3, 2/3]`
when its bias `(1 - 2 α)^m` is at most `1/3`. -/
theorem rowProb_bounds {α : ℝ} {m : ℕ} (hα : 0 ≤ 1 - 2 * α) (hb : (1 - 2 * α) ^ m ≤ 1 / 3)
    (even : Prop) [Decidable even] : 1 / 3 ≤ rowProb α m even ∧ rowProb α m even ≤ 2 / 3 := by
  have h0 : 0 ≤ (1 - 2 * α) ^ m := pow_nonneg hα m
  unfold rowProb
  split_ifs <;> constructor <;> linarith

/-- The probability of a row depends only on the truth of its requirement. -/
theorem rowProb_congr (α : ℝ) (m : ℕ) {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    rowProb α m p = rowProb α m q := by
  unfold rowProb
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

/-- `lem::success`, the bias of a row: "the auxiliary bits give bias at most `e^(-d/32)`".
For `α = d / N`, `m ≥ N / 64` and `d ≥ 64`. -/
theorem row_bias_le {N m : ℕ} (hN : 2 * dAux ≤ N) (hm : N ≤ 64 * m) :
    0 ≤ 1 - 2 * ((dAux : ℝ) / N) ∧ (1 - 2 * ((dAux : ℝ) / N)) ^ m ≤ 1 / 3 := by
  have hd : (64 : ℝ) ≤ (dAux : ℝ) := by norm_num [dAux]
  have hd0 : 0 < dAux := by norm_num [dAux]
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNr : 2 * (dAux : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (N : ℝ) ≤ 64 * m := by exact_mod_cast hm
  have h1 : 2 * ((dAux : ℝ) / N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hN0]
    exact hNr
  refine ⟨by linarith, ?_⟩
  have h2 : (1 - 2 * ((dAux : ℝ) / N)) ^ m ≤ Real.exp (-(2 * ((dAux : ℝ) / N))) ^ m :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) m
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans ?_
  have h3 : (2 : ℝ) ≤ m * (2 * ((dAux : ℝ) / N)) := by
    rw [show (m : ℝ) * (2 * ((dAux : ℝ) / N)) = 2 * (dAux : ℝ) * m / N by ring,
      le_div_iff₀ hN0]
    nlinarith
  have h4 : Real.exp (↑m * -(2 * ((dAux : ℝ) / N))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.2 (by linarith)
  refine h4.trans ?_
  have he : (3 : ℝ) ≤ Real.exp 2 := by
    have h5 := Real.exp_one_gt_d9
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h6]
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

/-- The outcome of the naming procedure on `W` does not depend on the bits of the pairs that
are not inside `W`. -/
theorem batches_detBy {W : Finset (Fin n)} {P : Cells n} (hP : ∀ C ∈ P, C ⊆ W) (N : ℕ)
    {s : Finset (Layer × Pair n)} (hs : ∀ z ∈ s, z.2.1 ∉ (crossBlock W W).edgeSet) :
    DetBy (↑s : Set (Layer × Pair n))ᶜ (fun y : Bits n => batches (graphOf y) W P N) := by
  intro x x' hxx
  refine batches_congr N hP fun a ha b hb => graphOf_adj_congr fun l e he => ?_
  refine hxx (l, e) fun hmem => hs (l, e) (Finset.mem_coe.1 hmem) ?_
  show e.1 ∈ (crossBlock W W).edgeSet
  rw [he, SimpleGraph.mem_edgeSet, crossBlock_adj_iff]
  refine ⟨Or.inl ⟨ha, hb⟩, fun hab => e.2 ?_⟩
  rw [he, hab]
  exact Sym2.mk_isDiag_iff.2 rfl


end Anchors

end GraphLinear
