import GraphLinear.HEGraph.DisjointCycles
import GraphLinear.Pairing.Config

/-!
# Disjoint short cycles in the kernel of a pairing

`pairing lem::cycles`: in the uniform pairing for a degree sequence with all degrees at most `L`
(before conditioning on simplicity), the probability that the kernel has `t` vertex-disjoint
cycles of lengths at most `q` is at most `(q (3L)^q)^t / t!`.

Following a kept half-edge (at a vertex of degree other than two) through the vertices of degree
two induces a matching of the `h` kept half-edges. A permutation of the half-edges that fixes the
half-edges at the vertices of degree two commutes with it (`suppressOpp_conj`), so the induced
matching is uniform and `w` given disjoint pairs of kept half-edges are all matched with
probability at most `∏_{i < w} 1/(h - 2i - 1)` (`MatchBound`). The first moment over ordered
descriptions of `t` disjoint cycles (a length `k_i ≤ q` for each, and an ordered pair of distinct
half-edges at each of the `w = ∑ k_i` cycle positions, at most `(h L)^w` choices, each realized
with probability at most `(3/h)^w`) then gives the bound. The matching bound and the first moment
are the fields of `CycleSteps`.
-/

namespace GraphLinear.Pairing

open Finset HEGraph

section Cycles

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Equivariance of the induced matching: a permutation `τ` of the half-edges that fixes every
half-edge at a vertex of degree two commutes with the induced matching of the kept half-edges:
following `τστ⁻¹` from `τ x` visits the same degree-two half-edges as following `σ` from `x`
and ends at `τ` of its end. -/
theorem suppressOpp_conj (σ : Pairing (Half d)) (τ : Equiv.Perm (Half d))
    (hτ : ∀ x : Half d, d x.1 = 2 → τ x = x) {x : Half d} (hx : (configHE σ).Kept x.1) :
    (configHE (conj τ σ)).suppressOpp (τ x) = τ ((configHE σ).suppressOpp x) := by
  set X := configHE σ with hX
  set Y := configHE (conj τ σ) with hY
  have hdeg : ∀ v, X.degree v = d v := configHE_degree σ
  have hother : ∀ h, Y.other h = X.other h := fun h => rfl
  have hkept : ∀ v, Y.Kept v ↔ X.Kept v := fun v => Iff.rfl
  have hoppY : ∀ h, Y.opp h = τ (σ.1 (τ⁻¹ h)) := fun h => rfl
  have hinv : ∀ h, τ⁻¹ (τ h) = h := fun h => by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  -- a half-edge at a vertex that is not kept lies at a vertex of degree two
  have hfix : ∀ h : Half d, ¬ X.Kept h.1 → τ h = h := fun h hh => by
    refine hτ h ?_
    have h0 : 0 < d h.1 := Fin.pos h.2
    unfold HEGraph.Kept at hh
    rw [hdeg] at hh
    omega
  have hkeptτ : ∀ h : Half d, X.Kept h.1 → X.Kept (τ h).1 := fun h hh => by
    by_contra hn
    have h1 : τ h = h := τ.injective (hfix (τ h) hn)
    rw [h1] at hn
    exact hn hh
  have hs := X.suppressLen_spec (X.reaches_of_kept hx)
  set N := X.suppressLen x with hN
  -- the traversal from `τ x` is the image of the traversal from `x`
  have hA : ∀ k ≤ N, Y.arcSeq (τ x) k = τ (X.arcSeq x k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hnk : ¬ X.Kept (X.head (X.arcSeq x k)) := hs.2 k (by omega)
      have h1 : τ (σ.1 (X.arcSeq x k)) = σ.1 (X.arcSeq x k) := hfix _ hnk
      have hvtx : (X.arcSeq x (k + 1)).1 = X.head (X.arcSeq x k) := X.vtx_arcSeq_succ x k
      have h3 : τ (X.arcSeq x (k + 1)) = X.arcSeq x (k + 1) :=
        hfix _ (by rw [hvtx]; exact hnk)
      rw [h3, X.arcSeq_succ, Y.arcSeq_succ, ih (by omega), hoppY, hinv, h1,
        hother]
      rfl
  have hB : ∀ k ≤ N, Y.opp (Y.arcSeq (τ x) k) = τ (X.opp (X.arcSeq x k)) := fun k hk => by
    rw [hA k hk, hoppY, hinv]
    rfl
  have hlen : Y.suppressLen (τ x) = N := by
    refine Y.suppressLen_eq ?_ fun k hk => ?_
    · show Y.Kept (Y.opp (Y.arcSeq (τ x) N)).1
      rw [hB N le_rfl]
      exact (hkept _).mpr (hkeptτ _ hs.1)
    · show ¬ Y.Kept (Y.opp (Y.arcSeq (τ x) k)).1
      rw [hB k hk.le, hfix _ (hs.2 k hk)]
      exact fun h => hs.2 k hk ((hkept _).mp h)
  show Y.opp (Y.arcSeq (τ x) (Y.suppressLen (τ x))) = τ (X.opp (X.arcSeq x N))
  rw [hlen, hB N le_rfl]

/-- For `3w ≤ h`, `∏_{i < w} 1/(h - 2i - 1) ≤ (3/h)^w`, since `h - 2i - 1 ≥ h - 2w + 1 ≥ h/3`. -/
theorem prod_le_three_div_pow {h w : ℕ} (hw : 3 * w ≤ h) :
    ∏ i ∈ range w, 1 / ((h : ℝ) - 2 * i - 1) ≤ (3 / h) ^ w := by
  calc ∏ i ∈ range w, 1 / ((h : ℝ) - 2 * i - 1) ≤ ∏ _i ∈ range w, (3 / h : ℝ) := by
        refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
        · have hi' := mem_range.mp hi
          have : ((2 * i + 1 : ℕ) : ℝ) < h := by exact_mod_cast (by omega : 2 * i + 1 < h)
          push_cast at this
          exact div_nonneg zero_le_one (by linarith)
        · have hi' := mem_range.mp hi
          have h1 : ((2 * i + 1 : ℕ) : ℝ) < h := by exact_mod_cast (by omega : 2 * i + 1 < h)
          have h2 : ((6 * i + 3 : ℕ) : ℝ) ≤ 2 * h := by
            exact_mod_cast (by omega : 6 * i + 3 ≤ 2 * h)
          push_cast at h1 h2
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
    _ = (3 / h) ^ w := by rw [prod_const, card_range]

/-- The sum over the length lists: `∑_k ∏_i x^(k_i + 1) = (∑_{m=1}^q x^m)^t ≤ (q x^q)^t` for
`x ≥ 1`. -/
theorem sum_prod_pow_le {x : ℝ} (hx : 1 ≤ x) (q t : ℕ) :
    ∑ k : Fin t → Fin q, ∏ i, x ^ ((k i : ℕ) + 1) ≤ ((q : ℝ) * x ^ q) ^ t := by
  rw [← Fintype.prod_sum (fun (_ : Fin t) (j : Fin q) => x ^ ((j : ℕ) + 1))]
  calc ∏ _i : Fin t, ∑ j : Fin q, x ^ ((j : ℕ) + 1) ≤ ∏ _i : Fin t, ((q : ℝ) * x ^ q) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by positivity) (fun i _ => ?_)
        calc ∑ j : Fin q, x ^ ((j : ℕ) + 1) ≤ ∑ _j : Fin q, x ^ q :=
              sum_le_sum fun j _ => pow_le_pow_right₀ hx (by omega)
          _ = (q : ℝ) * x ^ q := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((q : ℝ) * x ^ q) ^ t := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The matching bound of `pairing lem::cycles` for the degree sequence `d`: in the uniform
pairing, `w` given disjoint pairs `(a_i, c_i)` of kept half-edges are all matched by the induced
matching of the kept half-edges with probability at most `∏_{i < w} 1/(h - 2i - 1)`, where `h`
is the number of kept half-edges. -/
def MatchBound (d : V → ℕ) : Prop :=
  ∀ {w : ℕ} (a c : Fin w → Half d), Function.Injective (Sum.elim a c) →
    (∀ i, d (a i).1 ≠ 2) → (∀ i, d (c i).1 ≠ 2) →
      pairProb (fun σ : Pairing (Half d) => ∀ i, (configHE σ).suppressOpp (a i) = c i) ≤
        ∏ i ∈ range w, 1 / ((keptMass d : ℝ) - 2 * i - 1)

end Cycles

/-- The steps of `pairing lem::cycles`, for every degree sequence `d` on a finite vertex type. -/
structure CycleSteps : Prop where
  /-- The induced matching of the kept half-edges is uniform (by `suppressOpp_conj`, as the
  permutations of the kept half-edges act transitively on their matchings), so the matching
  bound holds. -/
  matchBound : ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ), MatchBound d
  /-- The first moment over ordered descriptions: a description fixes a length `k_i ≤ q` for each
  of the `t` cycles and, at each of the `w = ∑ k_i` cycle positions, an ordered pair (incoming,
  outgoing) of distinct half-edges at one kept vertex; the descriptions with pairwise distinct
  vertices number at most `(h L)^w`, since `∑_{v kept} d_v (d_v - 1) ≤ h L`. Such a description
  is realized when its `w` disjoint pairs (outgoing, next incoming) are matched, with
  probability at most `(3/h)^w` by the matching bound, because its `w` vertices are distinct
  kept vertices of degree at least three, so `3w ≤ h`. Each family of `t` disjoint cycles gives
  at least `t!` realized descriptions. -/
  firstMoment : ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) {L : ℕ},
    (∀ v, d v ≤ L) → MatchBound d → ∀ q t : ℕ,
      (t.factorial : ℝ) *
          pairProb (fun σ : Pairing (Half d) => (pairKernel σ).HasDisjointShortCycles q t) ≤
        ∑ k : Fin t → Fin q, ∏ i, (3 * L : ℝ) ^ ((k i : ℕ) + 1)

namespace CycleSteps

variable (hC : CycleSteps) {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ}
include hC

/-- **`pairing lem::cycles`.** In the uniform pairing for degrees at most `L` (before
conditioning on simplicity), the probability that the kernel has `t` vertex-disjoint cycles of
lengths at most `q` is at most `(q (3L)^q)^t / t!`. -/
theorem cycles {L : ℕ} (hL : 1 ≤ L) (hd : ∀ v, d v ≤ L) (q t : ℕ) :
    pairProb (fun σ : Pairing (Half d) => (pairKernel σ).HasDisjointShortCycles q t) ≤
      ((q : ℝ) * (3 * L : ℝ) ^ q) ^ t / t.factorial := by
  have h1 := hC.firstMoment d hd (hC.matchBound d) q t
  have hL' : (1 : ℝ) ≤ 3 * L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have h2 := sum_prod_pow_le hL' q t
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos t), mul_comm]
  exact h1.trans h2

end CycleSteps

end GraphLinear.Pairing
