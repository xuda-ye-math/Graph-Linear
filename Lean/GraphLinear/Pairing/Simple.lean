import GraphLinear.Pairing.Expect
import GraphLinear.Pairing.Switch

/-!
# The cost of simplicity

`pairing lem::simple`: for a degree sequence `d` with all degrees at most `L ≥ 3` and sum
`M > 3 L⁴`, at least a fraction `1 / (2 (6 L² + 1) M^(12 L²))` of the pairings are simple, and
every realization of `d` is the graph of exactly `∏_v d_v!` simple pairings, so that the graph of
the uniform pairing conditioned on simplicity is uniform over the realizations.

The proof counts weighted defects (two per loop, four per pair of parallel nonloop edges). Their
expected number is at most `3 L²` (from the exact expectations of the loop half-edges and of the
parallel pairs), so by Markov's inequality half of the pairings have at most `6 L²` defects. A
switching re-pairs an offending edge `xy` and an edge `ab` far from it into `xa, yb`; it removes a
defect and creates none, and a pairing arises from at most `M²` pairings in this way, so the set
`S_k` of pairings with at most `k` defects satisfies `|S_(k+1)| ≤ |S_0| + M² |S_k|`.

The count of the pairings containing given pairs (which gives the exact expectations), the
existence of a switching that removes a defect and the fibre count are the fields of
`SimpleSteps`; the bounds are proved from them here.
-/

namespace GraphLinear.Pairing

open Finset

/-- The cost of simplicity: `2 (6 L² + 1) M^(12 L²)`. -/
def simpleCost (L M : ℕ) : ℕ := 2 * (6 * L ^ 2 + 1) * M ^ (12 * L ^ 2)

/-- The cost of simplicity grows with the number of half-edges. -/
theorem simpleCost_mono {L M M' : ℕ} (h : M ≤ M') : simpleCost L M ≤ simpleCost L M' := by
  unfold simpleCost
  gcongr

open scoped Classical in
/-- The counting steps of `pairing lem::simple`, for every degree sequence `d` on a finite vertex
type, with `M = ∑_v d_v` half-edges. -/
structure SimpleSteps : Prop where
  /-- The pairing count: the pairings of a finite set with `M` elements that contain `w` given
  disjoint pairs number `P / ∏_{i < w} (M - 2i - 1)`, where `P` is the number of all pairings
  (they correspond to the pairings of the other `M - 2w` elements). -/
  pairCount : ∀ {α : Type} [Fintype α] [DecidableEq α], PairCount α
  /-- The switching: for `L ≥ 3`, degrees at most `L` and `M > 3 L⁴`, a pairing `σ` with
  between `1` and `6 L² + 1` defects has a switching with fewer defects. Take an offending
  half-edge `x` (on a loop, or on one of two parallel edges) and a half-edge `a` such that `a`
  and `σ a` lie at distinct vertices outside the closed neighbourhoods of the ends of `x σx` (at
  most `4 L (L + 1) + (6 L² + 1) < M` half-edges are excluded); re-pairing to `x a, σx σa`
  removes a defect and creates none. -/
  exists_switch : ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) {L : ℕ},
    3 ≤ L → (∀ v, d v ≤ L) → 3 * L ^ 4 < ∑ v, d v → ∀ σ : Pairing (Half d),
      0 < defects σ → defects σ ≤ 6 * L ^ 2 + 1 → ∃ x a, defects (switch σ x a) < defects σ
  /-- The fibres: every realization of `d` is the graph of exactly `∏_v d_v!` simple pairings
  (at each vertex, any bijection of its half-edges with its neighbours). -/
  card_toGraph_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) (H : SimpleGraph V),
    H ∈ realizations d →
      #(univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ toGraph σ = H) =
        ∏ v, (d v).factorial

namespace SimpleSteps

variable (hS : SimpleSteps) {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ}
include hS

/-- Expected defects: with all degrees at most `L` and `M ≥ 8`,
`E[#loopHalves] ≤ L M/(M - 1) ≤ (8/7) L` and
`E[#parallelPairs] ≤ L² M²/((M - 1)(M - 3)) ≤ (64/35) L²`, so `E[defects] ≤ 3 L²`. -/
theorem sum_defects_le {L : ℕ} (hd : ∀ v, d v ≤ L) (hM : 8 ≤ ∑ v, d v) :
    ∑ σ : Pairing (Half d), defects σ ≤ 3 * L ^ 2 * Fintype.card (Pairing (Half d)) := by
  have hl := sum_card_loopHalves_of (d := d) hS.pairCount
  have hp := sum_card_parallelPairs_of (d := d) hS.pairCount
  set M := ∑ v, d v with hMdef
  set P := Fintype.card (Pairing (Half d))
  set A := ∑ σ : Pairing (Half d), #(loopHalves σ) with hA
  set B := ∑ σ : Pairing (Half d), #(parallelPairs σ) with hB
  set s := ∑ v, d v * (d v - 1) with hs
  have hL1 : 1 ≤ L := by
    by_contra h
    have : M = 0 := Finset.sum_eq_zero fun v _ => by have := hd v; omega
    omega
  have hs1 : s ≤ L * M := by
    rw [hMdef, mul_sum]
    refine sum_le_sum fun v _ => ?_
    calc d v * (d v - 1) ≤ d v * L := Nat.mul_le_mul_left _ (by have := hd v; omega)
      _ = L * d v := mul_comm _ _
  have hs2 : (∑ u, ∑ w ∈ univ.erase u, d u * (d u - 1) * (d w * (d w - 1))) ≤ s ^ 2 := by
    rw [sq, hs, sum_mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum_of_subset (erase_subset _ _)
  have hA7 : 7 * A ≤ 8 * L * P := by
    have h1 : A * (M - 1) ≤ L * M * P := hl ▸ Nat.mul_le_mul_right _ hs1
    have h2 : 7 * M ≤ 8 * (M - 1) := by omega
    have h3 : 7 * A * M ≤ 8 * L * P * M :=
      calc 7 * A * M = A * (7 * M) := by ring
        _ ≤ A * (8 * (M - 1)) := Nat.mul_le_mul_left _ h2
        _ = 8 * (A * (M - 1)) := by ring
        _ ≤ 8 * (L * M * P) := Nat.mul_le_mul_left _ h1
        _ = 8 * L * P * M := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hB35 : 35 * B ≤ 64 * L ^ 2 * P := by
    have h1 : B * ((M - 1) * (M - 3)) ≤ (L * M) ^ 2 * P :=
      hp ▸ Nat.mul_le_mul_right _ (hs2.trans (Nat.pow_le_pow_left hs1 2))
    have h2 : 35 * M ^ 2 ≤ 64 * ((M - 1) * (M - 3)) := by
      obtain ⟨m, hm⟩ : ∃ m, M = m + 8 := ⟨M - 8, by omega⟩
      rw [hm, show m + 8 - 1 = m + 7 by omega, show m + 8 - 3 = m + 5 by omega]
      nlinarith
    have h3 : 35 * B * M ^ 2 ≤ 64 * L ^ 2 * P * M ^ 2 :=
      calc 35 * B * M ^ 2 = B * (35 * M ^ 2) := by ring
        _ ≤ B * (64 * ((M - 1) * (M - 3))) := Nat.mul_le_mul_left _ h2
        _ = 64 * (B * ((M - 1) * (M - 3))) := by ring
        _ ≤ 64 * ((L * M) ^ 2 * P) := Nat.mul_le_mul_left _ h1
        _ = 64 * L ^ 2 * P * M ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have hLP : L * P ≤ L ^ 2 * P := Nat.mul_le_mul_right _ (by nlinarith)
  have hsum : ∑ σ : Pairing (Half d), defects σ = A + B := by
    simp only [defects, sum_add_distrib, hA, hB]
  rw [hsum]
  nlinarith

/-- The switching inequality: for `L ≥ 3`, degrees at most `L`, `M > 3 L⁴` and `k ≤ 6 L²`,
`|S_(k+1)| ≤ |S_0| + M² |S_k|`, where `S_k` is the set of pairings with at most `k` defects. -/
theorem card_defects_le_succ {L k : ℕ} (hL : 3 ≤ L) (hd : ∀ v, d v ≤ L)
    (hM : 3 * L ^ 4 < ∑ v, d v) (hk : k ≤ 6 * L ^ 2) :
    #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k + 1) ≤
      #(univ.filter fun σ : Pairing (Half d) => defects σ = 0) +
        (∑ v, d v) ^ 2 * #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k) :=
  card_defects_le_succ_of_switch fun σ h0 hk' =>
    hS.exists_switch d hL hd hM σ h0 (hk'.trans (by omega))

/-- By Markov's inequality, at least half of the pairings have at most `6 L²` defects (for degrees
at most `L` with sum at least `8`). -/
theorem card_le_two_mul_card_defects_le {L : ℕ} (hd : ∀ v, d v ≤ L) (hM : 8 ≤ ∑ v, d v) :
    Fintype.card (Pairing (Half d)) ≤
      2 * #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ 6 * L ^ 2) := by
  have hL1 : 1 ≤ L := by
    by_contra h
    have : ∑ v, d v = 0 := Finset.sum_eq_zero fun v _ => by have := hd v; omega
    omega
  have hsum := hS.sum_defects_le hd hM
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Pairing (Half d))))
    (fun σ => defects σ ≤ 6 * L ^ 2)
  rw [card_univ] at hsplit
  set B := #(univ.filter fun σ : Pairing (Half d) => ¬ defects σ ≤ 6 * L ^ 2)
  have hB : B * (6 * L ^ 2 + 1) ≤ ∑ σ : Pairing (Half d), defects σ :=
    calc B * (6 * L ^ 2 + 1)
        = ∑ σ ∈ univ.filter (fun σ : Pairing (Half d) => ¬ defects σ ≤ 6 * L ^ 2),
            (6 * L ^ 2 + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ univ.filter (fun σ : Pairing (Half d) => ¬ defects σ ≤ 6 * L ^ 2), defects σ :=
          sum_le_sum fun σ hσ => by have := (mem_filter.mp hσ).2; omega
      _ ≤ ∑ σ : Pairing (Half d), defects σ := sum_le_sum_of_subset (filter_subset _ _)
  have h2 : 2 * B * (3 * L ^ 2) ≤ Fintype.card (Pairing (Half d)) * (3 * L ^ 2) :=
    calc 2 * B * (3 * L ^ 2) = B * (6 * L ^ 2) := by ring
      _ ≤ B * (6 * L ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hB
      _ ≤ 3 * L ^ 2 * Fintype.card (Pairing (Half d)) := hsum
      _ = Fintype.card (Pairing (Half d)) * (3 * L ^ 2) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  omega

/-- The iterated switching: the set `S_k` of pairings with at most `k` defects has
`|S_k| ≤ (k + 1) M^(2k) |S_0|` for `k ≤ 6 L²`. -/
theorem card_defects_le_le {L : ℕ} (hL : 3 ≤ L) (hd : ∀ v, d v ≤ L)
    (hM : 3 * L ^ 4 < ∑ v, d v) {k : ℕ} (hk : k ≤ 6 * L ^ 2) :
    #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k) ≤
      (k + 1) * (∑ v, d v) ^ (2 * k) *
        #(univ.filter fun σ : Pairing (Half d) => defects σ = 0) := by
  have hM1 : 1 ≤ ∑ v, d v := by omega
  induction k with
  | zero =>
    simp only [zero_add, mul_zero, pow_zero, one_mul]
    exact (card_le_card fun σ hσ => by simpa using hσ)
  | succ k ih =>
    have h1 := hS.card_defects_le_succ (k := k) hL hd hM (by omega)
    have h2 := ih (by omega)
    have hp : 1 ≤ (∑ v, d v) ^ (2 * (k + 1)) := Nat.one_le_pow _ _ hM1
    set S₀ := #(univ.filter fun σ : Pairing (Half d) => defects σ = 0)
    calc #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k + 1)
        ≤ S₀ + (∑ v, d v) ^ 2 * ((k + 1) * (∑ v, d v) ^ (2 * k) * S₀) :=
          h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)
      _ = S₀ + (k + 1) * (∑ v, d v) ^ (2 * (k + 1)) * S₀ := by ring
      _ ≤ (∑ v, d v) ^ (2 * (k + 1)) * S₀ + (k + 1) * (∑ v, d v) ^ (2 * (k + 1)) * S₀ :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hp) _
      _ = (k + 1 + 1) * (∑ v, d v) ^ (2 * (k + 1)) * S₀ := by ring

/-- **`pairing lem::simple`, probability bound.** For degrees at most `L ≥ 3` with sum
`M > 3 L⁴`, the uniform pairing is simple with probability at least
`1 / (2 (6 L² + 1) M^(12 L²))`; for `M ≤ n L` the logarithm of this cost is at most
`log (2 (6 L² + 1)) + 12 L² log (n L)`. -/
theorem card_pairing_le_simpleCost {L : ℕ} (hL : 3 ≤ L) (hd : ∀ v, d v ≤ L)
    (hM : 3 * L ^ 4 < ∑ v, d v) :
    Fintype.card (Pairing (Half d)) ≤
      simpleCost L (∑ v, d v) * #(univ.filter fun σ : Pairing (Half d) => IsSimple σ) := by
  have hM8 : 8 ≤ ∑ v, d v := by
    have : 81 ≤ L ^ 4 := (Nat.pow_le_pow_left hL 4).trans' (by norm_num)
    omega
  have h1 := hS.card_le_two_mul_card_defects_le hd hM8
  have h2 := hS.card_defects_le_le hL hd hM (le_refl (6 * L ^ 2))
  have h3 : #(univ.filter fun σ : Pairing (Half d) => defects σ = 0) =
      #(univ.filter fun σ : Pairing (Half d) => IsSimple σ) := by
    congr 1
    ext σ
    simp [isSimple_iff_defects_eq_zero]
  rw [h3] at h2
  unfold simpleCost
  calc Fintype.card (Pairing (Half d))
      ≤ 2 * #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ 6 * L ^ 2) := h1
    _ ≤ 2 * ((6 * L ^ 2 + 1) * (∑ v, d v) ^ (2 * (6 * L ^ 2)) *
          #(univ.filter fun σ : Pairing (Half d) => IsSimple σ)) := Nat.mul_le_mul_left 2 h2
    _ = 2 * (6 * L ^ 2 + 1) * (∑ v, d v) ^ (12 * L ^ 2) *
          #(univ.filter fun σ : Pairing (Half d) => IsSimple σ) := by ring

/-- **`pairing lem::simple`, uniformity.** Given simplicity the graph is uniform over the
realizations: for every property `E` of graphs,
`#{σ simple, E (toGraph σ)} = (∏_v d_v!) · #{H ∈ Real(d), E H}`. -/
theorem card_isSimple_toGraph_mem (E : SimpleGraph V → Prop) [DecidablePred E] :
    #(univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ E (toGraph σ)) =
      (∏ v, (d v).factorial) * #((realizations d).filter E) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := toGraph) (t := (realizations d).filter E)
    fun σ hσ => by
      rw [Finset.mem_coe, mem_filter] at hσ ⊢
      exact ⟨toGraph_mem_realizations hσ.2.1, hσ.2.2⟩]
  rw [Finset.sum_congr rfl fun H hH => ?_, sum_const, smul_eq_mul, mul_comm]
  have hH' := mem_filter.mp hH
  have : (univ.filter fun σ : Pairing (Half d) => IsSimple σ ∧ E (toGraph σ)).filter
      (fun σ => toGraph σ = H) = univ.filter fun σ => IsSimple σ ∧ toGraph σ = H := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ hH'.2⟩, h3⟩
  rw [this, hS.card_toGraph_eq d H hH'.1]

end SimpleSteps

end GraphLinear.Pairing
