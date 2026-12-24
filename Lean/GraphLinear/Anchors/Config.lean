import GraphLinear.Anchors.Cuts
import GraphLinear.Anchors.Mask

/-!
# The configurations of a side (`anchors lem::success`)

For a candidate side `S` the law is represented by layers with `α = d / N`, `β = a / N`, where
`a = aMask = 15 · 512²` (`a ε² ≥ 15 ≥ 10 + 4 ln 3` for `ε = 1 / 512`). The exposed data of an
outcome are the configuration `cfg S y`: the sets `A`, `B₀`, `R`, the cells `P` of
`W = A ∖ R` and the whole mask between `R` and `B₁`. A configuration is good (`GoodCfg`) if its
sets are nested as in `anchors def::sides`, `(W, P)` is a reservoir of order `|S|`, and the mask
between `R` and `B₁` has a connected part covering at least `|S| / 64` vertices of `B₁`.
`SideFails S`: both tests pass on `S` and its naming procedure declines. The arithmetic of the
sum of the four errors of `lem::success` (`sides_sum_arith`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The constant `a` of the mask: `a ε² ≥ 15 ≥ 10 + 4 ln 3` for `ε = 1 / 512`. -/
noncomputable def aMask : ℝ := 15 * 512 ^ 2

/-- The exposed data of a side: `A`, `B₀`, `R`, the cells `P` of `W = A ∖ R`, and the mask
between `R` and `B₁`. -/
structure Cfg (n : ℕ) where
  /-- The vertices of even internal degree. -/
  A : Finset (Fin n)
  /-- The prefix `B₀` of `B = S ∖ A`. -/
  B₀ : Finset (Fin n)
  /-- The prefix `R` of `A`. -/
  R : Finset (Fin n)
  /-- The ordered cells of `W = A ∖ R`. -/
  P : Cells n
  /-- The masked pairs between `R` and `B₁`. -/
  M : Graph n

/-- `W = A ∖ R` of a configuration. -/
def Cfg.W (c : Cfg n) : Finset (Fin n) := c.A \ c.R

/-- `B₁ = (S ∖ A) ∖ B₀` of a configuration. -/
def Cfg.B₁ (c : Cfg n) (S : Finset (Fin n)) : Finset (Fin n) := (S \ c.A) \ c.B₀

/-- The configuration of the side `S` at an elementary outcome. -/
noncomputable def cfg (S : Finset (Fin n)) (y : Bits n) : Cfg n where
  A := sideA (graphOf y) S
  B₀ := sideB₀ (graphOf y) S
  R := sideR (graphOf y) S
  P := sideP (graphOf y) S
  M := layerGraph Layer.mask y ⊓ crossBlock (sideR (graphOf y) S) (sideB₁ (graphOf y) S)

/-- A configuration is good: its sets are nested as in def::sides, `(W, P)` is a reservoir of
order `N = |S|`, and the mask between `R` and `B₁` has a connected part `H` with vertex set `τ`
covering at least `N / 64` vertices of `B₁` (`lem::success`: "choose a tree as above and write
`L'` for its vertices in `B₁`, so `|L'| ≥ N / 64`"). -/
def GoodCfg (S : Finset (Fin n)) (c : Cfg n) : Prop :=
  c.A ⊆ S ∧ c.R ⊆ c.A ∧ Reservoir #S c.W c.P ∧
    ∃ (H : Graph n) (τ : Finset (Fin n)), H ≤ c.M ⊓ crossBlock c.R (c.B₁ S) ∧
      τ ⊆ c.R ∪ c.B₁ S ∧ ConnectedOn H τ ∧ #S ≤ 64 * #(τ ∩ c.B₁ S)

/-- The events of one side: both tests pass and the naming procedure declines. -/
def SideFails (S : Finset (Fin n)) : Set (Graph n) :=
  {G | SizesOK G S ∧ CellsOK G S ∧ batches G (sideW G S) (sideP G S) #S = none}

/-- The prefix `R` lies in `A`. -/
theorem sideR_subset (G : Graph n) (S : Finset (Fin n)) : sideR G S ⊆ sideA G S := by
  intro v hv
  obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
  have h1 : v ∈ verts (cellsA G S) := mem_verts.2 ⟨C, (reach_prefix _ _ _ _).subset hC, hvC⟩
  have h2 : verts (cellsA G S) = sideA G S := verts_keyCells _ _
  rwa [h2] at h1

/-- The arithmetic of the sum: all four errors are at most `exp (-c n^(2/3))`. -/
theorem sides_sum_arith {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
    4 * Real.exp (-((n : ℝ) / 10)) + 16 * Real.exp (-((n : ℝ) / 16)) + Real.exp (-(n : ℝ)) +
        2 * (Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)) +
          2 ^ n * Real.exp (-10 * ((n : ℝ) / 4))) ≤
      Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hc0 : 0 < min (c₀ / 8) (1 / 64) := lt_min (by linarith) (by norm_num)
  have hc1 : 2 * min (c₀ / 8) (1 / 64) ≤ c₀ / 4 := by
    have := min_le_left (c₀ / 8) (1 / 64 : ℝ)
    linarith
  have hc2 : 2 * min (c₀ / 8) (1 / 64) ≤ 1 / 32 := by
    have := min_le_right (c₀ / 8) (1 / 64 : ℝ)
    linarith
  generalize min (c₀ / 8) (1 / 64) = c at hc0 hc1 hc2
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((4 / c) ^ 2 + 1)
  refine ⟨c, hc0, N₁, fun n hn => ?_⟩
  have hnr : (4 / c) ^ 2 + 1 ≤ (n : ℝ) := hN₁.trans (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg (4 / c)]
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have ht_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have ht_ge : 4 / c ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : √(n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h2 : 4 / c ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    exact h2.trans h1
  have hquarter : (n : ℝ) ^ ((2 : ℝ) / 3) / 4 ≤ ((n : ℝ) / 4) ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hn0 (by norm_num)]
    have h4 : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
        (show (2 : ℝ) / 3 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h4pos : 0 < (4 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have ht0 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn0 _
    rw [div_le_div_iff₀ (by norm_num) h4pos]
    nlinarith
  generalize (n : ℝ) ^ ((2 : ℝ) / 3) = t at ht_le ht_ge hquarter ⊢
  have ht0 : 0 ≤ t := le_trans (by positivity) ht_ge
  have hct : 2 * c * t ≤ t / 32 := by nlinarith
  have hE : ∀ a : ℝ, 2 * c * t ≤ a → Real.exp (-a) ≤ Real.exp (-(2 * c * t)) :=
    fun a ha => Real.exp_le_exp.2 (by linarith)
  have e1 : Real.exp (-((n : ℝ) / 10)) ≤ Real.exp (-(2 * c * t)) := hE _ (by linarith)
  have e2 : Real.exp (-((n : ℝ) / 16)) ≤ Real.exp (-(2 * c * t)) := hE _ (by linarith)
  have e3 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(2 * c * t)) := hE _ (by linarith)
  have e4 : Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)) ≤ Real.exp (-(2 * c * t)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : c₀ * (t / 4) ≤ c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hquarter hc₀.le
    have h2 : 2 * c * t ≤ c₀ / 4 * t := mul_le_mul_of_nonneg_right hc1 ht0
    linarith
  have e5 : (2 : ℝ) ^ n * Real.exp (-10 * ((n : ℝ) / 4)) ≤ Real.exp (-(2 * c * t)) := by
    have h2 : (2 : ℝ) ^ n ≤ Real.exp n := by
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h3 n
        _ = Real.exp n := by
          rw [← Real.exp_nat_mul]
          simp
    calc (2 : ℝ) ^ n * Real.exp (-10 * ((n : ℝ) / 4))
        ≤ Real.exp n * Real.exp (-10 * ((n : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(3 / 2 * (n : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-(2 * c * t)) := hE _ (by linarith)
  have e6 : 25 * Real.exp (-(2 * c * t)) ≤ Real.exp (-(c * t)) := by
    have hct4 : 4 ≤ c * t := by
      rw [div_le_iff₀ hc0] at ht_ge
      linarith
    have h25 : (25 : ℝ) ≤ Real.exp (c * t) := by
      have h53 : (25 : ℝ) ≤ Real.exp 4 := by
        have h := exp_neg_four_le
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)] at h
        exact le_trans (by norm_num) h
      exact h53.trans (Real.exp_le_exp.2 hct4)
    have hsplit : Real.exp (-(2 * c * t)) = Real.exp (-(c * t)) * (Real.exp (c * t))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hpos := Real.exp_pos (c * t)
    have hpos2 := Real.exp_pos (-(c * t))
    have h1 : 25 * (Real.exp (c * t))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      exact h25
    nlinarith
  have hfin : -c * t = -(c * t) := by ring
  rw [hfin]
  linarith


end Anchors

end GraphLinear
