import GraphLinear.Anchors.Layers
import GraphLinear.Trials.Counts
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Cuts, the sum over the cuts and the entropy gaps (`anchors lem::parities`)

The cut of a set `U` of vertices: the positions incident to an odd number of the vertices of
`U` (`cutPos`), for neighbourhoods the pairs with one end in `U` (`cutPairs`). If every cut has
at least `(n / 8) min (|U|, |X| - |U|)` pairs and `|1 - 2 p_e| ≤ exp (-2 D / n)`, then
`2^(-|X|) ∑_U ∏_{e ∈ cut U} |1 - 2 p_e| ≤ 2^(1 - |X|) exp (|X| e^(-D/4))` (`parity_sum_le`). The
sides `V_0`, `V_1` as parity sets, the outer test, the entropy gaps `ln 2 - H(1/4)` and
`ln 2 - H(1/10)` with their numerical bounds (`gapOuter_ge`, `gapInner_ge`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The positions incident to an odd number of the vertices of `U` (the cut of `U`). -/
noncomputable def cutPos {ι κ : Type*} [Fintype ι] (inc : κ → Finset ι) (U : Finset κ) :
    Finset ι :=
  univ.filter fun i => Odd #(U.filter fun v => i ∈ inc v)

/-- The number of successes among the trials of `s'` depends only on the trials of `s ⊇ s'`. -/
theorem count_detBy {ι : Type*} {s s' : Finset ι} (h : s' ⊆ s) :
    DetBy (↑s : Set ι) (Trials.count s') := by
  intro x y hxy
  unfold Trials.count
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [hxy i (Finset.mem_coe.2 (h hi))]

/-- The pairs joined to an odd number of the vertices of `U` by the neighbourhoods `Y`: the
pairs `{v, u}`, `u ∈ Y v`, counted once for every `v ∈ U`. For the neighbourhoods inside a set
or across a split these are the allowed pairs with exactly one end in `U`. -/
noncomputable def cutPairs (Y : Fin n → Finset (Fin n)) (U : Finset (Fin n)) :
    Finset (Pair n) :=
  univ.filter fun e => Odd #(U.filter fun v => ∃ u ∈ Y v, e.1 = s(v, u))

/-- **`lem::parities`, the sum over the cuts** ("sum by the smaller side"): if every cut has
at least `(n / 8) min (|U|, |X| - |U|)` pairs, then, since `|1 - 2 p_e| ≤ exp (-2 D / n)`,
`2^(-|X|) ∑_U ∏_{e ∈ cut U} |1 - 2 p_e| ≤ 2^(1 - |X|) (1 + e^(-D/4))^|X| ≤
2^(1 - |X|) exp (|X| e^(-D/4))`. -/
theorem parity_sum_le {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) (X : Finset (Fin n)) (Y : Fin n → Finset (Fin n))
    (hcut : ∀ U ⊆ X, n * min #U (#X - #U) ≤ 8 * #(cutPairs Y U)) :
    (1 / 2 : ℝ) ^ #X * ∑ U ∈ X.powerset, ∏ e ∈ cutPairs Y U, |1 - 2 * pe e.1| ≤
      2 * (1 / 2) ^ #X * Real.exp (#X * Real.exp (-D / 4)) := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h2D : 2 * D ≤ n := h.two_mul_le hn
  have hρ0 : 0 ≤ 1 - 2 * D / n := by
    rw [sub_nonneg, div_le_one hn0]
    exact h2D
  have hρ1 : 1 - 2 * D / n ≤ Real.exp (-(2 * D / n)) := Real.one_sub_le_exp_neg _
  have e2 : 2 * D / n = 2 * (D / n) := mul_div_assoc 2 D (n : ℝ)
  have habs : ∀ e : Pair n, |1 - 2 * pe e.1| ≤ 1 - 2 * D / n := by
    intro e
    have he := h e.1 e.2
    rw [abs_le]
    constructor <;> linarith [he.1, he.2]
  have hx1 : Real.exp (-D / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 ≤ Real.exp (-D / 4) := (Real.exp_pos _).le
  have hterm : ∀ U ∈ X.powerset, ∏ e ∈ cutPairs Y U, |1 - 2 * pe e.1| ≤
      Real.exp (-D / 4) ^ #U * 1 ^ (#X - #U) + 1 ^ #U * Real.exp (-D / 4) ^ (#X - #U) := by
    intro U hU
    have hUX := Finset.mem_powerset.1 hU
    have h1 : ∏ e ∈ cutPairs Y U, |1 - 2 * pe e.1| ≤ (1 - 2 * D / n) ^ #(cutPairs Y U) := by
      refine (Finset.prod_le_prod₀ (fun e _ => abs_nonneg _) (fun e _ => habs e)).trans_eq ?_
      rw [Finset.prod_const]
    have h2 : (1 - 2 * D / n) ^ #(cutPairs Y U) ≤
        Real.exp (-(2 * D / n)) ^ #(cutPairs Y U) := pow_le_pow_left₀ hρ0 hρ1 _
    rw [← Real.exp_nat_mul] at h2
    have hc' : (n : ℝ) * ((min #U (#X - #U) : ℕ) : ℝ) ≤ 8 * (#(cutPairs Y U) : ℝ) := by
      exact_mod_cast hcut U hUX
    have h3 : Real.exp (↑(#(cutPairs Y U)) * -(2 * D / n)) ≤
        Real.exp (-D / 4) ^ (min #U (#X - #U)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 : ((min #U (#X - #U) : ℕ) : ℝ) * (D / 4) ≤
          (#(cutPairs Y U) : ℝ) * (2 * D / n) := by
        rw [show (#(cutPairs Y U) : ℝ) * (2 * D / n) =
          (8 * (#(cutPairs Y U) : ℝ)) * (D / 4) / n by ring, le_div_iff₀ hn0]
        nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ D / 4 by linarith)]
      linarith
    have h4 : Real.exp (-D / 4) ^ (min #U (#X - #U)) ≤
        Real.exp (-D / 4) ^ #U * 1 ^ (#X - #U) + 1 ^ #U * Real.exp (-D / 4) ^ (#X - #U) := by
      rw [one_pow, one_pow, mul_one, one_mul]
      rcases le_total #U (#X - #U) with hle | hle
      · rw [min_eq_left hle]
        linarith [pow_nonneg hx0 (#X - #U)]
      · rw [min_eq_right hle]
        linarith [pow_nonneg hx0 #U]
    exact h1.trans (h2.trans (h3.trans h4))
  have hsum : ∑ U ∈ X.powerset, (Real.exp (-D / 4) ^ #U * 1 ^ (#X - #U) +
      1 ^ #U * Real.exp (-D / 4) ^ (#X - #U)) = 2 * (1 + Real.exp (-D / 4)) ^ #X := by
    rw [Finset.sum_add_distrib, Finset.sum_pow_mul_eq_add_pow, Finset.sum_pow_mul_eq_add_pow]
    ring
  have hexp : (1 + Real.exp (-D / 4)) ^ #X ≤ Real.exp (#X * Real.exp (-D / 4)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (Real.exp (-D / 4))]) _
  calc (1 / 2 : ℝ) ^ #X * ∑ U ∈ X.powerset, ∏ e ∈ cutPairs Y U, |1 - 2 * pe e.1|
      ≤ (1 / 2 : ℝ) ^ #X * (2 * (1 + Real.exp (-D / 4)) ^ #X) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq hsum) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ #X * (2 * Real.exp (#X * Real.exp (-D / 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
    _ = 2 * (1 / 2) ^ #X * Real.exp (#X * Real.exp (-D / 4)) := by ring

/-- A vertex is not its own neighbour. -/
theorem nbrCount_erase (G : Graph n) (S : Finset (Fin n)) (v : Fin n) :
    nbrCount G (S.erase v) v = nbrCount G S v := by
  unfold nbrCount
  congr 1
  ext u
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, hu⟩, h⟩
    exact ⟨hu, h⟩
  · rintro ⟨hu, h⟩
    exact ⟨⟨fun huv => G.ne_of_adj h huv.symm, hu⟩, h⟩

/-- The side `V_0` is the set of the vertices of even degree: `sideA` of the whole vertex
set. -/
theorem sideSet_zero_eq (G : Graph n) : sideSet G 0 = sideA G univ := by
  ext v
  rw [sideSet, mem_filter, sideA, mem_filter, sideOf]
  have e : nbrCount G univ v = deg G v := rfl
  rw [e, Nat.even_iff]

/-- The side `V_1` is the complement of `V_0`. -/
theorem sideSet_one_eq (G : Graph n) : sideSet G 1 = (sideSet G 0)ᶜ := by
  ext v
  rw [mem_compl, sideSet, mem_filter, sideSet, mem_filter, sideOf]
  simp only [mem_univ, true_and]
  omega

/-- On the outer test both sides have at least `n / 4` vertices. -/
theorem outerOK_card' {G : Graph n} (ho : OuterOK G) (i : ℕ) (hi : i < 2) :
    n ≤ 4 * #(sideSet G i) := by
  have ho' : n ≤ 4 * min #(sideSet G 0) #(sideSet G 1) := ho
  have h0 := min_le_left #(sideSet G 0) #(sideSet G 1)
  have h1 := min_le_right #(sideSet G 0) #(sideSet G 1)
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl <;> omega

/-- The pairs inside one part of a split are not crossing pairs. -/
theorem crossBlock_self_le_compl {X₀ X : Finset (Fin n)} (hX : X = X₀ ∨ X = X₀ᶜ) :
    crossBlock X X ≤ (crossBlock X₀ X₀ᶜ)ᶜ := by
  intro u w huw
  rw [crossBlock_adj_iff] at huw
  have hu : u ∈ X := by
    rcases huw.1 with h' | h'
    · exact h'.1
    · exact h'.2
  have hw : w ∈ X := by
    rcases huw.1 with h' | h'
    · exact h'.2
    · exact h'.1
  rw [SimpleGraph.compl_adj, crossBlock_adj_iff]
  refine ⟨huw.2, fun h' => ?_⟩
  rcases hX with rfl | rfl
  · rcases h'.1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact (Finset.mem_compl.1 h2) hw
    · exact (Finset.mem_compl.1 h2) hu
  · rcases h'.1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (Finset.mem_compl.1 hu) h1
    · exact (Finset.mem_compl.1 hw) h1

/-- The entropy gap of the outer test: `ln 2 - H(1/4) = 0.1308...`. -/
noncomputable def gapOuter : ℝ := Real.log 2 - Real.binEntropy (1 / 4)

/-- The entropy gap of the inner tests: `ln 2 - H(1/10) = 0.3681...`. -/
noncomputable def gapInner : ℝ := Real.log 2 - Real.binEntropy (1 / 10)

/-- The arithmetic of a union over the unbalanced classes: `2 exp (N H) · 2^(1 - N) exp (N x)
= 4 exp (-N (ln 2 - H - x))`. -/
theorem class_arith (N : ℕ) (Hh x : ℝ) :
    2 * Real.exp (N * Hh) * (2 * (1 / 2) ^ N * Real.exp (N * x)) =
      4 * Real.exp (-(N * (Real.log 2 - Hh - x))) := by
  have hhalf : (1 / 2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
    have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hhalf, show 2 * Real.exp (N * Hh) * (2 * Real.exp (-(N * Real.log 2)) * Real.exp (N * x)) =
    4 * (Real.exp (N * Hh) * Real.exp (-(N * Real.log 2)) * Real.exp (N * x)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The size test of a set reads only the pairs inside the set. -/
theorem sizesOK_determinedBy (S : Finset (Fin n)) :
    DeterminedBy (crossBlock S S) fun G : Graph n => SizesOK G S := by
  intro G H hGH
  have hAB := sideA_congr (G := G) (G' := H) (S := S) fun v hv => by
    rw [nbrCount_congr_adj fun u hu => Names.adj_iff_of_inf_crossBlock hGH hv hu]
  show SizesOK G S = SizesOK H S
  unfold SizesOK
  rw [hAB.1, hAB.2]

/-- `ln 3 ≥ (19 / 12) ln 2`, from `3^12 ≥ 2^19`. -/
theorem log_three_ge : 19 * Real.log 2 ≤ 12 * Real.log 3 := by
  have h := Real.log_le_log (show (0 : ℝ) < 2 ^ 19 by positivity)
    (show (2 : ℝ) ^ 19 ≤ 3 ^ 12 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  exact h

/-- `e^(-4) ≤ 0.0189`. -/
theorem exp_neg_four_le : Real.exp (-4) ≤ 0.0189 := by
  have h5 := Real.exp_one_gt_d9
  have h6 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h7 : (53 : ℝ) ≤ Real.exp 4 := by
    rw [h6]
    calc (53 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [Real.exp_neg]
  calc (Real.exp 4)⁻¹ ≤ (53 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
    _ ≤ 0.0189 := by norm_num

/-- The numbers of the outer test: `ln 2 - H(1/4) - e^(-4) = 0.1125... ≥ 1/10`. -/
theorem gapOuter_ge : (1 : ℝ) / 10 ≤ gapOuter - Real.exp (-4) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have h3 := log_three_ge
  have he := exp_neg_four_le
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have eH : Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    unfold Real.binEntropy
    rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, show (1 - (1 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), e4]
    ring
  unfold gapOuter
  rw [eH]
  linarith

/-- The numbers of the inner tests: `(ln 2 - H(1/10)) / 4 - (5/4) e^(-4) = 0.0691... ≥ 1/16`. -/
theorem gapInner_ge : (1 : ℝ) / 16 ≤ gapInner / 4 - 5 / 4 * Real.exp (-4) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have h3 := log_three_ge
  have he := exp_neg_four_le
  have h5 : 3 * Real.log 5 ≤ 7 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 5 ^ 3 by positivity)
      (show (5 : ℝ) ^ 3 ≤ 2 ^ 7 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have e10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have eH : Real.binEntropy (1 / 10) = Real.log 2 + Real.log 5 - 9 / 5 * Real.log 3 := by
    unfold Real.binEntropy
    rw [show ((1 : ℝ) / 10)⁻¹ = 10 by norm_num, show (1 - (1 : ℝ) / 10)⁻¹ = 10 / 9 by norm_num,
      Real.log_div (by norm_num) (by norm_num), e10, e9]
    ring
  unfold gapInner
  rw [eH]
  linarith

end Anchors

end GraphLinear
