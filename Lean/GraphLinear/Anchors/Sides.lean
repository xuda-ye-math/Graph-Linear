import GraphLinear.Anchors.SideCfg
import GraphLinear.Anchors.MaskBad
import GraphLinear.Anchors.Splits
import GraphLinear.Anchors.CellsDecline

/-!
# The two sides are named (`anchors lem::success`)

From the probability bound of the naming procedure (the hypothesis `NamesDecline`): one
candidate side (`side_decline`), the side `i` summed over the candidate sides
(`batch_decline`), the sum of the four errors (`sides_decline_sum`), and the exports: the
procedure `Naming.sides` declines with probability at most `exp (-c n^(2/3))`
(`sides_decline_strong`), hence at most `exp (-c b^(j+2))` (`sides_decline`), a negligible
family on the class of the second main theorem (`sides_negligible`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::success` for one candidate side** (steps S2, S5-S8): for a set `S` of
`N ≥ n / 4` vertices, `N ≥ N₀`, `N ≥ a`, `N ≥ 2 d`, and `D > 4 (d + a)`,
`Pr(V_i = S, the tests pass, the naming declines) ≤ exp (-c N^(2/3)) Pr(V_i = S) +
exp (-10 N)`. -/
theorem side_decline {c₀ : ℝ} {N₀ : ℕ} (hnames : NamesDecline c₀ N₀) {D : ℝ}
    (hD : 4 * ((dAux : ℝ) + aMask) < D) {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hn : 2 ≤ n) (i : ℕ) {S : Finset (Fin n)} (hS : n ≤ 4 * #S) (hN : N₀ ≤ #S)
    (ha : aMask ≤ #S) :
    hetProb pe (SideFails S ∩ {G | sideSet G i = S}) ≤
      Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3)) * hetProb pe {G | sideSet G i = S} +
        Real.exp (-10 * #S) := by
  have hd0 : (0 : ℝ) ≤ (dAux : ℝ) := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ aMask := by unfold aMask; norm_num
  have hda : 2 * (dAux : ℝ) ≤ aMask := by
    have : (dAux : ℝ) = 2 ^ 20 := by norm_num [dAux]
    rw [this]
    unfold aMask
    norm_num
  have hN171 : 171 ≤ #S := by
    have : (171 : ℝ) ≤ #S := by unfold aMask at ha; linarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < #S := by
    have : (0 : ℕ) < #S := by omega
    exact_mod_cast this
  have hdS : 2 * dAux ≤ #S := by
    have : (2 * dAux : ℝ) ≤ #S := by linarith
    exact_mod_cast this
  have hnS : (n : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast hS
  have hα : 0 ≤ (dAux : ℝ) / #S ∧ (dAux : ℝ) / #S ≤ 1 :=
    ⟨div_nonneg hd0 hN0.le, (div_le_one hN0).2 (by linarith)⟩
  have hβ : 0 ≤ aMask / (#S : ℝ) ∧ aMask / (#S : ℝ) ≤ 1 :=
    ⟨div_nonneg ha0 hN0.le, (div_le_one hN0).2 ha⟩
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have hq' : layerBase ((dAux : ℝ) / #S) (aMask / #S) ≤ 4 * ((dAux : ℝ) + aMask) / n :=
    layerBase_le hd0 ha0 hN0 (by omega) hnS le_rfl
  have hlt : 4 * ((dAux : ℝ) + aMask) / n < D / n := div_lt_div_of_pos_right hD hn0
  have hq : layerBase ((dAux : ℝ) / #S) (aMask / #S) ≤ D / n := hq'.trans hlt.le
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hDn : D / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have := h.two_mul_le hn
    linarith
  have hq2 : layerBase ((dAux : ℝ) / #S) (aMask / #S) < 1 / 2 := by linarith
  have hθ : IsRates (rates ((dAux : ℝ) / #S) (aMask / #S) pe) := isRates_rates h hα hβ hq hq2
  have hrep : ∀ X : Set (Graph n), hetProb pe X =
      Trials.prob (rates ((dAux : ℝ) / #S) (aMask / #S) pe) {y | graphOf y ∈ X} :=
    hetProb_eq_prob_rates (by linarith) pe
  have hk : 1 ≤ #S / 512 + 1 := by omega
  have hkS : 128 * (#S / 512 + 1) ≤ #S := by omega
  rw [hrep, hrep]
  have hsub : {y : Bits n | graphOf y ∈ SideFails S ∩ {G | sideSet G i = S}} ⊆
      {y | graphOf y ∈ SideFails S ∧ GoodCfg S (cfg S y) ∧ sideSet (graphOf y) i = S} ∪
        {y | layerGraph Layer.mask y ∈ {M : Graph n | ¬ MaskGood (#S / 512 + 1) M}} := by
    rintro y ⟨hf, hs⟩
    by_cases hM : MaskGood (#S / 512 + 1) (layerGraph Layer.mask y)
    · exact Or.inl ⟨hf, goodCfg_of_maskGood hk hkS hf.1 hf.2.1 hM, hs⟩
    · exact Or.inr hM
  refine (prob_mono hθ hsub).trans ((prob_union_le hθ _ _).trans (add_le_add ?_ ?_))
  · exact side_good_le hnames hN hdS hθ i
  · rw [prob_mask]
    refine (mask_bad_le hβ.1 hβ.2 _).trans ?_
    refine mask_bad_exp (by omega) hS ha ?_
    have hk2 : #S ≤ 512 * (#S / 512 + 1) := by omega
    have hk3 : (#S : ℝ) ≤ 512 * ((#S / 512 + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
    unfold aMask
    nlinarith

/-- **`lem::success`, the naming of the side `i`** (the sum over the candidate sides,
step S3): for `D > 4 (d + a)`, `n ≥ 4 N₀`, `n ≥ 4 a`, the outer test passes, the tests of
the side `V_i` pass and its naming procedure declines with probability at most
`exp (-c (n/4)^(2/3)) + 2^n exp (-10 n / 4)`. -/
theorem batch_decline {c₀ : ℝ} {N₀ : ℕ} (hc₀ : 0 ≤ c₀) (hnames : NamesDecline c₀ N₀) {D : ℝ}
    (hD : 4 * ((dAux : ℝ) + aMask) < D) {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hn : 2 ≤ n) (hn₀ : 4 * N₀ ≤ n) (hna : 4 * aMask ≤ n) (i : ℕ) (hi : i < 2) :
    hetProb pe {G | OuterOK G ∧ G ∈ SideFails (sideSet G i)} ≤
      Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)) +
        2 ^ n * Real.exp (-10 * ((n : ℝ) / 4)) := by
  have hD0 : (0 : ℝ) ≤ D := by
    have h1 : (0 : ℝ) ≤ (dAux : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ aMask := by unfold aMask; norm_num
    linarith
  have hpe : IsProbs pe := h.isProbs hD0
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
  have key := hetProb_le_of_choice pe (fun G : Graph n => sideSet G i)
    {G | OuterOK G ∧ G ∈ SideFails (sideSet G i)}
    (ε := Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)))
    (fun S => if n ≤ 4 * #S then Real.exp (-10 * ((n : ℝ) / 4)) else 0) ?_
  · refine key.trans (add_le_add le_rfl ?_)
    have h1 : ∀ S ∈ (univ : Finset (Graph n)).image (fun G : Graph n => sideSet G i),
        (if n ≤ 4 * #S then Real.exp (-10 * ((n : ℝ) / 4)) else 0) ≤
          Real.exp (-10 * ((n : ℝ) / 4)) := by
      intro S _
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h2 : #((univ : Finset (Graph n)).image (fun G : Graph n => sideSet G i)) ≤ 2 ^ n := by
      refine (Finset.card_le_univ _).trans_eq ?_
      rw [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast h2
  · intro S
    by_cases hS : n ≤ 4 * #S
    · rw [ite_eq_left hS]
      have hsub : {G : Graph n | OuterOK G ∧ G ∈ SideFails (sideSet G i)} ∩
          {G | sideSet G i = S} ⊆ SideFails S ∩ {G | sideSet G i = S} := by
        rintro G ⟨⟨-, hG⟩, hGS⟩
        have hGS' : sideSet G i = S := hGS
        rw [hGS'] at hG
        exact ⟨hG, hGS⟩
      have hSn : (n : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast hS
      have hN : N₀ ≤ #S := by omega
      have ha : aMask ≤ #S := by linarith
      refine (hetProb_mono hpe hsub).trans ((side_decline hnames hD h hn i hS hN ha).trans ?_)
      have h1 : Real.exp (-c₀ * (#S : ℝ) ^ ((2 : ℝ) / 3)) ≤
          Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)) := by
        refine Real.exp_le_exp.2 ?_
        have h2 : ((n : ℝ) / 4) ^ ((2 : ℝ) / 3) ≤ (#S : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hn0 (by linarith) (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left h2 hc₀
        linarith
      have h4 : Real.exp (-10 * (#S : ℝ)) ≤ Real.exp (-10 * ((n : ℝ) / 4)) :=
        Real.exp_le_exp.2 (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (hetProb_nonneg hpe _)) h4
    · rw [ite_eq_right hS, add_zero]
      have hempty : {G : Graph n | OuterOK G ∧ G ∈ SideFails (sideSet G i)} ∩
          {G | sideSet G i = S} = ∅ := by
        ext G
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨ho, -⟩, hGS⟩
        exact hS (hGS ▸ outerOK_card' ho i hi)
      rw [hempty, hetProb_empty]
      exact mul_nonneg (Real.exp_pos _).le (hetProb_nonneg hpe _)

/-- `lem::success`, the explicit sum of the four errors. -/
theorem sides_decline_sum {c₀ : ℝ} {N₀ : ℕ} (hc₀ : 0 ≤ c₀) (hnames : NamesDecline c₀ N₀)
    {D₁ : ℝ} (hcells : ∀ D ≥ D₁, ∀ n ≥ 64, ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
      hetProb pe {G | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S} ≤
        Real.exp (-(n : ℝ)))
    {D : ℝ} (hD16 : 16 ≤ D) (hD₁ : D₁ ≤ D) (hD : 4 * ((dAux : ℝ) + aMask) < D)
    {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hn : 64 ≤ n) (hn₀ : 4 * N₀ ≤ n)
    (hna : 4 * aMask ≤ n) :
    hetProb pe {G | sides G = none} ≤
      4 * Real.exp (-((n : ℝ) / 10)) + 16 * Real.exp (-((n : ℝ) / 16)) + Real.exp (-(n : ℝ)) +
        2 * (Real.exp (-c₀ * ((n : ℝ) / 4) ^ ((2 : ℝ) / 3)) +
          2 ^ n * Real.exp (-10 * ((n : ℝ) / 4))) := by
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hpe : IsProbs pe := h.isProbs hD0
  have hn2 : 2 ≤ n := by omega
  have hsub : {G : Graph n | sides G = none} ⊆
      (({G | ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ∪
        {G | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S}) ∪
        {G | OuterOK G ∧ G ∈ SideFails (sideSet G 0)}) ∪
        {G | OuterOK G ∧ G ∈ SideFails (sideSet G 1)} := by
    intro G hG
    have hG' : sides G = none := hG
    rw [sides_eq_none_iff] at hG'
    by_cases ho : OuterOK G
    · obtain ⟨i, hi, hcase⟩ := hG'.resolve_left (not_not.2 ho)
      have hi' : i = 0 ∨ i = 1 := by omega
      by_cases hs : SizesOK G (sideSet G i)
      · by_cases hc : CellsOK G (sideSet G i)
        · have hb := (hcase.resolve_left (not_not.2 hs)).resolve_left (not_not.2 hc)
          rcases hi' with rfl | rfl
          · exact Or.inl (Or.inr ⟨ho, hs, hc, hb⟩)
          · exact Or.inr ⟨ho, hs, hc, hb⟩
        · exact Or.inl (Or.inl (Or.inr ⟨sideSet G i, outerOK_card' ho i hi, hs, hc⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, hs⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ho)))
  have hP := parities hD16 hn2 h
  have hC := hcells D hD₁ n hn pe h
  have hB0 := batch_decline hc₀ hnames hD h hn2 hn₀ hna 0 (by norm_num)
  have hB1 := batch_decline hc₀ hnames hD h hn2 hn₀ hna 1 (by norm_num)
  refine (hetProb_mono hpe hsub).trans ?_
  refine (hetProb_union_le hpe _ _).trans ?_
  have h3 := hetProb_union_le hpe
    ({G | ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ∪
      {G | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S})
    {G | OuterOK G ∧ G ∈ SideFails (sideSet G 0)}
  have h4 := hetProb_union_le hpe
    {G | ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i)}
    {G | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S}
  linarith

/-- **anchors lem::success, the true rate** (from the naming probability): there are
`D₀`, `c > 0` and `N₁` such that for every `D ≥ D₀`, every `n ≥ N₁` and every family of edge
probabilities in `[D / n, 1 - D / n]`, the procedure `Naming.sides` declines with probability
at most `exp (-c n^(2/3))`. (On success each side has at least `η n / 4` names:
`Naming.sides_names_card`, deterministic.) -/
theorem sides_decline_strong (hnames : ∃ c > 0, ∃ N₀, NamesDecline c N₀) :
    ∃ D₀ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ D ≥ D₀, ∀ n ≥ N₁, ∀ pe : Sym2 (Fin n) → ℝ,
      HetRange D n pe →
      hetProb pe {G | sides G = none} ≤ Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨c₀, hc₀, N₀, hN⟩ := hnames
  obtain ⟨D₁, -, hcells⟩ := cells_decline
  obtain ⟨c, hc, N₁, harith⟩ := sides_sum_arith hc₀
  obtain ⟨Na, hNa⟩ := exists_nat_ge (4 * aMask)
  refine ⟨max (max 16 D₁) (4 * ((dAux : ℝ) + aMask) + 1), c, hc,
    max (max N₁ 64) (max (4 * N₀) Na), fun D hD n hn pe h => ?_⟩
  have h16 : (16 : ℝ) ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD1 : D₁ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDa : 4 * ((dAux : ℝ) + aMask) < D :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hD)
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn64 : 64 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 4 * N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hna : 4 * aMask ≤ n := by
    have : Na ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact hNa.trans (by exact_mod_cast this)
  exact (sides_decline_sum hc₀.le hN hcells h16 hD1 hDa h hn64 hn0 hna).trans (harith n hn1)

/-- **anchors lem::success** (obtaining two ordered sets): the
two induced naming attempts succeed except with negligible probability, uniformly over the
range, for every exponent `j`. -/
theorem sides_decline (hnames : ∃ c > 0, ∃ N₀, NamesDecline c N₀) (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ,
      HetRange D n pe →
      hetProb pe {G | sides G = none} ≤ Real.exp (-c * (Scales.b n : ℝ) ^ (j + 2)) := by
  obtain ⟨D₀, c, hc, N₁, hs⟩ := sides_decline_strong hnames
  obtain ⟨N₂, hN₂⟩ := Scales.exists_b_pow_le (2 * (j + 2))
  refine ⟨D₀, fun D hD => ⟨c, hc, max N₁ (max N₂ 1), fun n hn pe h => ?_⟩⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine (hs D hD n hn1 pe h).trans (Real.exp_le_exp.2 ?_)
  have hb : ((Scales.b n : ℝ) ^ (j + 2)) ^ 2 ≤ n := by
    rw [← pow_mul, mul_comm]
    exact hN₂ n hn2
  have h1 : (Scales.b n : ℝ) ^ (j + 2) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have h2 : √(n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
  linarith

/-- **anchors lem::success** as a negligible family on the class of the second main theorem
(the form consumed by `components thm::independent`). -/
theorem sides_negligible (hnames : ∃ c > 0, ∃ N₀, NamesDecline c N₀) (j : ℕ) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀,
      Negligible j (IndepRange D) fun n pe => hetProb (pe n) {G : Graph n | sides G = none} := by
  obtain ⟨D₀, h⟩ := sides_decline hnames j
  exact ⟨D₀, fun D hD => negligible_of_forall_het (S := fun n => {G : Graph n | sides G = none})
    (h D hD)⟩

end Anchors

end GraphLinear
