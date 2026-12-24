import GraphLinear.Anchors.Parities
import GraphLinear.Anchors.CutBounds
import GraphLinear.Anchors.MaskBound

/-!
# Balanced parity classes (`anchors lem::parities`)

The probability of one prescribed parity vector of a system of neighbourhoods with large cuts
(`parity_atom`), its two instances for the pairs inside a set (`sideA_atom`, `side_atom`) and for
the crossing pairs of a split (`split_given_inside_le`), and the union bounds over the small
classes: the outer split (`outer_decline`), the inner split of a fixed set (`sizes_fixed_le`),
the inner splits of both sides (`inner_decline`), and `parities`: both outer classes and all four
inner classes are large except with probability `4 exp (-n / 10) + 16 exp (-n / 16)`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::parities`, the probability of one parity vector** (the estimate
`2^(1 - s) exp (s e^(-D/4))`), for a system of neighbourhoods whose cuts are
large, given the pairs outside the block. -/
theorem parity_atom {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) (X : Finset (Fin n)) (Y : Fin n → Finset (Fin n)) (hY : ∀ v ∈ X, v ∉ Y v)
    (K : Graph n) (hK : ∀ v ∈ X, ∀ u ∈ Y v, K.Adj v u) (t : Graph n → Fin n → Bool)
    (ht : DeterminedBy Kᶜ t) {A : Set (Graph n)} (hA : DeterminedBy Kᶜ (· ∈ A))
    (hcut : ∀ U ⊆ X, n * min #U (#X - #U) ≤ 8 * #(cutPairs Y U)) :
    hetProb pe ({G | ∀ v ∈ X, (Odd (nbrCount G (Y v) v) ↔ t G v = true)} ∩ A) ≤
      2 * (1 / 2) ^ #X * Real.exp (#X * Real.exp (-D / 4)) * hetProb pe A := by
  have hpe : IsProbs pe := h.isProbs hD
  refine (hetProb_parity_inter_le hpe X Y hY K hK t ht hA).trans ?_
  exact mul_le_mul_of_nonneg_right (parity_sum_le h hD hn X Y hcut) (hetProb_nonneg hpe A)

/-- **`lem::parities`, one inner parity vector** (step P2 for the pairs inside `S`,
`n ≤ 4 |S|`): a prescribed set `A₀` of the vertices of even degree in `G[S]` has probability at
most `2^(1 - |S|) exp (|S| e^(-D/4))`. -/
theorem sideA_atom {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : n ≤ 4 * #S) (A₀ : Finset (Fin n)) :
    hetProb pe {G | sideA G S = A₀} ≤
      2 * (1 / 2) ^ #S * Real.exp (#S * Real.exp (-D / 4)) := by
  have hpe : IsProbs pe := h.isProbs hD
  have key := parity_atom h hD hn S (fun v => S.erase v) (fun v _ => by simp)
    (crossBlock S S) (fun v hv u hu => crossBlock_adj_iff.2
      ⟨Or.inl ⟨hv, (mem_erase.1 hu).2⟩, (mem_erase.1 hu).1.symm⟩)
    (fun _ v => decide (v ∉ A₀)) (fun _ _ _ => rfl) (A := Set.univ) (fun _ _ _ => rfl)
    (cut_inside hS)
  rw [hetProb_univ, mul_one] at key
  refine (hetProb_mono hpe ?_).trans key
  intro G hG
  refine ⟨fun v hv => ?_, Set.mem_univ _⟩
  have hA : v ∈ sideA G S ↔ v ∈ A₀ := by
    have hG' : sideA G S = A₀ := hG
    rw [hG']
  rw [nbrCount_erase, decide_eq_true_eq, ← hA, ← Nat.not_even_iff_odd]
  simp [sideA, hv]

/-- **`lem::parities`, one outer parity vector** (step P2 with `s = n`): a prescribed side
`V_0 = X₀` has probability at most `2^(1 - n) exp (n e^(-D/4))`. -/
theorem side_atom {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) (X₀ : Finset (Fin n)) :
    hetProb pe {G | sideSet G 0 = X₀} ≤ 2 * (1 / 2) ^ n * Real.exp (n * Real.exp (-D / 4)) := by
  have key := sideA_atom h hD hn (S := univ) (by rw [card_univ, Fintype.card_fin]; omega) X₀
  rw [card_univ, Fintype.card_fin] at key
  simpa only [sideSet_zero_eq] using key

/-- **`lem::parities`, step P6**: given both induced graphs, the split `V_0 = X₀` is realized
iff the crossing degrees have a prescribed parity vector; inside every event `A` that does not
depend on the crossing pairs, its conditional probability is at most
`2^(1 - n) exp (n e^(-D/4))` (step P2 for the crossing pairs, with `cut_cross`). -/
theorem split_given_inside_le {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hD : 0 ≤ D) (hn : 2 ≤ n) {X₀ : Finset (Fin n)} (h0 : n ≤ 4 * #X₀) (h1 : n ≤ 4 * #X₀ᶜ)
    {A : Set (Graph n)} (hA : DeterminedBy (crossBlock X₀ X₀ᶜ)ᶜ (· ∈ A)) :
    hetProb pe ({G | sideSet G 0 = X₀} ∩ A) ≤
      2 * (1 / 2) ^ n * Real.exp (n * Real.exp (-D / 4)) * hetProb pe A := by
  have hpe : IsProbs pe := h.isProbs hD
  have hY : ∀ v ∈ (univ : Finset (Fin n)), v ∉ (if v ∈ X₀ then X₀ᶜ else X₀) := by
    intro v _
    by_cases hv : v ∈ X₀
    · rw [ite_eq_left hv]
      exact fun h' => (Finset.mem_compl.1 h') hv
    · rw [ite_eq_right hv]
      exact hv
  have hK : ∀ v ∈ (univ : Finset (Fin n)), ∀ u ∈ (if v ∈ X₀ then X₀ᶜ else X₀),
      (crossBlock X₀ X₀ᶜ).Adj v u := by
    intro v _ u hu
    rw [crossBlock_adj_iff]
    by_cases hv : v ∈ X₀
    · rw [ite_eq_left hv] at hu
      exact ⟨Or.inl ⟨hv, hu⟩, fun h' => (Finset.mem_compl.1 hu) (h' ▸ hv)⟩
    · rw [ite_eq_right hv] at hu
      exact ⟨Or.inr ⟨hu, Finset.mem_compl.2 hv⟩, fun h' => hv (h' ▸ hu)⟩
  have ht : DeterminedBy (crossBlock X₀ X₀ᶜ)ᶜ (fun (G : Graph n) (v : Fin n) =>
      decide ((v ∉ X₀) ↔ ¬ Odd (nbrCount G (if v ∈ X₀ then X₀ else X₀ᶜ) v))) := by
    intro G H hGH
    funext v
    have hX : (if v ∈ X₀ then X₀ else X₀ᶜ) = X₀ ∨ (if v ∈ X₀ then X₀ else X₀ᶜ) = X₀ᶜ := by
      by_cases hv : v ∈ X₀
      · exact Or.inl (ite_eq_left hv)
      · exact Or.inr (ite_eq_right hv)
    have hvX : v ∈ (if v ∈ X₀ then X₀ else X₀ᶜ) := by
      by_cases hv : v ∈ X₀
      · rw [ite_eq_left hv]
        exact hv
      · rw [ite_eq_right hv]
        exact Finset.mem_compl.2 hv
    have e : nbrCount G (if v ∈ X₀ then X₀ else X₀ᶜ) v =
        nbrCount H (if v ∈ X₀ then X₀ else X₀ᶜ) v := by
      refine nbrCount_congr_adj fun u hu => ?_
      by_cases hvu : v = u
      · subst hvu
        simp
      · exact adj_iff_of_inf_eq hGH
          (crossBlock_self_le_compl hX (crossBlock_adj_iff.2 ⟨Or.inl ⟨hvX, hu⟩, hvu⟩))
    show decide _ = decide _
    rw [e]
  have key := parity_atom h hD hn univ (fun v => if v ∈ X₀ then X₀ᶜ else X₀) hY
    (crossBlock X₀ X₀ᶜ) hK _ ht hA (cut_cross h0 h1)
  rw [Finset.card_univ, Fintype.card_fin] at key
  refine (hetProb_mono hpe ?_).trans key
  rintro G ⟨hG, hGA⟩
  refine ⟨fun v _ => ?_, hGA⟩
  have hG' : sideSet G 0 = X₀ := hG
  have hside : deg G v % 2 = 0 ↔ v ∈ X₀ := by
    rw [← hG', sideSet, Finset.mem_filter]
    simp [sideOf]
  have hdeg := nbrCount_add_compl G X₀ v
  rw [decide_eq_true_eq, Nat.odd_iff, Nat.odd_iff]
  by_cases hv : v ∈ X₀
  · rw [ite_eq_left hv, ite_eq_left hv]
    have h2 := hside.2 hv
    simp only [hv, not_true_eq_false, false_iff, not_not]
    omega
  · rw [ite_eq_right hv, ite_eq_right hv]
    have h2 : ¬ deg G v % 2 = 0 := fun h' => hv (hside.1 h')
    simp only [hv, not_false_eq_true, true_iff]
    omega

/-- **`lem::parities`, step P4 (the outer split)**: `Pr(min |V_i| < n / 4) ≤
2 exp (n H(1/4)) · 2^(1 - n) exp (n e^(-D/4)) = 4 exp (-n (ln 2 - H(1/4) - e^(-D/4)))`. -/
theorem outer_decline {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) :
    hetProb pe {G | ¬ OuterOK G} ≤ 4 * Real.exp (-(n * (gapOuter - Real.exp (-D / 4)))) := by
  have hpe : IsProbs pe := h.isProbs hD
  have hF₁ := card_small_subsets_le (univ : Finset (Fin n)) (α := 1 / 4) (by norm_num)
    (by norm_num)
  rw [Finset.card_univ, Fintype.card_fin] at hF₁
  generalize hF : ((univ : Finset (Fin n)).powerset.filter
      fun U => (#U : ℝ) ≤ 1 / 4 * (n : ℝ)) = F₁ at hF₁
  have hmem : ∀ U : Finset (Fin n), 4 * #U < n → U ∈ F₁ := by
    intro U hU
    rw [← hF]
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    have : (4 * #U : ℝ) ≤ n := by exact_mod_cast hU.le
    linarith
  have hsub : {G : Graph n | ¬ OuterOK G} ⊆
      ⋃ X₀ ∈ F₁ ∪ F₁.image compl, {G | sideSet G 0 = X₀} := by
    intro G hG
    refine Set.mem_iUnion₂.2 ⟨sideSet G 0, ?_, rfl⟩
    have hG' : ¬ n ≤ 4 * min #(sideSet G 0) #(sideSet G 1) := hG
    rw [Finset.mem_union]
    by_cases h0 : 4 * #(sideSet G 0) < n
    · exact Or.inl (hmem _ h0)
    · right
      have h1 : 4 * #(sideSet G 1) < n := by
        rcases le_total #(sideSet G 0) #(sideSet G 1) with hle | hle
        · rw [min_eq_left hle] at hG'
          omega
        · rw [min_eq_right hle] at hG'
          omega
      refine Finset.mem_image.2 ⟨sideSet G 1, hmem _ h1, ?_⟩
      rw [sideSet_one_eq, compl_compl]
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  refine (Finset.sum_le_sum fun X₀ _ => side_atom h hD hn X₀).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (#(F₁ ∪ F₁.image compl) : ℝ) ≤ 2 * Real.exp (n * Real.binEntropy (1 / 4)) := by
    have h1 : #(F₁ ∪ F₁.image compl) ≤ #F₁ + #F₁ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h2 : (#(F₁ ∪ F₁.image compl) : ℝ) ≤ #F₁ + #F₁ := by exact_mod_cast h1
    linarith
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  unfold gapOuter
  exact class_arith n _ _

/-- **`lem::parities`, step P5 (the inner split of a fixed side)**: for a fixed set `S` of
`N ≥ n / 4` vertices, `Pr(min (|A|, |B|) < N / 10) ≤ 4 exp (-N (ln 2 - H(1/10) - e^(-D/4)))`. -/
theorem sizes_fixed_le {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : n ≤ 4 * #S) :
    hetProb pe {G | ¬ SizesOK G S} ≤
      4 * Real.exp (-(#S * (gapInner - Real.exp (-D / 4)))) := by
  have hpe : IsProbs pe := h.isProbs hD
  have hF₁ := card_small_subsets_le S (α := 1 / 10) (by norm_num) (by norm_num)
  generalize hF : (S.powerset.filter fun U => (#U : ℝ) ≤ 1 / 10 * #S) = F₁ at hF₁
  have hmem : ∀ U : Finset (Fin n), U ⊆ S → 10 * #U < #S → U ∈ F₁ := by
    intro U hUS hU
    rw [← hF]
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hUS, ?_⟩
    have : (10 * #U : ℝ) ≤ #S := by exact_mod_cast hU.le
    linarith
  have hsub : {G : Graph n | ¬ SizesOK G S} ⊆
      ⋃ A₀ ∈ F₁ ∪ F₁.image (fun U => S \ U), {G | sideA G S = A₀} := by
    intro G hG
    refine Set.mem_iUnion₂.2 ⟨sideA G S, ?_, rfl⟩
    have hG' : ¬ #S ≤ 10 * min #(sideA G S) #(sideB G S) := hG
    rw [Finset.mem_union]
    by_cases h0 : 10 * #(sideA G S) < #S
    · exact Or.inl (hmem _ (Finset.filter_subset _ _) h0)
    · right
      have h1 : 10 * #(sideB G S) < #S := by
        rcases le_total #(sideA G S) #(sideB G S) with hle | hle
        · rw [min_eq_left hle] at hG'
          omega
        · rw [min_eq_right hle] at hG'
          omega
      refine Finset.mem_image.2 ⟨sideB G S, hmem _ (Finset.filter_subset _ _) h1, ?_⟩
      ext v
      simp only [mem_sdiff, sideA, sideB, mem_filter]
      tauto
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  refine (Finset.sum_le_sum fun A₀ _ => sideA_atom h hD hn hS A₀).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (#(F₁ ∪ F₁.image (fun U => S \ U)) : ℝ) ≤
      2 * Real.exp (#S * Real.binEntropy (1 / 10)) := by
    have h1 : #(F₁ ∪ F₁.image (fun U => S \ U)) ≤ #F₁ + #F₁ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h2 : (#(F₁ ∪ F₁.image (fun U => S \ U)) : ℝ) ≤ #F₁ + #F₁ := by exact_mod_cast h1
    linarith
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  unfold gapInner
  exact class_arith #S _ _

/-- **`lem::parities`, the inner splits** (steps P5, P6 and the sum over the at most `2^n`
splits and the two sides): `Pr(both |V_i| ≥ n / 4 and some inner class is too small) ≤
2 · 2^n · 2^(1 - n) exp (n x) · 4 exp (-(n / 4) (γ - x)) = 16 exp (-n (γ / 4 - 5 x / 4))`,
`γ = ln 2 - H(1/10)`, `x = e^(-D/4) ≤ γ`. -/
theorem inner_decline {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D)
    (hn : 2 ≤ n) (hx : Real.exp (-D / 4) ≤ gapInner) :
    hetProb pe {G | OuterOK G ∧ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ≤
      16 * Real.exp (-(n * (gapInner / 4 - 5 / 4 * Real.exp (-D / 4)))) := by
  have hpe : IsProbs pe := h.isProbs hD
  -- one split and one part
  have hterm : ∀ X₀ X : Finset (Fin n), n ≤ 4 * #X₀ → n ≤ 4 * #X₀ᶜ → (X = X₀ ∨ X = X₀ᶜ) →
      hetProb pe ({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X}) ≤
        2 * (1 / 2) ^ n * Real.exp (n * Real.exp (-D / 4)) *
          (4 * Real.exp (-((n : ℝ) / 4 * (gapInner - Real.exp (-D / 4))))) := by
    intro X₀ X h0 h1 hX
    have hXn : n ≤ 4 * #X := by
      rcases hX with rfl | rfl <;> assumption
    have hdet : DeterminedBy (crossBlock X₀ X₀ᶜ)ᶜ
        (fun G : Graph n => G ∈ {G : Graph n | ¬ SizesOK G X}) := by
      have h3 : DeterminedBy (crossBlock X X) (fun G : Graph n => ¬ SizesOK G X) := by
        intro G H hGH
        show (¬ SizesOK G X) = (¬ SizesOK H X)
        rw [show SizesOK G X = SizesOK H X from sizesOK_determinedBy X G H hGH]
      exact h3.mono (crossBlock_self_le_compl hX)
    refine (split_given_inside_le h hD hn h0 h1 hdet).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sizes_fixed_le h hD hn hXn).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hXr : (n : ℝ) / 4 ≤ #X := by
      have : (n : ℝ) ≤ 4 * #X := by exact_mod_cast hXn
      linarith
    have hg : 0 ≤ gapInner - Real.exp (-D / 4) := by linarith
    have := mul_le_mul_of_nonneg_right hXr hg
    linarith
  have hsub : {G : Graph n | OuterOK G ∧ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ⊆
      ⋃ X₀ ∈ (univ : Finset (Finset (Fin n))).filter (fun X₀ => n ≤ 4 * #X₀ ∧ n ≤ 4 * #X₀ᶜ),
        (({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀}) ∪
          ({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀ᶜ})) := by
    rintro G ⟨ho, i, hi, hs⟩
    have h0 := outerOK_card' ho 0 (by norm_num)
    have h1 := outerOK_card' ho 1 (by norm_num)
    rw [sideSet_one_eq] at h1
    refine Set.mem_iUnion₂.2 ⟨sideSet G 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩, ?_⟩
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact Or.inl ⟨rfl, hs⟩
    · rw [sideSet_one_eq] at hs
      exact Or.inr ⟨rfl, hs⟩
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  have hsum : ∀ X₀ ∈ (univ : Finset (Finset (Fin n))).filter
      (fun X₀ => n ≤ 4 * #X₀ ∧ n ≤ 4 * #X₀ᶜ),
      hetProb pe (({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀}) ∪
          ({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀ᶜ})) ≤
        2 * (2 * (1 / 2) ^ n * Real.exp (n * Real.exp (-D / 4)) *
          (4 * Real.exp (-((n : ℝ) / 4 * (gapInner - Real.exp (-D / 4)))))) := by
    intro X₀ hX₀
    have hX := (Finset.mem_filter.1 hX₀).2
    have t0 := hterm X₀ X₀ hX.1 hX.2 (Or.inl rfl)
    have t1 := hterm X₀ X₀ᶜ hX.1 hX.2 (Or.inr rfl)
    have := hetProb_union_le hpe ({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀})
      ({G | sideSet G 0 = X₀} ∩ {G | ¬ SizesOK G X₀ᶜ})
    linarith
  refine (Finset.sum_le_sum hsum).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (#((univ : Finset (Finset (Fin n))).filter
      (fun X₀ => n ≤ 4 * #X₀ ∧ n ≤ 4 * #X₀ᶜ)) : ℝ) ≤ 2 ^ n := by
    have : #((univ : Finset (Finset (Fin n))).filter
        (fun X₀ => n ≤ 4 * #X₀ ∧ n ≤ 4 * #X₀ᶜ)) ≤ 2 ^ n := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  have h2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show (2 : ℝ) ^ n * (2 * (2 * (1 / 2) ^ n * Real.exp (n * Real.exp (-D / 4)) *
      (4 * Real.exp (-((n : ℝ) / 4 * (gapInner - Real.exp (-D / 4))))))) =
      16 * ((2 : ℝ) ^ n * (1 / 2) ^ n) * (Real.exp (n * Real.exp (-D / 4)) *
        Real.exp (-((n : ℝ) / 4 * (gapInner - Real.exp (-D / 4))))) by ring, h2, mul_one,
    ← Real.exp_add]
  congr 2
  ring

/-- **anchors lem::parities** (balanced sides at both levels): for `D ≥ 16` and every family in
the range, both outer and all four inner parity classes meet the size requirements except with
probability `4 exp (-n / 10) + 16 exp (-n / 16)`. -/
theorem parities {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (hD : 16 ≤ D) (hn : 2 ≤ n)
    (h : HetRange D n pe) :
    hetProb pe {G | ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ≤
      4 * Real.exp (-((n : ℝ) / 10)) + 16 * Real.exp (-((n : ℝ) / 16)) := by
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hpe : IsProbs pe := h.isProbs hD0
  have hx : Real.exp (-D / 4) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have g1 := gapOuter_ge
  have g2 := gapInner_ge
  have hx0 : 0 < Real.exp (-D / 4) := Real.exp_pos _
  have hxi : Real.exp (-D / 4) ≤ gapInner := by linarith
  have hsub : {G : Graph n | ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i)} ⊆
      {G | ¬ OuterOK G} ∪ {G | OuterOK G ∧ ∃ i < 2, ¬ SizesOK G (sideSet G i)} := by
    intro G hG
    by_cases ho : OuterOK G
    · exact Or.inr ⟨ho, hG.resolve_left (not_not.2 ho)⟩
    · exact Or.inl ho
  refine (hetProb_mono hpe hsub).trans ((hetProb_union_le hpe _ _).trans (add_le_add ?_ ?_))
  · refine (outer_decline h hD0 hn).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have : (n : ℝ) * (1 / 10) ≤ n * (gapOuter - Real.exp (-D / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    linarith
  · refine (inner_decline h hD0 hn hxi).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have : (n : ℝ) * (1 / 16) ≤ n * (gapInner / 4 - 5 / 4 * Real.exp (-D / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    linarith

end Anchors

end GraphLinear
