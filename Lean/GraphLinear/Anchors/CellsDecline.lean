import GraphLinear.Anchors.CellRows
import GraphLinear.Anchors.Cells

/-!
# The cell tests pass (`anchors lem::success`, the cells)

A side that passes the size test and fails a cell test has a set `T` of vertices with the same
number of neighbours in a set `Z`; the bound on the rows of `T` (`rows_atom_le`) and the union
bound over `Z`, `T` and the degree give `cells_fixed_le`, and the union bound over the sets of at
least `n / 4` vertices gives `cells_decline`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::success`, step S1 for one set** ("counting the two tests, choices of `A`, `B₀`,
`T` and the degree"): union bound over `Z`, `T ⊆ S` and `k ≤ N`. -/
theorem cells_fixed_le {pe : Sym2 (Fin n) → ℝ} {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2)
    (hτ : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → τ ≤ pe e ∧ pe e ≤ 1 - τ) {S : Finset (Fin n)}
    (hN : 16 ≤ #S) :
    hetProb pe {G | SizesOK G S ∧ ¬ CellsOK G S} ≤
      ((#S + 1) * 4 ^ #S : ℕ) * (10 / √((#S : ℝ) / 32 * τ)) ^ (#S / 2 ^ r₀ + 1) := by
  have hpe : IsProbs pe := fun e he =>
    ⟨le_trans h0.le (hτ e he).1, le_trans (hτ e he).2 (by linarith)⟩
  have hsub : {G : Graph n | SizesOK G S ∧ ¬ CellsOK G S} ⊆
      ⋃ p ∈ (S.powerset ×ˢ S.powerset ×ˢ Finset.range (#S + 1)).filter
          (fun p : Finset (Fin n) × Finset (Fin n) × ℕ =>
            #p.2.1 = #S / 2 ^ r₀ + 1 ∧ #S ≤ 32 * #(p.1 \ p.2.1)),
        {G | ∀ v ∈ p.2.1, nbrCount G p.1 v = p.2.2} := by
    rintro G ⟨hs, hc⟩
    obtain ⟨Z, T, k, hZ, hT, hk, hTm, hZT, hall⟩ := exists_rows_of_not_cellsOK hN hs hc
    refine Set.mem_iUnion₂.2 ⟨(Z, T, k), ?_, hall⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
    exact ⟨⟨hZ, hT, by omega⟩, hTm, hZT⟩
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  have hS0 : (0 : ℝ) < #S := by
    have : 0 < #S := by omega
    exact_mod_cast this
  have hterm : ∀ p ∈ (S.powerset ×ˢ S.powerset ×ˢ Finset.range (#S + 1)).filter
      (fun p : Finset (Fin n) × Finset (Fin n) × ℕ =>
        #p.2.1 = #S / 2 ^ r₀ + 1 ∧ #S ≤ 32 * #(p.1 \ p.2.1)),
      hetProb pe {G | ∀ v ∈ p.2.1, nbrCount G p.1 v = p.2.2} ≤
        (10 / √((#S : ℝ) / 32 * τ)) ^ (#S / 2 ^ r₀ + 1) := by
    rintro ⟨Z, T, k⟩ hp
    have hp' : #T = #S / 2 ^ r₀ + 1 ∧ #S ≤ 32 * #(Z \ T) := (Finset.mem_filter.1 hp).2
    have hY1 : 1 ≤ #(Z \ T) := by
      have := hp'.2
      omega
    have hr := rows_atom_le h0 h1 hτ (T := T) (Y := Z \ T) (Z := Z) Finset.disjoint_sdiff
      Finset.sdiff_subset hY1 k
    show hetProb pe {G | ∀ v ∈ T, nbrCount G Z v = k} ≤ _
    refine hr.trans ?_
    rw [hp'.1]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hle : (#S : ℝ) / 32 * τ ≤ (#(Z \ T) : ℝ) * τ := by
      have : (#S : ℝ) ≤ 32 * #(Z \ T) := by exact_mod_cast hp'.2
      nlinarith
    have hpos : 0 < √((#S : ℝ) / 32 * τ) := Real.sqrt_pos.2 (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hpos (Real.sqrt_le_sqrt hle)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : #((S.powerset ×ˢ S.powerset ×ˢ Finset.range (#S + 1)).filter
      (fun p : Finset (Fin n) × Finset (Fin n) × ℕ =>
        #p.2.1 = #S / 2 ^ r₀ + 1 ∧ #S ≤ 32 * #(p.1 \ p.2.1))) ≤ (#S + 1) * 4 ^ #S := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_powerset, Finset.card_range]
    have : (4 : ℕ) ^ #S = 2 ^ #S * 2 ^ #S := by
      rw [← mul_pow]
      norm_num
    rw [this]
    ring
  exact_mod_cast hc

/-- **`lem::success`, the uniform bound on the cells** (step S1 with S3): there is `D₁` such
that for `D ≥ D₁`, `n ≥ 64` and every family in the range, except with probability `exp (-n)`
no set `S` of at least `n / 4` vertices passes the size test and fails a cell test. -/
theorem cells_decline : ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D ≥ D₁, ∀ n ≥ 64, ∀ pe : Sym2 (Fin n) → ℝ,
    HetRange D n pe →
    hetProb pe {G | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S} ≤
      Real.exp (-(n : ℝ)) := by
  obtain ⟨D₁, hD₁, harith⟩ := cells_arith
  refine ⟨D₁, hD₁, fun D hD n hn pe h => ?_⟩
  have hD0 : 0 < D := lt_of_lt_of_le hD₁ hD
  have hpe : IsProbs pe := h.isProbs hD0.le
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h0 : 0 < D / n := div_pos hD0 hn0
  have h1 : D / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have := h.two_mul_le (by omega)
    linarith
  have hsub : {G : Graph n | ∃ S : Finset (Fin n), n ≤ 4 * #S ∧ SizesOK G S ∧ ¬ CellsOK G S} ⊆
      ⋃ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 4 * #S),
        {G | SizesOK G S ∧ ¬ CellsOK G S} := by
    rintro G ⟨S, hS, hG⟩
    exact Set.mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, hG⟩
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hterm : ∀ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 4 * #S),
      hetProb pe {G | SizesOK G S ∧ ¬ CellsOK G S} ≤ Real.exp (-(n : ℝ)) / 2 ^ n := by
    intro S hS
    have hS' : n ≤ 4 * #S := (Finset.mem_filter.1 hS).2
    have hS16 : 16 ≤ #S := by omega
    refine (cells_fixed_le h0 h1 h hS16).trans ?_
    rw [le_div_iff₀ h2n, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h2n.le)
      (harith D hD n #S (by omega) hS')
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hSn : (n : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast hS'
    have hle : D / 128 ≤ (#S : ℝ) / 32 * (D / n) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hpos : 0 < √(D / 128) := Real.sqrt_pos.2 (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hpos (Real.sqrt_le_sqrt hle)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (#((univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 4 * #S)) : ℝ) ≤ 2 ^ n := by
    have : #((univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 4 * #S)) ≤ 2 ^ n := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast this
  calc _ ≤ 2 ^ n * (Real.exp (-(n : ℝ)) / 2 ^ n) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Real.exp (-(n : ℝ)) := by field_simp

end Anchors

end GraphLinear
