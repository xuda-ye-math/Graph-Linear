import GraphLinear.Disparity.UpRows

/-!
# Higher-degree coordinates: the probability

`disparity lem::up`. Given the first sample in the event of `lem::down` for a larger
coefficient, at most `∑_{x ∈ I_y} a_x` candidates meet a column (step U4) and
`∑_y k_y = ∑_x a_x² ≤ 4 ∑_x Z_x²`; a changed mark of the second sample affects at most
`2L + 4L²h` of the short columns (step U7). One stage of the pooled comparison then bounds the
second stage (`up_stage_explicit`); the two stages together (`markProb_le_stage`: fix the first
sample, then draw the second) give the export `up`: for every coefficient `a` there are
`c > 0`, `K` and `N₀` such that for `n ≥ N₀`, every graph `J` on `Fin n` and every active set,
`max_x z_x ≤ 2L` and `∑_x f_a(z_x) ≤ K (n + |E(J)|)` except with probability `exp (-c L)`.
`lem::up` is stated for `j ≥ 1` (it uses `u² ≤ f_2(u)`).
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- **`lem::up`, step U4, the candidates meeting a column**: `k_y ≤ ∑_{x ∈ I_y} a_x`. -/
theorem card_cand₁_meet_le (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (y : Fin n) :
    #(univ.filter fun y' => cand₁ J act M₁ y y' ∧
      (upCol J act M₁ y ∩ upCol J act M₁ y').Nonempty) ≤
        ∑ x ∈ upCol J act M₁ y, mdegOn (upR J act M₁) act x := by
  have hsub : (univ.filter fun y' => cand₁ J act M₁ y y' ∧
      (upCol J act M₁ y ∩ upCol J act M₁ y').Nonempty) ⊆
        (upCol J act M₁ y).biUnion fun x => rowOn (upR J act M₁) act x := by
    intro y' hy'
    rw [mem_filter] at hy'
    obtain ⟨_, hc, x, hx⟩ := hy'
    rw [mem_inter] at hx
    exact mem_biUnion.2 ⟨x, hx.1, mem_rowOn.2 ⟨hc.1, (mem_upCol.1 hx.2).2⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- **`lem::up`, step U4, the key bound**: `∑_y k_y = ∑_x a_x²`. -/
theorem sum_upK_eq (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    ∑ y ∈ act, ∑ x ∈ upCol J act M₁ y, mdegOn (upR J act M₁) act x =
      ∑ x ∈ act, mdegOn (upR J act M₁) act x ^ 2 := by
  unfold upCol colOn
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, sq]
  rfl

/-- **`lem::up`, step U6**: `∑_y h_y = ∑_x a_x`. -/
theorem sum_card_upCol (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    ∑ y ∈ act, #(upCol J act M₁ y) = ∑ x ∈ act, mdegOn (upR J act M₁) act x :=
  (onesOn_eq_sum_col (upR J act M₁) act).symm

/-- **`lem::up`, step U7, the count**: if every row of `R` has at most `2ℓ` ones, then among the
columns of length at most `h` at most `2ℓ + 4ℓ²h` have a pooled count that depends on the mark
of `m` ("a changed bit of `M₂` directly affects at most `2L` columns; each such column of
length at most `h` can share a row with at most `2Lh` other columns; only equal lengths are
compared"). -/
theorem card_affected_upCol_le (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (ℓ h : ℕ)
    (hrow : ∀ x ∈ act, mdegOn (upR J act M₁) act x ≤ 2 * ℓ) (m : Fin n) :
    #((act.filter fun y => #(upCol J act M₁ y) ≤ h).filter
      (· ∈ affected (upCol J act M₁) (cand₁ J act M₁) m)) ≤ 2 * ℓ + 2 * ℓ * (h * (2 * ℓ)) := by
  by_cases hm : m ∈ act
  swap
  · have e : ((act.filter fun y => #(upCol J act M₁ y) ≤ h).filter
        (· ∈ affected (upCol J act M₁) (cand₁ J act M₁) m)) = ∅ := by
      refine filter_eq_empty_iff.2 fun y _ hy => ?_
      rcases mem_affected.1 hy with h1 | ⟨y', _, h1, _⟩
      · exact hm (upCol_subset J act M₁ y h1)
      · exact hm (upCol_subset J act M₁ y' h1)
    rw [e]
    simp
  set R := upR J act M₁ with hR
  set Y := (rowOn R act m).filter fun y' => #(upCol J act M₁ y') ≤ h with hY
  set B := Y.biUnion fun y' => (upCol J act M₁ y').biUnion fun x => rowOn R act x with hB
  have hsub : ((act.filter fun y => #(upCol J act M₁ y) ≤ h).filter
      (· ∈ affected (upCol J act M₁) (cand₁ J act M₁) m)) ⊆ rowOn R act m ∪ B := by
    intro y hy
    rw [mem_filter, mem_filter] at hy
    obtain ⟨⟨hya, hyh⟩, hy2⟩ := hy
    rcases mem_affected.1 hy2 with h1 | ⟨y', hc, hmy', x, hx⟩
    · exact mem_union_left _ (mem_rowOn.2 ⟨hya, (mem_upCol.1 h1).2⟩)
    · rw [mem_inter] at hx
      refine mem_union_right _ (mem_biUnion.2 ⟨y', mem_filter.2
        ⟨mem_rowOn.2 ⟨hc.1, (mem_upCol.1 hmy').2⟩, ?_⟩,
        mem_biUnion.2 ⟨x, hx.2, mem_rowOn.2 ⟨hya, (mem_upCol.1 hx.1).2⟩⟩⟩)
      rw [hc.2]
      exact hyh
  have hYc : #Y ≤ 2 * ℓ := (card_le_card (filter_subset _ _)).trans (hrow m hm)
  have hBc : #B ≤ 2 * ℓ * (h * (2 * ℓ)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ y' ∈ Y, #((upCol J act M₁ y').biUnion fun x => rowOn R act x)
        ≤ ∑ _y' ∈ Y, h * (2 * ℓ) := sum_le_sum fun y' hy' => by
          rw [mem_filter] at hy'
          refine card_biUnion_le.trans ?_
          calc ∑ x ∈ upCol J act M₁ y', #(rowOn R act x)
              ≤ ∑ _x ∈ upCol J act M₁ y', 2 * ℓ :=
                sum_le_sum fun x hx => hrow x (upCol_subset J act M₁ y' hx)
            _ = #(upCol J act M₁ y') * (2 * ℓ) := by rw [sum_const, smul_eq_mul]
            _ ≤ h * (2 * ℓ) := Nat.mul_le_mul_right _ hy'.2
      _ = #Y * (h * (2 * ℓ)) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * ℓ * (h * (2 * ℓ)) := Nat.mul_le_mul_right _ hYc
  calc _ ≤ #(rowOn R act m ∪ B) := card_le_card hsub
    _ ≤ #(rowOn R act m) + #B := card_union_le _ _
    _ ≤ _ := add_le_add (hrow m hm) hBc

/-- **`disparity lem::up`, the second stage, explicit form**: fix `M₁` in the event of
`lem::down` for the coefficient `2^j a + 2` and a constant `K₁`. With `C` a bound for the
series of `lem::pool` at the coefficient `2^j a`, for `n ≥ N₀(a, j)` the event of `lem::up`
with the constant `K₁ + (C (1 + 4 K₁) + 1 + 2 K₁)` fails with probability at most
`exp (-L / 2) / 2` over the second sample. -/
theorem up_stage_explicit {a j : ℕ} (hj : 1 ≤ j) {C : ℝ}
    (hC : ∀ T : ℕ, ∑ t ∈ range T, (f (2 ^ j * a) j t : ℝ) * (1 / 10) ^ t ≤ C) (K₁ : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n),
      DownEvent (2 ^ j * a + 2) j K₁ J act M₁ →
        sampleProb {M₂ : Sample n |
          ¬ UpEvent a j (K₁ + (C * (1 + 4 * K₁) + 1 + 2 * K₁)) J act M₁ M₂} ≤
            1 / 2 * Real.exp (-(L j n : ℝ) / 2) := by
  have hC0 : 0 ≤ C := by simpa using hC 0
  obtain ⟨N₁, hN₁⟩ := Weights.exists_poly_le (2 ^ j * a) j 8 (show (0 : ℝ) ≤ 36 by norm_num)
  refine ⟨max N₁ 1, fun n hn J act M₁ hD => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hpoly := hN₁ n (le_of_max_le_left hn)
  set a₂ := 2 ^ j * a with ha₂
  set ℓ := L j n with hℓ
  set h := f a₂ j ℓ with hh
  set w : ℝ := (n : ℝ) + Input.edgeCount J with hw
  have hnw : (n : ℝ) ≤ w := by
    have : (0 : ℝ) ≤ Input.edgeCount J := Nat.cast_nonneg _
    linarith
  have hh1 : 1 ≤ h := one_le_f a₂ j ℓ
  have hℓ1 : 1 ≤ ℓ := one_le_L j n
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  set R := upR J act M₁ with hR
  -- consequences of the event of `lem::down` (step U1)
  have hrowZ : ∀ x ∈ act, mdegOn R act x ≤ 2 * Zd J act M₁ x := fun x hx =>
    mdegOn_upR_le J M₁ hx
  have hrow : ∀ x ∈ act, mdegOn R act x ≤ 2 * ℓ := fun x hx =>
    (hrowZ x hx).trans (Nat.mul_le_mul_left 2 (hD.max_le x hx))
  have hf2 : ∀ u, f 2 j u ≤ f (a₂ + 2) j u := fun u => f_mono_A j u (by omega)
  have hfa : ∀ u, f a₂ j u ≤ f (a₂ + 2) j u := fun u => f_mono_A j u (by omega)
  have hsumZ : (∑ x ∈ act, (f (a₂ + 2) j (Zd J act M₁ x) : ℝ)) ≤ K₁ * w := hD.sum_le
  have hsq : (∑ x ∈ act, (mdegOn R act x : ℝ) ^ 2) ≤ 4 * (K₁ * w) := by
    calc ∑ x ∈ act, (mdegOn R act x : ℝ) ^ 2
        ≤ ∑ x ∈ act, 4 * (f (a₂ + 2) j (Zd J act M₁ x) : ℝ) := sum_le_sum fun x hx => by
          have h1 : mdegOn R act x ^ 2 ≤ 4 * f (a₂ + 2) j (Zd J act M₁ x) := by
            calc mdegOn R act x ^ 2 ≤ (2 * Zd J act M₁ x) ^ 2 :=
                  Nat.pow_le_pow_left (hrowZ x hx) 2
              _ = 4 * Zd J act M₁ x ^ 2 := by ring
              _ ≤ 4 * f (a₂ + 2) j (Zd J act M₁ x) :=
                  Nat.mul_le_mul_left 4 ((Weights.sq_le_f hj _).trans (hf2 _))
          exact_mod_cast h1
      _ = 4 * ∑ x ∈ act, (f (a₂ + 2) j (Zd J act M₁ x) : ℝ) := by rw [mul_sum]
      _ ≤ 4 * (K₁ * w) := mul_le_mul_of_nonneg_left hsumZ (by norm_num)
  have hlin : (∑ x ∈ act, (mdegOn R act x : ℝ)) ≤ 2 * (K₁ * w) := by
    calc ∑ x ∈ act, (mdegOn R act x : ℝ)
        ≤ ∑ x ∈ act, 2 * (f (a₂ + 2) j (Zd J act M₁ x) : ℝ) := sum_le_sum fun x hx => by
          have h1 : mdegOn R act x ≤ 2 * f (a₂ + 2) j (Zd J act M₁ x) :=
            (hrowZ x hx).trans (Nat.mul_le_mul_left 2 ((Weights.self_le_f hj _).trans (hf2 _)))
          exact_mod_cast h1
      _ = 2 * ∑ x ∈ act, (f (a₂ + 2) j (Zd J act M₁ x) : ℝ) := by rw [mul_sum]
      _ ≤ 2 * (K₁ * w) := mul_le_mul_of_nonneg_left hsumZ (by norm_num)
  have hZa : (∑ x ∈ act, (f a₂ j (Zd J act M₁ x) : ℝ)) ≤ K₁ * w :=
    (sum_le_sum fun x _ => by exact_mod_cast hfa _).trans hsumZ
  -- the stage for the columns
  set cN : ℕ := 2 * ℓ + 2 * ℓ * (h * (2 * ℓ)) with hcN
  set c : ℝ := (cN : ℝ) * (h : ℝ) with hc
  have hcN1 : (1 : ℝ) ≤ (cN : ℝ) := by
    have : 1 ≤ cN := by
      rw [hcN]
      exact Nat.le_add_right_of_le (by omega)
    exact_mod_cast this
  have hc0 : 0 < c := by positivity
  have hcount : ∀ m : Fin n, (#((act.filter fun y => #(upCol J act M₁ y) ≤ h).filter
      (· ∈ affected (upCol J act M₁) (cand₁ J act M₁) m)) : ℝ) * (f a₂ j ℓ : ℝ) ≤ c := by
    intro m
    have h1 := card_affected_upCol_le J act M₁ ℓ h hrow m
    have h2 : (#((act.filter fun y => #(upCol J act M₁ y) ≤ h).filter
        (· ∈ affected (upCol J act M₁) (cand₁ J act M₁) m)) : ℝ) ≤ (cN : ℝ) := by
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hstage := pool_stage hC (cand₁_size J act M₁) act (fun y => #(upCol J act M₁ y))
    (fun y => ∑ x ∈ upCol J act M₁ y, mdegOn R act x)
    (fun y _ => card_cand₁_meet_le J act M₁ y) (le_refl h) hc0 hcount hn1
  -- the two error terms
  have hcard : (#act : ℝ) ≤ n := by
    have := card_le_univ act
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have herr1 : (#act : ℝ) * (1 + Fintype.card (Fin n)) * (1 / 10 : ℝ) ^ (ℓ + 1) ≤
      1 / 4 * Real.exp (-(ℓ : ℝ) / 2) := by
    rw [Fintype.card_fin]
    refine le_trans ?_ (Weights.union_le j n)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
  have herr2 : Real.exp (-2 * (n : ℝ) ^ 2 / (n * c ^ 2)) ≤ 1 / 4 * Real.exp (-(ℓ : ℝ) / 2) := by
    refine Weights.differences_le hn1 hℓ1 hc0 (le_trans ?_ hpoly)
    set p : ℝ := (ℓ : ℝ) * (h : ℝ) with hp
    have hp1 : (1 : ℝ) ≤ p := by
      rw [hp]
      nlinarith
    have hp2 : p ≤ p ^ 2 := le_self_pow₀ hp1 (by norm_num)
    have e : c = 2 * p + 4 * p ^ 2 := by
      rw [hc, hcN, hp]
      push_cast
      ring
    have h3 : c ≤ 6 * p ^ 2 := by
      rw [e]
      linarith
    have h4 : c ^ 2 ≤ 36 * p ^ 4 := by
      calc c ^ 2 ≤ (6 * p ^ 2) ^ 2 := pow_le_pow_left₀ hc0.le h3 2
        _ = 36 * p ^ 4 := by ring
    have h5 : (ℓ : ℝ) ≤ p := by
      rw [hp]
      nlinarith
    have h6 : p ^ 5 ≤ p ^ 8 := pow_le_pow_right₀ hp1 (by norm_num)
    calc (ℓ : ℝ) * c ^ 2 ≤ p * (36 * p ^ 4) := mul_le_mul h5 h4 (by positivity) (by positivity)
      _ = 36 * p ^ 5 := by ring
      _ ≤ 36 * p ^ 8 := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 36 * ((ℓ : ℝ) ^ 8 * (h : ℝ) ^ 8) := by
          rw [hp]
          ring
  -- the good event of the stage gives the event of `lem::up`
  have hk : (∑ y ∈ act, (1 + Real.sqrt ((∑ x ∈ upCol J act M₁ y, mdegOn R act x : ℕ) : ℝ))) ≤
      n + 4 * (K₁ * w) := by
    have h7 : (∑ y ∈ act, ((∑ x ∈ upCol J act M₁ y, mdegOn R act x : ℕ) : ℝ)) =
        ∑ x ∈ act, (mdegOn R act x : ℝ) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ℝ) (sum_upK_eq J act M₁)
      push_cast at this
      rw [← this]
      push_cast
      rfl
    calc (∑ y ∈ act, (1 + Real.sqrt ((∑ x ∈ upCol J act M₁ y, mdegOn R act x : ℕ) : ℝ)))
        ≤ ∑ y ∈ act, (1 + ((∑ x ∈ upCol J act M₁ y, mdegOn R act x : ℕ) : ℝ)) :=
          sum_le_sum fun y _ => by linarith [sqrt_natCast_le (∑ x ∈ upCol J act M₁ y,
            mdegOn R act x)]
      _ = #act + ∑ x ∈ act, (mdegOn R act x : ℝ) ^ 2 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, h7]
      _ ≤ n + 4 * (K₁ * w) := add_le_add hcard hsq
  have hcols : (∑ y ∈ act, ((#(upCol J act M₁ y) : ℕ) : ℝ)) ≤ 2 * (K₁ * w) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_card_upCol J act M₁)
    push_cast at this
    rw [this]
    exact hlin
  have hsub : {M₂ : Sample n |
      ¬ UpEvent a j (K₁ + (C * (1 + 4 * K₁) + 1 + 2 * K₁)) J act M₁ M₂} ⊆
      {M : Sample n | ¬ ((∀ y ∈ act, pooled (upCol J act M₁) (cand₁ J act M₁) M y ≤ ℓ) ∧
        ∑ y ∈ act, (f a₂ j (pooled (upCol J act M₁) (cand₁ J act M₁) M y) : ℝ) ≤
          C * ∑ y ∈ act, (1 + Real.sqrt ((∑ x ∈ upCol J act M₁ y, mdegOn R act x : ℕ) : ℝ)) +
            n + ∑ y ∈ act, ((#(upCol J act M₁ y) : ℕ) : ℝ))} := by
    intro M₂ hM hgood
    obtain ⟨hY, hYsum⟩ := hgood
    refine hM ⟨fun y hy => ?_, ?_⟩
    · have h8 := rowGap_le J M₁ M₂ hy
      have h9 := hD.max_le y hy
      have h10 : Yu J act M₁ M₂ y ≤ ℓ := hY y hy
      omega
    · have hYs : (∑ y ∈ act, (f a₂ j (Yu J act M₁ M₂ y) : ℝ)) ≤
          (C * (1 + 4 * K₁) + 1 + 2 * K₁) * w := by
        refine hYsum.trans ?_
        have h11 : C * ∑ y ∈ act, (1 + Real.sqrt ((∑ x ∈ upCol J act M₁ y,
            mdegOn R act x : ℕ) : ℝ)) ≤ C * (n + 4 * (K₁ * w)) :=
          mul_le_mul_of_nonneg_left hk hC0
        have h12 : C * (n : ℝ) ≤ C * w := mul_le_mul_of_nonneg_left hnw hC0
        nlinarith
      calc ∑ y ∈ act, (f a j (rowGap J act M₁ M₂ y) : ℝ)
          ≤ ∑ y ∈ act, ((f a₂ j (Zd J act M₁ y) : ℝ) + (f a₂ j (Yu J act M₁ M₂ y) : ℝ)) :=
            sum_le_sum fun y hy => by
              have h13 : f a j (rowGap J act M₁ M₂ y) ≤
                  f a₂ j (Zd J act M₁ y) + f a₂ j (Yu J act M₁ M₂ y) :=
                calc f a j (rowGap J act M₁ M₂ y)
                    ≤ f a j (Zd J act M₁ y + Yu J act M₁ M₂ y) :=
                      f_mono a j (rowGap_le J M₁ M₂ hy)
                  _ ≤ f a j (2 * Zd J act M₁ y) + f a j (2 * Yu J act M₁ M₂ y) :=
                      Weights.f_add_le a j _ _
                  _ ≤ _ := add_le_add (Weights.f_two_mul_le a j _) (Weights.f_two_mul_le a j _)
              exact_mod_cast h13
        _ = ∑ y ∈ act, (f a₂ j (Zd J act M₁ y) : ℝ) +
            ∑ y ∈ act, (f a₂ j (Yu J act M₁ M₂ y) : ℝ) := sum_add_distrib
        _ ≤ K₁ * w + (C * (1 + 4 * K₁) + 1 + 2 * K₁) * w := add_le_add hZa hYs
        _ = (K₁ + (C * (1 + 4 * K₁) + 1 + 2 * K₁)) * w := by ring
  refine (sampleProb_mono hsub).trans (hstage.trans ?_)
  linarith

/-- An event of one of the four samples has the probability of that sample. -/
theorem markProb_coord (i : Fin 4) (S : Set (Sample n)) :
    markProb {M : Marks n | M i ∈ S} = sampleProb S := by
  rw [markProb_eq_sum_update i]
  have h : ∀ M : Marks n,
      {N : Sample n | Function.update M i N ∈ {M : Marks n | M i ∈ S}} = S := by
    intro M
    ext N
    show Function.update M i N i ∈ S ↔ N ∈ S
    rw [Function.update_self]
  simp_rw [h]
  rw [← sum_mul, sum_markWeight, one_mul]

/-- The constant of `lem::up` in terms of the constants `C₁`, `C₂` of the two series of
`lem::pool` (at the coefficients `2^j a + 2` and `2^j a`). -/
noncomputable def upConst (C₁ C₂ : ℝ) : ℝ :=
  (2 * C₁ + 3) + (C₂ * (1 + 4 * (2 * C₁ + 3)) + 1 + 2 * (2 * C₁ + 3))

/-- **`disparity lem::up`, explicit form** (the two-stage conditioning: `M₁` in the event of
`lem::down`, then `M₂`): the event of `lem::up` fails with probability at most `exp (-L / 2)`
over the marks. -/
theorem up_explicit {a j : ℕ} (hj : 1 ≤ j) {C₁ C₂ : ℝ}
    (hC₁ : ∀ T : ℕ, ∑ t ∈ range T, (f (2 ^ j * a + 2) j t : ℝ) * (1 / 10) ^ t ≤ C₁)
    (hC₂ : ∀ T : ℕ, ∑ t ∈ range T, (f (2 ^ j * a) j t : ℝ) * (1 / 10) ^ t ≤ C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (J : Graph n) (act : Finset (Fin n)),
      markProb {M : Marks n | ¬ UpEvent a j (upConst C₁ C₂) J act (M 0) (M 1)} ≤
        Real.exp (-(L j n : ℝ) / 2) := by
  obtain ⟨N₁, hN₁⟩ := down_explicit hC₁
  obtain ⟨N₂, hN₂⟩ := up_stage_explicit hj hC₂ (2 * C₁ + 3)
  refine ⟨max N₁ N₂, fun n hn J act => ?_⟩
  have hB : markProb {M : Marks n | ¬ DownEvent (2 ^ j * a + 2) j (2 * C₁ + 3) J act (M 0)} ≤
      1 / 2 * Real.exp (-(L j n : ℝ) / 2) := by
    have e := markProb_coord (0 : Fin 4)
      {M₁ : Sample n | ¬ DownEvent (2 ^ j * a + 2) j (2 * C₁ + 3) J act M₁}
    exact e.le.trans (hN₁ n (le_of_max_le_left hn) J act)
  have h := markProb_le_stage (1 : Fin 4)
    {M : Marks n | ¬ UpEvent a j (upConst C₁ C₂) J act (M 0) (M 1)}
    {M : Marks n | ¬ DownEvent (2 ^ j * a + 2) j (2 * C₁ + 3) J act (M 0)}
    (ε₂ := 1 / 2 * Real.exp (-(L j n : ℝ) / 2)) (by positivity) hB (fun M hM => ?_)
  · linarith
  · have hD : DownEvent (2 ^ j * a + 2) j (2 * C₁ + 3) J act (M 0) := not_not.1 hM
    have e : {N : Sample n | Function.update M 1 N ∈
        {M : Marks n | ¬ UpEvent a j (upConst C₁ C₂) J act (M 0) (M 1)}} =
          {N : Sample n | ¬ UpEvent a j (upConst C₁ C₂) J act (M 0) N} := by
      ext N
      show ¬ UpEvent a j (upConst C₁ C₂) J act (Function.update M 1 N 0)
        (Function.update M 1 N 1) ↔ _
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      rfl
    rw [e]
    exact hN₂ n (le_of_max_le_right hn) J act (M 0) hD

/-- **`disparity lem::up`** (the export): for every coefficient `a` (and `j ≥ 1`) there are
`c > 0`, `K` and `N₀` such that for `n ≥ N₀`, every graph `J` on `Fin n` and every active set,
except with probability `exp (-c L)` over the marks, `max_x z_x ≤ 2L` and
`∑_x f_a(z_x) ≤ K (n + |E(J)|)`. The event depends on `(J, M₁, M₂)` only. -/
theorem up (a j : ℕ) (hj : 1 ≤ j) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ (J : Graph n) (act : Finset (Fin n)),
      markProb {M : Marks n | ¬ UpEvent a j K J act (M 0) (M 1)} ≤ Real.exp (-c * L j n) := by
  obtain ⟨C₁, _, hC₁⟩ := Weights.exists_series_le (2 ^ j * a + 2) j
  obtain ⟨C₂, _, hC₂⟩ := Weights.exists_series_le (2 ^ j * a) j
  obtain ⟨N₀, hN₀⟩ := up_explicit hj hC₁ hC₂
  refine ⟨1 / 2, by norm_num, upConst C₁ C₂, N₀, fun n hn J act => (hN₀ n hn J act).trans ?_⟩
  have e : -(1 / 2 : ℝ) * (L j n : ℝ) = -(L j n : ℝ) / 2 := by ring
  rw [e]

end GraphLinear.Disparity
