import GraphLinear.Disparity.PoolStage
import GraphLinear.Disparity.Weights

/-!
# Neighbours of no larger degree

`disparity lem::down`: `lem::pool` for the sets `S_x = low J act x`, the first sample `M₁` and
the candidates of equal degree and equal `|S|` (`Zd`). The pooled count bounds `|S_x △ S_y|`
for every `y ∈ Q₀(x)` (step D1, `card_symmDiff_low_le`); at most `d_x²` candidates meet `S_x`
(step D2). Except with probability `exp (-L / 2) / 2`, `max_x Z_x ≤ L` and
`∑_x f_a(Z_x) ≤ K (n + |E(J)|)` (`DownEvent`, `down_explicit`, `down`).

The threshold degree of the outline, `h = n^{1/20}`, is replaced by `h = f_a(L)`: then
`f_a(L) ≤ h` holds by definition (step D5), and the bound of `model lem::differences` needs only
`L (h + h³)² f_a(L)² ≤ n` (step D7).
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

/-- The candidates of `lem::down`: active points of equal degree and equal `|S|`. -/
def cand₀ (J : Graph n) (act : Finset (Fin n)) (x y : Fin n) : Prop :=
  y ∈ act ∧ dg J act y = dg J act x ∧ #(low J act y) = #(low J act x)

/-- The candidate relation of `lem::down` is decidable. -/
noncomputable instance cand₀.decidableRel (J : Graph n) (act : Finset (Fin n)) :
    DecidableRel (cand₀ J act) :=
  fun x y => by
    unfold cand₀
    infer_instance

/-- `lem::down`: the pooled count `Z_x` of `S_x` under the first sample. -/
noncomputable def Zd (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) (x : Fin n) : ℕ :=
  pooled (low J act) (cand₀ J act) M₁ x

/-- The candidates of `lem::down` have sets of equal size. -/
theorem cand₀_size (J : Graph n) (act : Finset (Fin n)) :
    ∀ x y, cand₀ J act x y → #(low J act y) = #(low J act x) := fun _ _ h => h.2.2

/-- Membership in `S_x`. -/
theorem mem_low {J : Graph n} {act : Finset (Fin n)} {x z : Fin n} :
    z ∈ low J act x ↔ z ∈ rowOn (adjMat J) act x ∧ dg J act z ≤ dg J act x := mem_filter

/-- `S_x ⊆ N(x)`. -/
theorem low_subset (J : Graph n) (act : Finset (Fin n)) (x : Fin n) :
    low J act x ⊆ rowOn (adjMat J) act x := filter_subset _ _

/-- `|S_x| ≤ d_x`. -/
theorem card_low_le (J : Graph n) (act : Finset (Fin n)) (x : Fin n) :
    #(low J act x) ≤ dg J act x := card_le_card (low_subset J act x)

/-- Adjacency inside the active set is symmetric: `y ∈ N(x)` gives `x ∈ N(y)` for active
`x`. -/
private theorem mem_rowOn_symm {J : Graph n} {act : Finset (Fin n)} {x y : Fin n} (hx : x ∈ act)
    (h : y ∈ rowOn (adjMat J) act x) : x ∈ rowOn (adjMat J) act y :=
  mem_rowOn.2 ⟨hx, by rw [adjMat_isSymm J y x]; exact (mem_rowOn.1 h).2⟩

/-- The sampled part of `S_x` is read from the sampled neighbours and the degree. -/
theorem hit_low (J : Graph n) (act : Finset (Fin n)) (M : Sample n) (x : Fin n) :
    hit M (low J act x) =
      (hit M (rowOn (adjMat J) act x)).filter fun v => dg J act v ≤ dg J act x := by
  unfold hit low
  rw [filter_filter, filter_filter]
  exact filter_congr fun v _ => and_comm

/-- **`lem::down`, step D1**: `Z_x` bounds `|S_x △ S_y|` for all `y ∈ Q₀(x)` ("the degree
thresholds and sampled intersections agree"). -/
theorem card_symmDiff_low_le (J : Graph n) {act : Finset (Fin n)} (M₁ : Sample n) {x y : Fin n}
    (hx : x ∈ act) (hy : y ∈ act) (h : Q₀ J act M₁ x = Q₀ J act M₁ y) :
    #(symmDiff (low J act x) (low J act y)) ≤ Zd J act M₁ x := by
  obtain ⟨hd, hs, _, hh⟩ := (Q₀_eq_iff J M₁ hx hy).1 h
  refine card_symmDiff_le_pooled (cand₀_size J act) M₁ ⟨hy, hd.symm, hs.symm⟩ ?_
  rw [hit_low, hit_low, hh, hd]

/-- **`lem::down`, step D2**: `k_x ≤ d_x²` ("each common neighbour in these sets has degree at
most `d_x`"). -/
theorem card_cand₀_meet_le (J : Graph n) (act : Finset (Fin n)) (x : Fin n) :
    #(univ.filter fun y => cand₀ J act x y ∧ (low J act x ∩ low J act y).Nonempty) ≤
      dg J act x ^ 2 := by
  have hsub : (univ.filter fun y => cand₀ J act x y ∧ (low J act x ∩ low J act y).Nonempty) ⊆
      (low J act x).biUnion fun z => rowOn (adjMat J) act z := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨_, hc, z, hz⟩ := hy
    rw [mem_inter] at hz
    exact mem_biUnion.2 ⟨z, hz.1, mem_rowOn_symm hc.1 (low_subset J act y hz.2)⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ low J act x, #(rowOn (adjMat J) act z)
      ≤ ∑ _z ∈ low J act x, dg J act x := sum_le_sum fun z hz => (mem_low.1 hz).2
    _ = #(low J act x) * dg J act x := by rw [sum_const, smul_eq_mul]
    _ ≤ dg J act x * dg J act x := Nat.mul_le_mul_right _ (card_low_le J act x)
    _ = dg J act x ^ 2 := (sq _).symm

private theorem card_le_of_forall {α : Type*} {T U : Finset α} {h : ℕ} (hTU : T ⊆ U)
    (hb : ∀ x ∈ T, #U ≤ h) : #T ≤ h := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (card_le_card hTU).trans (hb x hx)

/-- **`lem::down`, step D6, the count**: among the points of degree at most `h`, at most
`h + h³` have a pooled count that depends on the mark of `m` ("each term uses only marks at
distance at most three from `x` in the subgraph induced by degrees at most `h`"). -/
theorem card_affected_low_le (J : Graph n) (act : Finset (Fin n)) (h : ℕ) (m : Fin n) :
    #((act.filter fun x => dg J act x ≤ h).filter
      (· ∈ affected (low J act) (cand₀ J act) m)) ≤ h + h ^ 3 := by
  classical
  set A := (act.filter fun x => dg J act x ≤ h).filter fun x => m ∈ low J act x with hA
  set Y := (rowOn (adjMat J) act m).filter fun y => dg J act m ≤ dg J act y ∧ dg J act y ≤ h
    with hY
  set B := Y.biUnion fun y => (low J act y).biUnion fun z => rowOn (adjMat J) act z with hB
  have hsub : ((act.filter fun x => dg J act x ≤ h).filter
      (· ∈ affected (low J act) (cand₀ J act) m)) ⊆ A ∪ B := by
    intro x hx
    rw [mem_filter, mem_filter] at hx
    obtain ⟨⟨hxa, hxh⟩, hx2⟩ := hx
    rcases mem_affected.1 hx2 with h1 | ⟨y, hc, hmy, z, hz⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hxa, hxh⟩, h1⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨y, mem_filter.2 ⟨?_, ?_, ?_⟩, ?_⟩)
      · exact mem_rowOn_symm hc.1 (low_subset J act y hmy)
      · exact (mem_low.1 hmy).2
      · rw [hc.2.1]
        exact hxh
      · rw [mem_inter] at hz
        exact mem_biUnion.2 ⟨z, hz.2, mem_rowOn_symm hxa (low_subset J act x hz.1)⟩
  have hAc : #A ≤ h := by
    refine card_le_of_forall (U := rowOn (adjMat J) act m) (fun x hx => ?_) (fun x hx => ?_)
    · rw [mem_filter, mem_filter] at hx
      exact mem_rowOn_symm hx.1.1 (low_subset J act x hx.2)
    · rw [mem_filter, mem_filter] at hx
      exact ((mem_low.1 hx.2).2).trans hx.1.2
  have hYc : #Y ≤ h := by
    refine card_le_of_forall (U := rowOn (adjMat J) act m) (filter_subset _ _) (fun y hy => ?_)
    rw [mem_filter] at hy
    exact hy.2.1.trans hy.2.2
  have hBc : #B ≤ h * (h * h) := by
    refine card_biUnion_le.trans ?_
    calc ∑ y ∈ Y, #((low J act y).biUnion fun z => rowOn (adjMat J) act z)
        ≤ ∑ _y ∈ Y, h * h := sum_le_sum fun y hy => by
          rw [mem_filter] at hy
          refine card_biUnion_le.trans ?_
          calc ∑ z ∈ low J act y, #(rowOn (adjMat J) act z)
              ≤ ∑ _z ∈ low J act y, h :=
                sum_le_sum fun z hz => ((mem_low.1 hz).2).trans hy.2.2
            _ = #(low J act y) * h := by rw [sum_const, smul_eq_mul]
            _ ≤ h * h := Nat.mul_le_mul_right _ ((card_low_le J act y).trans hy.2.2)
      _ = #Y * (h * h) := by rw [sum_const, smul_eq_mul]
      _ ≤ h * (h * h) := Nat.mul_le_mul_right _ hYc
  calc _ ≤ #(A ∪ B) := card_le_card hsub
    _ ≤ #A + #B := card_union_le _ _
    _ ≤ h + h ^ 3 := by
        have : h ^ 3 = h * (h * h) := by ring
        omega

/-- The degrees inside the active set sum to at most twice the number of edges. -/
theorem sum_dg_le (J : Graph n) (act : Finset (Fin n)) :
    ∑ x ∈ act, dg J act x ≤ 2 * Input.edgeCount J := by
  rw [← onesOn_adjMat_univ]
  show onesOn (adjMat J) act ≤ onesOn (adjMat J) univ
  rw [onesOn_eq_card, onesOn_eq_card]
  exact card_le_card (filter_subset_filter _ (product_subset_product (subset_univ _)
    (subset_univ _)))

/-- **The event of `lem::down`** for the coefficient `a` and the constant `K`:
`max_x Z_x ≤ L` and `∑_x f_a(Z_x) ≤ K (n + |E(J)|)`. -/
structure DownEvent (a j : ℕ) (K : ℝ) (J : Graph n) (act : Finset (Fin n)) (M₁ : Sample n) :
    Prop where
  /-- `max_x Z_x ≤ L`. -/
  max_le : ∀ x ∈ act, Zd J act M₁ x ≤ L j n
  /-- `∑_x f_a(Z_x) ≤ K (n + |E(J)|)`. -/
  sum_le : (∑ x ∈ act, (f a j (Zd J act M₁ x) : ℝ)) ≤ K * ((n : ℝ) + Input.edgeCount J)

/-- **`disparity lem::down`, explicit form**: with `C_a` a bound for the series of
`lem::pool`, for `n ≥ N₀(a, j)` and every graph and active set, the event of `lem::down` with
`K = 2 C_a + 3` fails with probability at most `exp (-L / 2) / 2`. -/
theorem down_explicit {a j : ℕ} {C : ℝ}
    (hC : ∀ T : ℕ, ∑ t ∈ range T, (f a j t : ℝ) * (1 / 10) ^ t ≤ C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (J : Graph n) (act : Finset (Fin n)),
      sampleProb {M₁ : Sample n | ¬ DownEvent a j (2 * C + 3) J act M₁} ≤
        1 / 2 * Real.exp (-(L j n : ℝ) / 2) := by
  have hC0 : 0 ≤ C := by simpa using hC 0
  obtain ⟨N₁, hN₁⟩ := Weights.exists_poly_le a j 8 (show (0 : ℝ) ≤ 4 by norm_num)
  refine ⟨max N₁ 1, fun n hn J act => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hpoly := hN₁ n (le_of_max_le_left hn)
  set ℓ := L j n with hℓ
  set h := f a j ℓ with hh
  have hh1 : 1 ≤ h := one_le_f a j ℓ
  have hℓ1 : 1 ≤ ℓ := one_le_L j n
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  set c : ℝ := ((h : ℝ) + (h : ℝ) ^ 3) * (h : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hcount : ∀ m : Fin n, (#((act.filter fun x => dg J act x ≤ h).filter
      (· ∈ affected (low J act) (cand₀ J act) m)) : ℝ) * (f a j ℓ : ℝ) ≤ c := by
    intro m
    have h1 := card_affected_low_le J act h m
    have h2 : (#((act.filter fun x => dg J act x ≤ h).filter
        (· ∈ affected (low J act) (cand₀ J act) m)) : ℝ) ≤ (h : ℝ) + (h : ℝ) ^ 3 := by
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hstage := pool_stage hC (cand₀_size J act) act (dg J act) (fun x => dg J act x ^ 2)
    (fun x _ => card_cand₀_meet_le J act x) (le_refl h) hc0 hcount hn1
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
    have h3 : c ≤ 2 * (h : ℝ) ^ 4 := by
      rw [hc]
      nlinarith [pow_le_pow_right₀ hhR (show 2 ≤ 4 by norm_num)]
    have h4 : c ^ 2 ≤ 4 * (h : ℝ) ^ 8 := by
      calc c ^ 2 ≤ (2 * (h : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hc0.le h3 2
        _ = 4 * (h : ℝ) ^ 8 := by ring
    have h5 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 8 := le_self_pow₀ hℓR (by norm_num)
    calc (ℓ : ℝ) * c ^ 2 ≤ (ℓ : ℝ) ^ 8 * (4 * (h : ℝ) ^ 8) :=
          mul_le_mul h5 h4 (by positivity) (by positivity)
      _ = 4 * ((ℓ : ℝ) ^ 8 * (h : ℝ) ^ 8) := by ring
  -- the sum bound
  have hsum : C * ∑ x ∈ act, (1 + Real.sqrt ((dg J act x ^ 2 : ℕ) : ℝ)) + n +
      ∑ x ∈ act, (dg J act x : ℝ) ≤ (2 * C + 3) * ((n : ℝ) + Input.edgeCount J) := by
    have h6 : ∀ x, Real.sqrt ((dg J act x ^ 2 : ℕ) : ℝ) = dg J act x := fun x => by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    simp_rw [h6]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have h7 : (∑ x ∈ act, (dg J act x : ℝ)) ≤ 2 * (Input.edgeCount J : ℝ) := by
      exact_mod_cast sum_dg_le J act
    have h8 : (0 : ℝ) ≤ Input.edgeCount J := Nat.cast_nonneg _
    have h9 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hsub : {M₁ : Sample n | ¬ DownEvent a j (2 * C + 3) J act M₁} ⊆
      {M : Sample n | ¬ ((∀ x ∈ act, pooled (low J act) (cand₀ J act) M x ≤ ℓ) ∧
        ∑ x ∈ act, (f a j (pooled (low J act) (cand₀ J act) M x) : ℝ) ≤
          C * ∑ x ∈ act, (1 + Real.sqrt ((dg J act x ^ 2 : ℕ) : ℝ)) + n +
            ∑ x ∈ act, (dg J act x : ℝ))} := by
    intro M hM hgood
    exact hM ⟨hgood.1, hgood.2.trans hsum⟩
  refine (sampleProb_mono hsub).trans (hstage.trans ?_)
  linarith

/-- **`disparity lem::down`**: for every coefficient `a` there are `c > 0`, `K` and `N₀` such
that for `n ≥ N₀`, every graph `J` on `Fin n` and every active set, except with probability
`exp (-c L)` over the first sample, `max_x Z_x ≤ L` and `∑_x f_a(Z_x) ≤ K (n + |E(J)|)`. -/
theorem down (a j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ (J : Graph n) (act : Finset (Fin n)),
      sampleProb {M₁ : Sample n | ¬ DownEvent a j K J act M₁} ≤ Real.exp (-c * L j n) := by
  obtain ⟨C, _, hC⟩ := Weights.exists_series_le a j
  obtain ⟨N₀, hN₀⟩ := down_explicit hC
  refine ⟨1 / 2, by norm_num, 2 * C + 3, N₀, fun n hn J act => (hN₀ n hn J act).trans ?_⟩
  have e : -(1 / 2 : ℝ) * (L j n : ℝ) = -(L j n : ℝ) / 2 := by ring
  rw [e]
  linarith [Real.exp_pos (-(L j n : ℝ) / 2)]

end GraphLinear.Disparity
