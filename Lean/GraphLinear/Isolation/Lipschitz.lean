import GraphLinear.Isolation.Search
import GraphLinear.Components.CompSum
import GraphLinear.Samples.Differences
import GraphLinear.Disparity.PoolStage

/-!
# Isolation: the Lipschitz bound of the component cost

`isolation lem::third`, steps T6 and T7. One mark changes the membership in `U` of at most
`1 + Δ` points, and one point entering or leaving `U` changes the cost of the components of
`B[U]` by at most `(1 + Δ) L f_a(L) + f_a(0)` once components larger than `L` cost nothing
(`trunc`). Hence the truncated cost `truncSum` changes by at most
`lipT = (1 + Δ)(f_a(0) + (1 + Δ) L f_a(L))` with one mark (`truncSum_lipschitz`), it exceeds its
mean by `t` with probability at most `exp(-2 t² / (n lipT²))` (`prob_truncSum_gt`), and its mean
is at most `2 K₀ n` when `f_a(t) ≤ K₀ 2^t` (`expect_truncSum_le`).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Components Scales Components.CompSum

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)}

/-! ### The Lipschitz bound of the component cost (T7) -/

/-- The sum of a function of `b_x`: the points of `T` and the components of `B[U]`. -/
theorem sum_bOf_eq (g : ℕ → ℕ) (B : Mat n) (V : Finset (Fin n)) (M : Sample n) :
    ∑ x ∈ V, g (bOf B V M x) =
      #(covered B V M) * g 0 + compSum g (offDiag B) (uncovered B V M) := by
  rw [← sum_sdiff (covered_subset B V M), add_comm]
  congr 1
  · rw [sum_congr rfl (fun x hx => by
      have : x ∉ uncovered B V M := fun h => (mem_sdiff.1 h).2 hx
      rw [bOf, ite_eq_right this] : ∀ x ∈ covered B V M, g (bOf B V M x) = g 0),
      sum_const, smul_eq_mul]
  · unfold compSum
    refine sum_congr rfl fun x hx => ?_
    have : x ∈ uncovered B V M := hx
    rw [bOf, ite_eq_left this]

/-- A new mark at `v` removes from `U` only `v` and neighbours of `v`. -/
theorem uncovered_update_true (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (v : Fin n) :
    uncovered B V (Function.update M v true) =
      (uncovered B V (Function.update M v false)).filter
        fun x => x ≠ v ∧ ¬ (v ∈ V ∧ B x v = true) := by
  ext x
  rw [mem_filter, mem_uncovered, mem_uncovered]
  constructor
  · rintro ⟨hxV, hx1, hall⟩
    have hxv : x ≠ v := fun e => by
      rw [e, Function.update_self] at hx1
      exact Bool.false_ne_true hx1.symm
    rw [Function.update_of_ne hxv] at hx1
    refine ⟨⟨hxV, by rw [Function.update_of_ne hxv]; exact hx1, fun v' hv' hM => ?_⟩, hxv, ?_⟩
    · have hv'v : v' ≠ v := fun e => by
        rw [e, Function.update_self] at hM
        exact Bool.false_ne_true hM
      rw [Function.update_of_ne hv'v] at hM
      exact hall v' hv' (by rw [Function.update_of_ne hv'v]; exact hM)
    · rintro ⟨hvV, hBv⟩
      rw [hall v hvV (Function.update_self ..)] at hBv
      exact Bool.false_ne_true hBv
  · rintro ⟨⟨hxV, hx0, hall⟩, hxv, hnv⟩
    rw [Function.update_of_ne hxv] at hx0
    refine ⟨hxV, by rw [Function.update_of_ne hxv]; exact hx0, fun v' hv' hM => ?_⟩
    by_cases hv'v : v' = v
    · subst hv'v
      cases hb : B x v'
      · rfl
      · exact absurd ⟨hv', hb⟩ hnv
    · rw [Function.update_of_ne hv'v] at hM
      exact hall v' hv' (by rw [Function.update_of_ne hv'v]; exact hM)

/-- **`lem::third`, step T7 (the Lipschitz bound)**: for a matrix symmetric on `V` with all
degrees at most `Δ` and a cost `g` with `r g(r) ≤ c` for all `r`, one mark changes
`∑_x g(b_x)` by at most `(1 + Δ) (g(0) + (1 + Δ) c)`: "changing a mark affects membership in
`U` for at most `1 + Δ(B)` points; adding or deleting one vertex affects at most `1 + Δ(B)`
components". -/
theorem sum_bOf_lipschitz (hB : IsSymmOn B V) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (g : ℕ → ℕ) {c : ℕ} (hc : ∀ r, r * g r ≤ c) (M : Sample n) (v : Fin n) :
    ∑ x ∈ V, g (bOf B V (Function.update M v true) x) ≤
        ∑ x ∈ V, g (bOf B V (Function.update M v false) x) +
          (1 + Δ) * (g 0 + (1 + Δ) * c) ∧
      ∑ x ∈ V, g (bOf B V (Function.update M v false) x) ≤
        ∑ x ∈ V, g (bOf B V (Function.update M v true) x) + (1 + Δ) * (g 0 + (1 + Δ) * c) := by
  classical
  set M₁ := Function.update M v true with hM₁
  set M₀ := Function.update M v false with hM₀
  set U₀ := uncovered B V M₀ with hU₀
  set U₁ := uncovered B V M₁ with hU₁
  have hU : U₁ = U₀.filter fun x => x ≠ v ∧ ¬ (v ∈ V ∧ B x v = true) :=
    uncovered_update_true B V M v
  have hsub : U₁ ⊆ U₀ := by
    rw [hU]
    exact filter_subset _ _
  set D := U₀ \ U₁ with hD
  have hD1 : U₀ \ D = U₁ := Finset.sdiff_sdiff_eq_self hsub
  -- at most `1 + Δ` points leave `U`
  have hDcard : #D ≤ 1 + Δ := by
    have hDsub : D ⊆ insert v (V.filter fun x => v ∈ V ∧ B x v = true) := by
      intro x hx
      rw [hD, mem_sdiff, hU, mem_filter] at hx
      obtain ⟨hx0, hx1⟩ := hx
      by_cases hxv : x = v
      · exact hxv ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.2 ⟨uncovered_subset B V M₀ hx0, ?_⟩)
        by_contra hn
        exact hx1 ⟨hx0, hxv, hn⟩
    refine (card_le_card hDsub).trans ((card_insert_le _ _).trans ?_)
    rw [add_comm]
    refine Nat.add_le_add_left ?_ 1
    by_cases hvV : v ∈ V
    · have : (V.filter fun x => v ∈ V ∧ B x v = true) = colOn B V v := by
        ext x
        simp [mem_colOn, hvV]
      rw [this, colOn_eq_rowOn hB hvV]
      exact hΔ v hvV
    · have : (V.filter fun x => v ∈ V ∧ B x v = true) = ∅ := by
        ext x
        simp [hvV]
      rw [this, card_empty]
      exact Nat.zero_le _
  -- the degrees in `B[U₀]`
  have hdeg : ∀ u ∈ U₀, #(U₀.filter fun w => (offDiag B).Adj u w) ≤ Δ := by
    intro u hu
    have huV := uncovered_subset B V M₀ hu
    refine (card_le_card fun w hw => ?_).trans (hΔ u huV)
    rw [mem_filter] at hw
    have hwV := uncovered_subset B V M₀ hw.1
    refine mem_rowOn.2 ⟨hwV, ?_⟩
    rcases ((offDiag_adj B u w).1 hw.2).2 with h1 | h1
    · exact h1
    · rw [hB u huV w hwV]
      exact h1
  obtain ⟨h1, h2⟩ := compSum_sdiff (G := offDiag B) hc hdeg D
  rw [hD1] at h1 h2
  -- the points of `T`
  have hc0 : #(covered B V M₀) + #U₀ = #V := by
    have := card_sdiff_add_card_eq_card (covered_subset B V M₀)
    rw [add_comm]
    exact this
  have hc1 : #(covered B V M₁) + #U₁ = #V := by
    have := card_sdiff_add_card_eq_card (covered_subset B V M₁)
    rw [add_comm]
    exact this
  have hDU : #D + #U₁ = #U₀ := card_sdiff_add_card_eq_card hsub
  have hcov : #(covered B V M₁) = #(covered B V M₀) + #D := by omega
  rw [sum_bOf_eq g B V M₁, sum_bOf_eq g B V M₀, hcov, ← hU₀, ← hU₁]
  have e1 : (#(covered B V M₀) + #D) * g 0 = #(covered B V M₀) * g 0 + #D * g 0 :=
    Nat.add_mul _ _ _
  have e2 : (1 + Δ) * (g 0 + (1 + Δ) * c) = (1 + Δ) * g 0 + (1 + Δ) * ((1 + Δ) * c) :=
    Nat.mul_add _ _ _
  have e3 : #D * g 0 ≤ (1 + Δ) * g 0 := Nat.mul_le_mul_right _ hDcard
  have e4 : #D * (Δ * c) ≤ (1 + Δ) * ((1 + Δ) * c) :=
    Nat.mul_le_mul hDcard (Nat.mul_le_mul_right _ (Nat.le_add_left Δ 1))
  have e5 : #D * c ≤ (1 + Δ) * ((1 + Δ) * c) :=
    Nat.mul_le_mul hDcard (Nat.le_mul_of_pos_left c (Nat.succ_pos' (n := 0) |>.trans_le
      (Nat.le_add_right 1 Δ)))
  rw [e1, e2]
  constructor <;> omega

/-! ### The truncated cost, its mean and its concentration (T6, T7) -/

/-- `lem::third`: "temporarily assign zero cost to components larger than `L`": the cost
`f_a(r)` for `r ≤ Lc` and `0` for `r > Lc`. -/
def trunc (a j Lc r : ℕ) : ℕ := if r ≤ Lc then f a j r else 0

/-- The truncated cost is at most the cost. -/
theorem trunc_le (a j Lc r : ℕ) : trunc a j Lc r ≤ f a j r := by
  unfold trunc
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Below the cap the truncated cost is the cost. -/
theorem trunc_of_le {a j Lc r : ℕ} (h : r ≤ Lc) : trunc a j Lc r = f a j r :=
  ite_eq_left h

/-- A component costs at most `Lc f_a(Lc)` in the truncated cost. -/
theorem mul_trunc_le (a j Lc r : ℕ) : r * trunc a j Lc r ≤ Lc * f a j Lc := by
  unfold trunc
  split_ifs with h
  · exact Nat.mul_le_mul h (f_mono a j h)
  · simp

/-- `lem::third`, step T7: the truncated cost `Z = ∑_x g(b_x)`, as a real function of the third
sample. -/
noncomputable def truncSum (a j Lc : ℕ) (B : Mat n) (V : Finset (Fin n)) (M : Sample n) : ℝ :=
  ((∑ x ∈ V, trunc a j Lc (bOf B V M x) : ℕ) : ℝ)

/-- `lem::third`, step T7: the Lipschitz constant `h = (1 + Δ)(f_a(0) + (1 + Δ) Lc f_a(Lc))`
of the truncated cost (`≤ 2 (1 + Δ)² Lc f_a(Lc)`). -/
def lipT (a j Δ Lc : ℕ) : ℕ := (1 + Δ) * (f a j 0 + (1 + Δ) * (Lc * f a j Lc))

/-- The Lipschitz constant is positive. -/
theorem lipT_pos (a j Δ Lc : ℕ) : 0 < lipT a j Δ Lc :=
  Nat.mul_pos (by omega) (Nat.add_pos_left (f_pos a j 0) _)

/-- `lem::third`, step T7: one mark changes the truncated cost by at most `lipT`. -/
theorem truncSum_lipschitz (hB : IsSymmOn B V) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (a j Lc : ℕ) (M : Sample n) (v : Fin n) :
    |truncSum a j Lc B V (Function.update M v true) -
      truncSum a j Lc B V (Function.update M v false)| ≤ (lipT a j Δ Lc : ℝ) := by
  have h := sum_bOf_lipschitz hB hΔ (trunc a j Lc) (mul_trunc_le a j Lc) M v
  rw [trunc_of_le (Nat.zero_le Lc)] at h
  have h1 : ∑ x ∈ V, trunc a j Lc (bOf B V (Function.update M v true) x) ≤
      ∑ x ∈ V, trunc a j Lc (bOf B V (Function.update M v false) x) + lipT a j Δ Lc := h.1
  have h2 : ∑ x ∈ V, trunc a j Lc (bOf B V (Function.update M v false) x) ≤
      ∑ x ∈ V, trunc a j Lc (bOf B V (Function.update M v true) x) + lipT a j Δ Lc := h.2
  have h1' : truncSum a j Lc B V (Function.update M v true) ≤
      truncSum a j Lc B V (Function.update M v false) + (lipT a j Δ Lc : ℝ) := by
    unfold truncSum
    exact_mod_cast h1
  have h2' : truncSum a j Lc B V (Function.update M v false) ≤
      truncSum a j Lc B V (Function.update M v true) + (lipT a j Δ Lc : ℝ) := by
    unfold truncSum
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- **`lem::third`, step T7 (bounded differences)**: the truncated cost exceeds its mean by `t`
with probability at most `exp (-2 t² / (n h²))`. -/
theorem prob_truncSum_gt (hB : IsSymmOn B V) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (a j Lc : ℕ) {t : ℝ} (ht : 0 < t) :
    sampleProb {M : Sample n | sampleExpect (truncSum a j Lc B V) + t < truncSum a j Lc B V M} ≤
      Real.exp (-2 * t ^ 2 / (n * (lipT a j Δ Lc : ℝ) ^ 2)) :=
  sample_differences (truncSum a j Lc B V) (by exact_mod_cast lipT_pos a j Δ Lc)
    (fun M v => truncSum_lipschitz hB hΔ a j Lc M v) ht

/-- `b_x ≤ n`. -/
theorem bOf_le (B : Mat n) (V : Finset (Fin n)) (M : Sample n) (x : Fin n) :
    bOf B V M x ≤ n := by
  unfold bOf
  split_ifs
  · exact (card_le_univ _).trans (by simp)
  · exact Nat.zero_le _

/-- `lem::third`, step T6 (the mean of one term): `E g(b_x) ≤ ∑_t g(t) (1/5)^t`. -/
theorem expect_bOf_le (hB : IsSymmOn B V) (x : Fin n) (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    sampleExpect (fun M : Sample n => g (bOf B V M x)) ≤
      ∑ t ∈ range (n + 1), g t * (1 / 5 : ℝ) ^ t := by
  have h := Random.wexpect_comp_le_sum_tail (w := Trials.weight (fun _ : Fin n => markRate))
    (Trials.weight_nonneg isRates_markRate) (fun M => bOf B V M x) n
    (fun M => bOf_le B V M x) g hg
  refine le_trans h (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hg t))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact sampleProb_le_one _
  · exact prob_bOf_ge hB x ht

/-- `∑_{t < m} (2/5)^t ≤ 2`. -/
theorem sum_geom_le (m : ℕ) : ∑ t ∈ range m, (2 / 5 : ℝ) ^ t ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (2 / 5 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
  have : (0 : ℝ) ≤ (2 / 5) ^ m := by positivity
  linarith

/-- **`lem::third`, step T6 (the mean)**: if `f_a(t) ≤ K₀ 2^t` for all `t`, the truncated cost
has mean at most `2 K₀ n`. -/
theorem expect_truncSum_le (hB : IsSymmOn B V) (a j Lc : ℕ) {K₀ : ℝ}
    (hK : ∀ t, (f a j t : ℝ) ≤ K₀ * 2 ^ t) :
    sampleExpect (truncSum a j Lc B V) ≤ 2 * K₀ * n := by
  have hK0 : 0 ≤ K₀ := by
    have h := hK 0
    have h1 : (1 : ℝ) ≤ f a j 0 := by exact_mod_cast one_le_f a j 0
    rw [pow_zero, mul_one] at h
    linarith
  have hterm : ∀ x ∈ V, sampleExpect (fun M : Sample n => (trunc a j Lc (bOf B V M x) : ℝ)) ≤
      2 * K₀ := by
    intro x _
    refine (expect_bOf_le hB x (fun t => (trunc a j Lc t : ℝ)) fun t => Nat.cast_nonneg _).trans ?_
    calc ∑ t ∈ range (n + 1), (trunc a j Lc t : ℝ) * (1 / 5 : ℝ) ^ t
        ≤ ∑ t ∈ range (n + 1), K₀ * (2 / 5 : ℝ) ^ t := by
          refine sum_le_sum fun t _ => ?_
          have h1 : (trunc a j Lc t : ℝ) ≤ K₀ * 2 ^ t :=
            le_trans (by exact_mod_cast trunc_le a j Lc t) (hK t)
          have e : K₀ * (2 / 5 : ℝ) ^ t = K₀ * 2 ^ t * (1 / 5) ^ t := by
            rw [mul_assoc, ← mul_pow]
            norm_num
          rw [e]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K₀ * ∑ t ∈ range (n + 1), (2 / 5 : ℝ) ^ t := by rw [mul_sum]
      _ ≤ K₀ * 2 := mul_le_mul_of_nonneg_left (sum_geom_le _) hK0
      _ = 2 * K₀ := mul_comm _ _
  have e : truncSum a j Lc B V = fun M => ∑ x ∈ V, (trunc a j Lc (bOf B V M x) : ℝ) := by
    funext M
    unfold truncSum
    push_cast
    rfl
  rw [e, Disparity.sampleExpect_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hV : (#V : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans (by simp)
  nlinarith

end Isolation

end GraphLinear
