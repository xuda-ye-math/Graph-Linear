import GraphLinear.Seeds.Bits
import GraphLinear.Seeds.CondLaw
import GraphLinear.Seeds.Isolated
import GraphLinear.Seeds.Poisson

/-!
# The independent experiment (`seeds lem::occupancy`)

Given revealed data `r` with `N = |I|` possible leaves and `c = |C|` core vertices, the
attachment counts `(d₁(v))_(v ∈ C)` are multinomial: each vertex of `I` stays unattached with
probability `q₀ = (1 - p)/(1 - p + c p)` and goes to a given core vertex with probability
`q = p/(1 - p + c p)`. On `Σ y = N` the multinomial mass is `N! e^N / N^N` times the product of
the Poisson masses of means `N q_k`, so events of the threshold bits of the counts on the kernel
have conditional probability at most `e √(N + 1)` times their probability for independent bits of
probability `P(Poi(μ) ≥ t)`, `μ = N q` (a density bound, not a coupling). For large `n` in the
middle range and revealed data with many possible leaves, the mark probability `π` and the
candidate probability `ρ` satisfy `min(π, 1 - π) ≥ e^(-(2D+2)ℓ)` and
`e^(-(2D+2)ℓ⁶) ≤ ρ ≤ e^(-2ℓ⁵)`.

The multinomial law, the comparison with the Poisson product, the summation over count vectors
and the bounds on `ρ` are the open steps of `OccupancySteps`. The conditioning assembly
`negligible_of_condProb` used by `seeds lem::first`, `lem::distinct` and `lem::reach` closes the
file.
-/

namespace GraphLinear.Seeds

open Finset Real Scales GraphLinear.Random Decomp Kernel
open scoped Classical

variable {n : ℕ}

/-- The common mean `μ = |I| p / (1 - p + |C| p)` of the leaf counts in the experiment. -/
noncomputable def leafMean (p : ℝ) (r : Graph n) : ℝ :=
  #(isoSet r) * p / (1 - p + #(core r) * p)

/-- The mean is nonnegative. -/
theorem leafMean_nonneg {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ leafMean p r := by
  unfold leafMean
  have : 0 < 1 - p + #(core r) * p := by
    have : (0 : ℝ) ≤ #(core r) * p := by positivity
    linarith
  positivity

/-- Revealed data with many possible leaves: `|I| ≥ n e^(-2Dℓ)/2`. -/
def ManyIsolated (D : ℝ) (r : Graph n) : Prop := (n : ℝ) * exp (-2 * D * ℓ n) / 2 ≤ #(isoSet r)

/-- The multinomial mass of the counts `y` on the boxes `s` (each of probability `q`) and
`N - Σ y` on the remaining box (of probability `q₀`), for `N` trials. -/
noncomputable def multinomMass {ι : Type*} (N : ℕ) (q₀ q : ℝ) (s : Finset ι) (y : ι → ℕ) : ℝ :=
  N.factorial / ((N - ∑ v ∈ s, y v).factorial * ∏ v ∈ s, ((y v).factorial : ℝ)) *
    q₀ ^ (N - ∑ v ∈ s, y v) * q ^ (∑ v ∈ s, y v)

/-- `seeds lem::occupancy`, step 1b (multinomial = conditioned Poisson, a real inequality): with
the remaining box of count `y₀ = N - Σ y`, the multinomial mass is `N! e^N / N^N` times the product
of the Poisson masses of means `N q_k` over all boxes (as `Σ q_k = 1` and `Σ y_k = N`); the factor
of the remaining box, `(N q₀)^y₀ e^(-N q₀) / y₀!`, is at most `1`. -/
theorem multinomMass_le {ι : Type*} (s : Finset ι) (N : ℕ) {q₀ q : ℝ} (hq₀ : 0 ≤ q₀)
    (hq : 0 ≤ q) (hsum : q₀ + #s * q = 1) (y : ι → ℕ) (hS : ∑ v ∈ s, y v ≤ N) :
    multinomMass N q₀ q s y ≤ stirlingRatio N * ∏ v ∈ s, poissonPMF (N * q) (y v) := by
  set S := ∑ v ∈ s, y v with hSdef
  set P := ∏ v ∈ s, ((y v).factorial : ℝ) with hP
  have hP0 : 0 < P := prod_pos fun v _ => by positivity
  have hpowpos : ∀ k ≤ N, 0 < (N : ℝ) ^ k := fun k hk => by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      obtain rfl : k = 0 := by omega
      simp
    · positivity
  have hNS : 0 < (N : ℝ) ^ (N - S) := hpowpos _ (Nat.sub_le N S)
  have hS0 : 0 < (N : ℝ) ^ S := hpowpos _ hS
  have hprod : ∏ v ∈ s, poissonPMF (N * q) (y v) =
      exp (-(N * q)) ^ #s * (N * q) ^ S / P := by
    unfold poissonPMF
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
  have hexp : exp N * exp (-(N * q)) ^ #s = exp (N * q₀) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    have : q₀ = 1 - #s * q := by linarith
    rw [this]
    ring
  have hNsplit : (N : ℝ) ^ N = N ^ S * N ^ (N - S) := by
    rw [← pow_add, Nat.add_sub_cancel' hS]
  have hkey : q₀ ^ (N - S) / ((N - S).factorial : ℝ) ≤ exp (N * q₀) / N ^ (N - S) := by
    have h := Real.pow_div_factorial_le_exp _ (mul_nonneg (Nat.cast_nonneg N) hq₀) (N - S)
    rw [mul_pow] at h
    rw [le_div_iff₀ hNS]
    calc q₀ ^ (N - S) / ((N - S).factorial : ℝ) * N ^ (N - S)
        = (N : ℝ) ^ (N - S) * q₀ ^ (N - S) / ((N - S).factorial : ℝ) := by ring
      _ ≤ exp (N * q₀) := h
  have hA : 0 ≤ (N.factorial : ℝ) * q ^ S / P := by positivity
  unfold multinomMass stirlingRatio
  rw [hprod]
  calc (N.factorial : ℝ) / ((N - S).factorial * P) * q₀ ^ (N - S) * q ^ S
      = (N.factorial : ℝ) * q ^ S / P * (q₀ ^ (N - S) / ((N - S).factorial : ℝ)) := by
        field_simp
    _ ≤ (N.factorial : ℝ) * q ^ S / P * (exp (N * q₀) / N ^ (N - S)) :=
        mul_le_mul_of_nonneg_left hkey hA
    _ = (N.factorial : ℝ) * exp N / (N : ℝ) ^ N * (exp (-(N * q)) ^ #s * (N * q) ^ S / P) := by
        rw [← hexp, hNsplit, mul_pow]
        field_simp

/-- The open steps of `seeds lem::occupancy`. -/
structure OccupancySteps : Prop where
  /-- `seeds lem::occupancy`, step 1a (the exact multinomial law): the counts of the attachments
  on the core vertices are multinomial; the mass of `y` is `0` when `Σ y > |I|`. Proof: count
  the attachment maps with prescribed fibre sizes (`attachments_eq`, `Finset.prod_univ_sum`,
  `Nat.multinomial`). -/
  condProb_counts_eq : ∀ {n : ℕ} (r : Graph n) {p : ℝ}, 0 ≤ p → p < 1 → ∀ y : Fin n → ℕ,
    condProb p r {f | ∀ v ∈ core r, countsOf f v = y v} =
      if ∑ v ∈ core r, y v ≤ #(isoSet r) then
        multinomMass #(isoSet r) ((1 - p) / (1 - p + #(core r) * p))
          (p / (1 - p + #(core r) * p)) (core r) y
      else 0
  /-- `seeds lem::occupancy`, step 2 (summation over count vectors): for every set `A` of bit
  vectors on the kernel vertices and every threshold `t`, the probability that the threshold bits
  of the counts lie in `A` is at most the Stirling ratio times the probability of `A` for
  independent bits of probability `P(Poi(μ) ≥ t)`. Proof: sum the bound of step 1 over the count
  vectors `y` with `Σ y ≤ |I|`; the truncated Poisson sums are at most the full tails
  (`Real.sum_le_exp_of_nonneg`), and the core coordinates outside the kernel sum to at most
  one. -/
  condProb_bits_le_ratio : ∀ {n : ℕ} (r : Graph n) {p : ℝ}, 0 ≤ p → p < 1 → ∀ (t : ℕ)
    (A : Set (KVert r → Bool)),
    condProb p r {f | (fun x : KVert r => bitsOf t (countsOf f) x.1) ∈ A} ≤
      stirlingRatio #(isoSet r) * bernProd (poissonTail (leafMean p r) t) A
  /-- `seeds lem::occupancy`, step 6 (candidate probability): for `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ` and
  `s = ℓ⁵`. Lower bound: `ρ ≥ e^(-μ) μ^s / s! ≥ e^(-2Dℓ - (2D+1)ℓ⁶ - 5ℓ⁵ ln ℓ) ≥ e^(-(2D+2)ℓ⁶)`
  (the term `k = s`, `Real.sum_le_exp_of_nonneg`; this needs `ℓ⁶ ≥ 2Dℓ + 5ℓ⁵ ln ℓ`, about
  `ℓ ≥ 1.3·10³` for `D = 10¹⁵`). Upper bound: `ρ = e^(-μ) Σ_(k ≥ s) μ^k/k! ≤ μ^s/s!` (since
  `(k+s)! ≥ k! s!`, `NormedSpace.expSeries_div_hasSum_exp`) and `s! ≥ (s/e)^s`
  (`Real.pow_div_factorial_le_exp`), so `ρ ≤ (eμ/s)^s ≤ (2eD/ℓ⁴)^(ℓ⁵) ≤ e^(-2ℓ⁵)` once
  `ℓ⁴ ≥ 2e³D` (about `ℓ ≥ 1.42·10⁴` for `D = 10¹⁵`). Both thresholds are uniform in `μ`. -/
  candProb_bounds : ∀ {D : ℝ}, 0 < D → ∃ N : ℕ, ∀ n ≥ N, ∀ μ : ℝ,
    exp (-(2 * D + 1) * ℓ n) ≤ μ → μ ≤ 2 * D * ℓ n →
      exp (-(2 * D + 2) * (ℓ n : ℝ) ^ 6) ≤ poissonTail μ (leafThreshold (ℓ n)) ∧
        poissonTail μ (leafThreshold (ℓ n)) ≤ exp (-2 * (ℓ n : ℝ) ^ 5)

namespace OccupancySteps

variable (hO : OccupancySteps)
include hO

/-- `seeds lem::occupancy`, step 1: on the core boxes the counts have mass at most the Stirling
ratio times the product of the Poisson masses of mean `μ`. -/
theorem condProb_counts_le (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (y : Fin n → ℕ) :
    condProb p r {f | ∀ v ∈ core r, countsOf f v = y v} ≤
      stirlingRatio #(isoSet r) * ∏ v ∈ core r, poissonPMF (leafMean p r) (y v) := by
  have hD : 0 < 1 - p + #(core r) * p := by
    have : (0 : ℝ) ≤ #(core r) * p := by positivity
    linarith
  rw [hO.condProb_counts_eq r hp0 hp1 y]
  split_ifs with h
  · have hsum : (1 - p) / (1 - p + #(core r) * p) + #(core r) * (p / (1 - p + #(core r) * p)) =
        1 := by
      field_simp
    have hmean : leafMean p r = #(isoSet r) * (p / (1 - p + #(core r) * p)) := by
      unfold leafMean
      ring
    rw [hmean]
    exact multinomMass_le (core r) #(isoSet r) (div_nonneg (by linarith) hD.le)
      (div_nonneg hp0 hD.le) hsum y h
  · exact mul_nonneg (stirlingRatio_nonneg _)
      (prod_nonneg fun v _ => poissonPMF_nonneg (leafMean_nonneg hp0 hp1) _)

/-- `seeds lem::occupancy` (comparison): events of the threshold bits of the leaf counts on the
kernel have conditional probability at most `e √(|I| + 1)` times their probability in the
independent experiment. This is a density bound, not a coupling. -/
theorem occupancy_compare (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℕ)
    (A : Set (KVert r → Bool)) :
    condProb p r {f | (fun x : KVert r => bitsOf t (countsOf f) x.1) ∈ A} ≤
      exp 1 * √(#(isoSet r) + 1) * bernProd (poissonTail (leafMean p r) t) A := by
  have hθ := poissonTail_mem_Icc (leafMean_nonneg (r := r) hp0 hp1) t
  exact (hO.condProb_bits_le_ratio r hp0 hp1 t A).trans
    (mul_le_mul_of_nonneg_right (stirlingRatio_le _) (bernProd_nonneg hθ.1 hθ.2 A))

end OccupancySteps

/-- `seeds lem::occupancy`, step 4 (the mean, in terms of `I = |I|` and `c = |C|`): for large `n`
in the middle range, `I, c ≤ n` and `I ≥ n e^(-2Dℓ)/2` give `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ`. Upper:
`μ ≤ np` if `c ≥ 1`, `μ ≤ np/(1-p) ≤ 2np` if `c = 0`. Lower: `1 - p + c p ≤ 1 + np`, so
`μ ≥ (e^(-2Dℓ)/2) · np/(1 + np) ≥ e^(-2Dℓ)/34 ≥ e^(-(2D+1)ℓ)` once `ℓ ≥ 4`. -/
theorem leafMean_bounds_of_card (D : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ I c : ℕ, I ≤ n → c ≤ n →
      (n : ℝ) * exp (-2 * D * ℓ n) / 2 ≤ I →
      exp (-(2 * D + 1) * ℓ n) ≤ I * p / (1 - p + c * p) ∧
        I * p / (1 - p + c * p) ≤ 2 * D * ℓ n := by
  obtain ⟨N₁, h₁⟩ := exists_le_half D
  obtain ⟨N₂, h₂⟩ := exists_le_ℓ 4
  refine ⟨max N₁ N₂, fun n hn p hp I c hI hc hG => ?_⟩
  have hhalf := h₁ n (le_of_max_le_left hn) p hp.2
  have hℓ : (4 : ℝ) ≤ ℓ n := by exact_mod_cast h₂ n (le_of_max_le_right hn)
  have hp0 := hp.2.1
  have hnp := hp.1
  have hIr : (I : ℝ) ≤ n := by exact_mod_cast hI
  have hcr : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hden : 0 < 1 - p + c * p := by
    have : (0 : ℝ) ≤ c * p := by positivity
    linarith
  constructor
  · have hden' : 1 - p + c * p ≤ 1 + n * p := by nlinarith
    have e34 : (34 : ℝ) ≤ exp (ℓ n) := by
      have h3 : exp (ℓ n : ℝ) ≥ exp 4 := exp_le_exp.mpr hℓ
      have h4 : (34 : ℝ) ≤ exp 4 := by
        have e1 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        have h' : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have e4 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) e1 4
        rw [h']; norm_num at e4 ⊢; linarith
      linarith
    have hE : exp (-(2 * D + 1) * ℓ n) * 34 ≤ exp (-2 * D * ℓ n) := by
      have : exp (-(2 * D + 1) * ℓ n) * exp (ℓ n) = exp (-2 * D * ℓ n) := by
        rw [← exp_add]; ring_nf
      rw [← this]
      exact mul_le_mul_of_nonneg_left e34 (exp_pos _).le
    rw [le_div_iff₀ hden]
    have hx : 0 < exp (-2 * D * ℓ n) := exp_pos _
    have hy : 0 < exp (-(2 * D + 1) * ℓ n) := exp_pos _
    have hIp : (n : ℝ) * exp (-2 * D * ℓ n) / 2 * p ≤ I * p := mul_le_mul_of_nonneg_right hG hp0
    nlinarith
  · rw [div_le_iff₀ hden]
    have hDl : (n : ℝ) * p ≤ D * ℓ n := hp.2.2.2
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      nlinarith
    · have : (1 : ℝ) ≤ c := by exact_mod_cast hcpos
      have hℓ0 : (0 : ℝ) ≤ ℓ n := by positivity
      have h1 : 1 ≤ 1 - p + c * p := by nlinarith
      have h2 : 2 * D * ℓ n * 1 ≤ 2 * D * ℓ n * (1 - p + c * p) :=
        mul_le_mul_of_nonneg_left h1 (by nlinarith)
      have h3 : (I : ℝ) * p ≤ n * p := mul_le_mul_of_nonneg_right hIr hp0
      nlinarith

/-- `seeds lem::occupancy`, step 4 (the mean): for large `n` in the middle range and revealed
data with many possible leaves, `e^(-(2D+1)ℓ) ≤ μ ≤ 2Dℓ`. -/
theorem leafMean_bounds (D : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, ManyIsolated D r →
      exp (-(2 * D + 1) * ℓ n) ≤ leafMean p r ∧ leafMean p r ≤ 2 * D * ℓ n := by
  obtain ⟨N, hN⟩ := leafMean_bounds_of_card D
  refine ⟨N, fun n hn p hp r hr => ?_⟩
  have hI : #(isoSet r) ≤ n := (card_le_univ _).trans (by simp)
  have hc : #(core r) ≤ n := (card_le_univ _).trans (by simp)
  exact hN n hn p hp _ _ hI hc hr

/-- `seeds lem::occupancy` (bounds): for large `n` in the middle range and revealed data with
many possible leaves, `min(π, 1 - π) ≥ e^(-(2D+2)ℓ)` and `e^(-(2D+2)ℓ⁶) ≤ ρ ≤ e^(-2ℓ⁵)`. -/
theorem OccupancySteps.occupancy_bounds (hO : OccupancySteps) {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, ManyIsolated D r →
      exp (-(2 * D + 2) * ℓ n) ≤ poissonTail (leafMean p r) 1 ∧
      exp (-(2 * D + 2) * ℓ n) ≤ 1 - poissonTail (leafMean p r) 1 ∧
      exp (-(2 * D + 2) * (ℓ n : ℝ) ^ 6) ≤ poissonTail (leafMean p r) (leafThreshold (ℓ n)) ∧
      poissonTail (leafMean p r) (leafThreshold (ℓ n)) ≤ exp (-2 * (ℓ n : ℝ) ^ 5) := by
  obtain ⟨N₁, h₁⟩ := leafMean_bounds D
  obtain ⟨N₃, h₃⟩ := hO.candProb_bounds hD
  refine ⟨max N₁ N₃, fun n hn p hp r hr => ?_⟩
  obtain ⟨hlo, hhi⟩ := h₁ n (le_of_max_le_left hn) p hp r hr
  obtain ⟨m1, m2⟩ := markProb_bounds D n _ hlo hhi
  obtain ⟨c1, c2⟩ := h₃ n (le_of_max_le_right hn) _ hlo hhi
  exact ⟨m1, m2, c1, c2⟩

/-- Conditioning assembly (used by `seeds lem::first`, `lem::distinct`, `lem::reach`): if for large
`n` in the middle range every revealed `r` with many possible leaves gives conditional
probability at most `β n`, and `β n ≤ exp(-b^(j+2))` for large `n`, then the event is negligible
on the middle range. The bad revealed data are those of `seeds lem::isolated`. -/
theorem negligible_of_condProb (hE : ExposureSteps) (hI : IsolatedSteps) (j : ℕ) {D : ℝ}
    (E : ∀ n, Set (Graph n)) (β : ℕ → ℝ)
    (hcond : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, Middle D n p → ∀ r : Graph n, IsRevealed r →
      ManyIsolated D r → condProb p r {f | attach r f ∈ E n} ≤ β n)
    (hβ : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ β n ∧ β n ≤ exp (-(b n : ℝ) ^ (j + 2))) :
    Negligible j (Middle D) fun n p => prob n p (E n) := by
  obtain ⟨N₁, h₁⟩ := hcond
  obtain ⟨N₂, h₂⟩ := hβ
  obtain ⟨N₃, h₃⟩ := exists_le_half D
  have hIs : Negligible j (Middle D) fun n p =>
      prob n p {G : Graph n | (#(isoSet G) : ℝ) < n * exp (-2 * D * ℓ n) / 2} :=
    (hI.isolated j D).mono_range fun n p hp => hp.2
  have hβ' : Negligible j (Middle D) fun n (_ : ℝ) => β n :=
    ⟨1, one_pos, N₂, fun n hn p _ => by simpa using (h₂ n hn).2⟩
  refine (hIs.add hβ').mono (max N₁ (max N₂ N₃)) fun n hn p hp => ?_
  have hn₁ : N₁ ≤ n := le_of_max_le_left hn
  have hn₂ : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn₃ : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hp1 : p < 1 := by linarith [h₃ n hn₃ p hp.2]
  refine (hE.prob_le_of_condProb_le hp.2.1 hp1 (ManyIsolated D) (E n) (h₂ n hn₂).1
    fun r hr hg => h₁ n hn₁ p hp r hr hg).trans (le_of_eq ?_)
  congr 2
  ext G
  simp only [Set.mem_ofPred_eq, ManyIsolated, isoSet_revealed, not_le]

end GraphLinear.Seeds
