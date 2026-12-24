import GraphLinear.Naming.Prefix

/-!
# The stages of the schedule of the naming procedure

propagation def::schedule and Algorithm batches: the pairs `(h, r)` used by the successive
prefixes are a function of `N` alone. A stage starting at `h = h₀ + i` first doubles,
`(h, r) ← (2h, 2(r - h) - 20)`, then decreases, `(h, r) ← (h - 1, r - h - 20)`, down to
`h = h₀ + i + 1`; the first time the doubling reaches `r ≥ ⌊⌊log N⌋/16⌋` the decreasing updates
go down to `h₀` and the stages end.

Subtraction is truncated: an underflow gives a small `r`, and the next prefix declines on its
parameter test, as in the integer procedure. This module computes the loss of a stage exactly
(`stageEnd_add_loss`, `stageLoss_le`), proves the lower bound `r_i > 9000 · 2^i` of
prop::names in its inductive form (`rStart_ge`) and unrolls the stages above the threshold
(`schedule_eq`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- The doubling update `(h, r) ← (2h, 2(r - h) - 20)` (lem::renew with `k = 2`). -/
def dbl (p : ℕ × ℕ) : ℕ × ℕ := (2 * p.1, 2 * (p.2 - p.1) - 20)

/-- The decreasing update `(h, r) ← (h - 1, r - h - 20)`, the old `h` on the right
(lem::renew with `k = 1`). -/
def dec (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - 1, p.2 - p.1 - 20)

/-- The pairs of `k` successive decreasing updates from `p` (without `p` itself). -/
def decRun (p : ℕ × ℕ) (k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun t => dec^[t + 1] p

/-- The pairs of a complete stage `i` starting at `(h₀ + i, r)`: the doubling, then `h₀ + i - 1`
decreasing updates down to `h = h₀ + i + 1`. -/
def fullStage (i r : ℕ) : List (ℕ × ℕ) :=
  dbl (h₀ + i, r) :: decRun (dbl (h₀ + i, r)) (h₀ + i - 1)

/-- The pairs of a last stage `i` starting at `(h₀ + i, r)`: the doubling, then `h₀ + 2 i`
decreasing updates down to `h = h₀`. -/
def lastStage (i r : ℕ) : List (ℕ × ℕ) :=
  dbl (h₀ + i, r) :: decRun (dbl (h₀ + i, r)) (h₀ + 2 * i)

/-- The exponent `r` at the end of a complete stage that starts at `(h, r)`. -/
def stageEnd (h r : ℕ) : ℕ := (dec^[h - 1] (dbl (h, r))).2

/-- The pairs after the first one: stage `i` starting at exponent `r`; the stage is the last one
as soon as its doubling reaches `r ≥ z`. The fuel bounds the number of stages. -/
def stageParams (z : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, i, r =>
    if z ≤ (dbl (h₀ + i, r)).2 then lastStage i r
    else fullStage i r ++ stageParams z fuel (i + 1) (stageEnd (h₀ + i) r)

/-- def::schedule: the pairs `(h, r)` of the successive prefixes; every prefix is followed by
exactly one send, and the names are read off the last send. A function of `N` alone. -/
def schedule (N : ℕ) : List (ℕ × ℕ) :=
  (h₀, r₀) :: stageParams (Nat.log 2 N / 16) (Nat.log 2 N) 0 r₀

/-- The exponent at the start of stage `i` when all earlier stages are complete. -/
def rStart : ℕ → ℕ
  | 0 => r₀
  | i + 1 => stageEnd (h₀ + i) (rStart i)

/-- The loss of a complete stage starting at `h`: `2 r - stageEnd h r`. -/
def stageLoss (h : ℕ) : ℕ := 2 * h + 20 + (h - 1) * (3 * h + 42) / 2

theorem h₀_eq : h₀ = 40 := rfl

theorem r₀_eq : r₀ = 16384 := by norm_num [r₀]

private theorem sum_dec_aux (k h : ℕ) (hk : k ≤ h + 1) :
    2 * ∑ t ∈ range k, (h - t + 20) + k * k = 2 * k * (h + 20) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [sum_range_succ]
    generalize ∑ t ∈ range k, (h - t + 20) = S at ih' ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ h by omega)
    have e : k + d - k = d := by omega
    rw [e]
    nlinarith [ih']

/-- prop::names, schedule step 1: `k ≤ h` decreasing updates subtract `∑_{t<k} (h - t + 20)`. -/
theorem dec_iterate (k h r : ℕ) (hk : k ≤ h) :
    dec^[k] (h, r) = (h - k, r - ∑ t ∈ range k, (h - t + 20)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), sum_range_succ]
    simp only [dec, Prod.mk.injEq]
    constructor <;> omega

/-- prop::names, schedule step 1 (arithmetic): `∑_{t<k} (h - t + 20) = k (h + 20) - k (k-1)/2`. -/
theorem sum_dec (k h : ℕ) (hk : k ≤ h + 1) :
    2 * ∑ t ∈ range k, (h - t + 20) + k * (k - 1) = 2 * k * (h + 20) := by
  have h1 := sum_dec_aux k h hk
  cases k with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel]
    generalize ∑ t ∈ range (j + 1), (h - t + 20) = S at h1 ⊢
    nlinarith [h1]

/-- The loss of a complete stage: the doubling loses `2h + 20`, the `h - 1` decreasing updates
lose `∑_{t < h-1} (2h - t + 20)`. -/
theorem stageLoss_eq (h : ℕ) (hh : 1 ≤ h) :
    stageLoss h = 2 * h + 20 + ∑ t ∈ range (h - 1), (2 * h - t + 20) := by
  have h1 := sum_dec (h - 1) (2 * h) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold stageLoss
  simp only [Nat.add_sub_cancel_left] at h1 ⊢
  generalize ∑ t ∈ range j, (2 * (1 + j) - t + 20) = S at h1 ⊢
  have h2 : j * (3 * (1 + j) + 42) = 2 * S := by
    cases j with
    | zero =>
      have h0 : S = 0 := by simpa using h1
      subst h0
      simp
    | succ i =>
      simp only [Nat.add_sub_cancel] at h1
      nlinarith [h1]
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- prop::names, schedule step 2 (the loss per stage, exact): a complete stage starting
at `(h, r)` ends at `2 r - (2h + 20 + (h - 1)(3h + 42)/2)`, when this is not negative. -/
theorem stageEnd_add_loss (h r : ℕ) (hh : 1 ≤ h) (hr : stageLoss h ≤ 2 * r) :
    stageEnd h r + stageLoss h = 2 * r := by
  have h1 := stageLoss_eq h hh
  simp only [stageEnd, dbl]
  rw [dec_iterate (h - 1) (2 * h) (2 * (r - h) - 20) (by omega)]
  dsimp only
  rw [h1] at hr ⊢
  generalize ∑ t ∈ range (h - 1), (2 * h - t + 20) = S at hr ⊢
  omega

/-- prop::names, schedule step 2: the loss is at most `4 h²`, so `r_{i+1} ≥ 2 r_i - 4 h_i²`. -/
theorem stageLoss_le (h : ℕ) (hh : 9 ≤ h) : stageLoss h ≤ 4 * h ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold stageLoss
  have e : 9 + j - 1 = 8 + j := by omega
  rw [e]
  have hx : (8 + j) * (3 * (9 + j) + 42) + 2 * (2 * (9 + j) + 20) ≤ 2 * (4 * (9 + j) ^ 2) := by
    nlinarith [Nat.zero_le j, Nat.zero_le (j * j)]
  omega

/-- prop::names, schedule step 3 (`r_i > 9000 · 2^i`), in the exact inductive form:
`r_i ≥ 2^i (r₀ - 6732) + 4 ((h₀+i)² + 2 (h₀+i) + 3)`, where `6732 = ∑_l 4 (40+l)² 2^(-l-1)` and
the last term is `2^i` times the tail of that series. -/
theorem rStart_ge (i : ℕ) :
    9652 * 2 ^ i + 4 * ((h₀ + i) ^ 2 + 2 * (h₀ + i) + 3) ≤ rStart i := by
  induction i with
  | zero => norm_num [rStart, h₀, r₀]
  | succ i ih =>
    have h40 := h₀_eq
    have hl := stageLoss_le (h₀ + i) (by omega)
    have he := stageEnd_add_loss (h₀ + i) (rStart i) (by omega) (by omega)
    rw [rStart]
    have e : h₀ + (i + 1) = h₀ + i + 1 := rfl
    rw [e, pow_succ]
    generalize h₀ + i = H at ih hl he ⊢
    nlinarith [ih, hl, he]

/-- prop::names: `r_i > 9000 · 2^i`. -/
theorem rStart_gt (i : ℕ) : 9000 * 2 ^ i < rStart i := by
  have h := rStart_ge i
  have : 9000 * 2 ^ i ≤ 9652 * 2 ^ i := Nat.mul_le_mul_right _ (by norm_num)
  have h3 : 0 < 4 * ((h₀ + i) ^ 2 + 2 * (h₀ + i) + 3) := by positivity
  omega

theorem rStart_zero : rStart 0 = r₀ := rfl

theorem rStart_succ (i : ℕ) : rStart (i + 1) = stageEnd (h₀ + i) (rStart i) := rfl

/-- The decreasing updates after a doubling, in closed form. -/
theorem dec_iterate_dbl (H r k : ℕ) (hk : k ≤ 2 * H) :
    dec^[k] (dbl (H, r)) =
      (2 * H - k, (dbl (H, r)).2 - ∑ t ∈ range k, (2 * H - t + 20)) := by
  have e : dbl (H, r) = (2 * H, (dbl (H, r)).2) := rfl
  conv_lhs => rw [e, dec_iterate _ _ _ hk]

/-- `k` decreasing updates lower `h` by `k`. -/
theorem dec_iterate_fst (k : ℕ) (q : ℕ × ℕ) : (dec^[k] q).1 = q.1 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [dec, ih]
    omega

theorem mem_decRun {q p : ℕ × ℕ} {k : ℕ} : p ∈ decRun q k ↔ ∃ t < k, p = dec^[t + 1] q := by
  unfold decRun
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, List.mem_range.1 ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, List.mem_range.2 ht, rfl⟩

/-- The pairs of a stage are the iterates of the decreasing update on its doubling. -/
theorem mem_stage {q p : ℕ × ℕ} {m : ℕ} : p ∈ q :: decRun q m ↔ ∃ k ≤ m, p = dec^[k] q := by
  rw [List.mem_cons, mem_decRun]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨t + 1, ht, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ t => exact Or.inr ⟨t, hk, rfl⟩

/-- A complete stage ends below its doubled exponent. -/
theorem stageEnd_le (h r : ℕ) : stageEnd h r ≤ (dbl (h, r)).2 := by
  unfold stageEnd
  rw [dec_iterate_dbl _ _ _ (by omega)]
  exact Nat.sub_le _ _

/-- The doubled exponent of stage `i` (from the lower bound of `rStart`). -/
theorem dbl_lower (i : ℕ) :
    19304 * 2 ^ i + 8 * (h₀ + i) ^ 2 + 14 * (h₀ + i) + 4 ≤ (dbl (h₀ + i, rStart i)).2 := by
  have h := rStart_ge i
  simp only [dbl]
  generalize h₀ + i = H at h ⊢
  generalize rStart i = r at h ⊢
  omega

/-- If no earlier doubling reached `z`, the current stage starts below `z`. -/
theorem rStart_lt {z I : ℕ} (hz : r₀ < z)
    (hlt : ∀ i < I, (dbl (h₀ + i, rStart i)).2 < z) : rStart I < z := by
  cases I with
  | zero => exact hz
  | succ j =>
    have h1 : rStart (j + 1) ≤ (dbl (h₀ + j, rStart j)).2 := stageEnd_le _ _
    exact lt_of_le_of_lt h1 (hlt j (Nat.lt_succ_self j))

/-- Unrolling the stages: if the doublings of the stages before `I` stay below `z` and the one
of stage `I` reaches it, the stages from `i ≤ I` on are complete up to `I`, then the last one. -/
theorem stageParams_eq {z I : ℕ} (hlt : ∀ k < I, (dbl (h₀ + k, rStart k)).2 < z)
    (hI : z ≤ (dbl (h₀ + I, rStart I)).2) (fuel i : ℕ) (hi : i ≤ I) (hf : I - i < fuel) :
    ((List.range i).flatMap fun k => fullStage k (rStart k)) ++ stageParams z fuel i (rStart i) =
      ((List.range I).flatMap fun k => fullStage k (rStart k)) ++ lastStage I (rStart I) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [stageParams]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt'
    · simp only [hI, ↓reduceIte]
    · have h1 := hlt i hlt'
      simp only [not_le.2 h1, ↓reduceIte]
      have h2 := ih (i + 1) (by omega) (by omega)
      rw [← h2, List.range_succ, List.flatMap_append, List.append_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl

/-- Above `r₀` there is a first stage whose doubling reaches `z`, and the stages unroll. -/
theorem stages_exist {z L : ℕ} (hz : r₀ < z) (hzL : z ≤ L) :
    ∃ I : ℕ, (∀ i < I, (dbl (h₀ + i, rStart i)).2 < z) ∧ z ≤ (dbl (h₀ + I, rStart I)).2 ∧
      9652 * 2 ^ I < z ∧ stageParams z L 0 r₀ =
        ((List.range I).flatMap fun i => fullStage i (rStart i)) ++ lastStage I (rStart I) := by
  have hex : ∃ I, z ≤ (dbl (h₀ + I, rStart I)).2 := by
    refine ⟨z, ?_⟩
    have h1 := dbl_lower z
    have h2 : z < 2 ^ z := Nat.lt_two_pow_self
    omega
  classical
  have hI := Nat.find_spec hex
  have hlt : ∀ k < Nat.find hex, (dbl (h₀ + k, rStart k)).2 < z := fun k hk =>
    not_le.1 (Nat.find_min hex hk)
  generalize Nat.find hex = I at hI hlt
  have h9 : 9652 * 2 ^ I < z := by
    have h1 := rStart_ge I
    have h2 := rStart_lt hz hlt
    omega
  refine ⟨I, hlt, hI, h9, ?_⟩
  have hfuel : I - 0 < L := by
    have h2 : I < 2 ^ I := Nat.lt_two_pow_self
    omega
  exact stageParams_eq hlt hI L 0 (Nat.zero_le _) hfuel

/-- prop::names, schedule step 4 (the stages): above the threshold the schedule consists of the
first pair, `I` complete stages and one last stage; the doublings of the complete stages stay
below `z = ⌊⌊log N⌋/16⌋`, the last one reaches it; `9652 · 2^I < z` (so there are
`O(1 + log log N)` stages) and the fuel is not exhausted. -/
theorem schedule_eq {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ∃ I : ℕ, (∀ i < I, (dbl (h₀ + i, rStart i)).2 < Nat.log 2 N / 16) ∧
      Nat.log 2 N / 16 ≤ (dbl (h₀ + I, rStart I)).2 ∧ 9652 * 2 ^ I < Nat.log 2 N / 16 ∧
      schedule N = (h₀, r₀) :: ((List.range I).flatMap fun i => fullStage i (rStart i)) ++
        lastStage I (rStart I) := by
  obtain ⟨I, h1, h2, h3, h4⟩ := stages_exist hN (Nat.div_le_self _ _)
  refine ⟨I, h1, h2, h3, ?_⟩
  rw [schedule, h4, List.cons_append]

/-- The loss of the return to `h₀` in a last stage: `∑_{h=41}^{2H} (h + 20) = (H - 20)(2H + 81)`. -/
theorem sum_lastStage (i : ℕ) :
    ∑ t ∈ range (h₀ + 2 * i), (2 * (h₀ + i) - t + 20) = (h₀ + i - 20) * (2 * (h₀ + i) + 81) := by
  have h1 := sum_dec (h₀ + 2 * i) (2 * (h₀ + i)) (by omega)
  simp only [h₀_eq] at h1 ⊢
  generalize ∑ t ∈ range (40 + 2 * i), (2 * (40 + i) - t + 20) = S at h1 ⊢
  have e1 : 40 + 2 * i - 1 = 39 + 2 * i := by omega
  have e2 : 40 + i - 20 = 20 + i := by omega
  rw [e1] at h1
  rw [e2]
  nlinarith [h1]

/-- The return to `h₀` loses less than half of the doubled exponent. -/
theorem lastLoss_le (i : ℕ) :
    2 * ((h₀ + i - 20) * (2 * (h₀ + i) + 81)) + 3 ≤ (dbl (h₀ + i, rStart i)).2 := by
  refine le_trans ?_ (dbl_lower i)
  simp only [h₀_eq]
  have e2 : 40 + i - 20 = 20 + i := by omega
  rw [e2]
  nlinarith [Nat.zero_le (i * i), Nat.zero_le (2 ^ i), Nat.zero_le i]

end GraphLinear.Naming
