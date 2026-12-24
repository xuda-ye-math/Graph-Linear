import GraphLinear.Naming.Stages

/-!
# The schedule of the naming procedure above the threshold

propagation def::schedule and prop::names, the arithmetic of the pairs `(h, r)` of
`schedule N` for `N ≥ 2^262160` (equivalently `r₀ < ⌊⌊log N⌋/16⌋`):

* the parameter tests of every prefix pass (`schedule_paramOK`): `h ≥ h₀` and
  `h + 1 ≤ r ≤ ⌊⌊log N⌋/8⌋`;
* consecutive pairs differ by a doubling or a decreasing update (`schedule_step`, for every `N`);
* the last pair is `(h₀, r)` with `⌊log N⌋ + 32 ≤ 32 r` (`schedule_last`);
* the targets `2^(-h)` add up to at most `5 · 2^(-40)` (`schedule_sum`);
* there are at most `⌊log N⌋` pairs (`schedule_length`) and every `h` is at most
  `2 h₀ + 2 ⌊log ⌊log N⌋⌋` (`schedule_h_le`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

private theorem getLast?_stage (q : ℕ × ℕ) (m : ℕ) :
    (q :: decRun q m).getLast? = some (dec^[m] q) := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [List.getLast?_cons, decRun, List.range_succ, List.map_append, List.getLast?_append]
    simp

private theorem sum_stage (f : ℕ × ℕ → ℚ) (q : ℕ × ℕ) (m : ℕ) :
    ((q :: decRun q m).map f).sum = ∑ k ∈ range (m + 1), f (dec^[k] q) := by
  induction m with
  | zero => simp [decRun]
  | succ m ih =>
    have e : q :: decRun q (m + 1) = (q :: decRun q m) ++ [dec^[m + 1] q] := by
      simp [decRun, List.range_succ]
    rw [e, List.map_append, List.sum_append, ih, sum_range_succ _ (m + 1)]
    simp

private theorem geo_sum (a m : ℕ) (hm : m ≤ a) :
    ∑ k ∈ range (m + 1), (1 : ℚ) / 2 ^ (a - k) = 2 / 2 ^ (a - m) - 1 / 2 ^ a := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    have e : a - m = (a - (m + 1)) + 1 := by omega
    rw [e, pow_succ]
    have hx : (2 : ℚ) / (2 ^ (a - (m + 1)) * 2) = 1 / 2 ^ (a - (m + 1)) := by
      rw [mul_comm, ← div_div, div_self two_ne_zero]
    rw [hx]
    ring

private theorem sum_stage_le (H r m : ℕ) (hm : m ≤ 2 * H) :
    (((dbl (H, r)) :: decRun (dbl (H, r)) m).map fun p => (1 : ℚ) / 2 ^ p.1).sum ≤
      2 / 2 ^ (2 * H - m) := by
  rw [sum_stage]
  have e : ∀ k ∈ range (m + 1), (1 : ℚ) / 2 ^ (dec^[k] (dbl (H, r))).1 =
      1 / 2 ^ (2 * H - k) := by
    intro k _
    rw [dec_iterate_fst]
    rfl
  rw [sum_congr rfl e, geo_sum _ _ hm]
  have h1 : (0 : ℚ) < 1 / 2 ^ (2 * H) := by positivity
  linarith

/-- prop::names, schedule step 5 (a complete stage): `h` stays in `[h₀ + i + 1, 2 (h₀ + i)]` and
`r` between the next start and the doubled value. -/
theorem fullStage_bounds (i : ℕ) {p : ℕ × ℕ} (hp : p ∈ fullStage i (rStart i)) :
    h₀ + i + 1 ≤ p.1 ∧ p.1 ≤ 2 * (h₀ + i) ∧ rStart (i + 1) ≤ p.2 ∧
      p.2 ≤ (dbl (h₀ + i, rStart i)).2 := by
  unfold fullStage at hp
  obtain ⟨k, hk, rfl⟩ := mem_stage.1 hp
  have h40 := h₀_eq
  rw [dec_iterate_dbl _ _ _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show h₀ + i + 1 ≤ 2 * (h₀ + i) - k
    omega
  · show 2 * (h₀ + i) - k ≤ 2 * (h₀ + i)
    omega
  · show rStart (i + 1) ≤
      (dbl (h₀ + i, rStart i)).2 - ∑ t ∈ range k, (2 * (h₀ + i) - t + 20)
    have e : rStart (i + 1) = (dbl (h₀ + i, rStart i)).2 -
        ∑ t ∈ range (h₀ + i - 1), (2 * (h₀ + i) - t + 20) := by
      rw [rStart_succ, stageEnd, dec_iterate_dbl _ _ _ (by omega)]
    rw [e]
    exact Nat.sub_le_sub_left (sum_le_sum_of_subset (range_mono hk)) _
  · exact Nat.sub_le _ _

/-- prop::names, schedule step 6 (the last stage): `h` stays in `[h₀, 2 (h₀ + i)]`, and `r`
loses at most `(h₀ + i - 20)(2 (h₀ + i) + 81)` from the doubled value, which is less than half
of it. -/
theorem lastStage_bounds (i : ℕ) {p : ℕ × ℕ} (hp : p ∈ lastStage i (rStart i)) :
    h₀ ≤ p.1 ∧ p.1 ≤ 2 * (h₀ + i) ∧ p.2 ≤ (dbl (h₀ + i, rStart i)).2 ∧
      (dbl (h₀ + i, rStart i)).2 ≤ p.2 + (h₀ + i - 20) * (2 * (h₀ + i) + 81) ∧
      2 * ((h₀ + i - 20) * (2 * (h₀ + i) + 81)) + 3 ≤ (dbl (h₀ + i, rStart i)).2 := by
  unfold lastStage at hp
  obtain ⟨k, hk, rfl⟩ := mem_stage.1 hp
  have h40 := h₀_eq
  rw [dec_iterate_dbl _ _ _ (by omega)]
  have hS : ∑ t ∈ range k, (2 * (h₀ + i) - t + 20) ≤
      (h₀ + i - 20) * (2 * (h₀ + i) + 81) := by
    rw [← sum_lastStage i]
    exact sum_le_sum_of_subset (range_mono hk)
  refine ⟨?_, ?_, ?_, ?_, lastLoss_le i⟩
  · show h₀ ≤ 2 * (h₀ + i) - k
    omega
  · show 2 * (h₀ + i) - k ≤ 2 * (h₀ + i)
    omega
  · exact Nat.sub_le _ _
  · show (dbl (h₀ + i, rStart i)).2 ≤
      (dbl (h₀ + i, rStart i)).2 - ∑ t ∈ range k, (2 * (h₀ + i) - t + 20) +
        (h₀ + i - 20) * (2 * (h₀ + i) + 81)
    omega

/-- The last pair of a last stage is `(h₀, r)`. -/
theorem lastStage_getLast (i r : ℕ) :
    (lastStage i r).getLast? = some (h₀, (dec^[h₀ + 2 * i] (dbl (h₀ + i, r))).2) := by
  unfold lastStage
  rw [getLast?_stage]
  have e : (dec^[h₀ + 2 * i] (dbl (h₀ + i, r))).1 = h₀ := by
    rw [dec_iterate_fst]
    show 2 * (h₀ + i) - (h₀ + 2 * i) = h₀
    omega
  exact congrArg some (Prod.ext e rfl)

/-- prop::names, schedule step 7 (geometric sums): the targets of a complete stage `i` add up to
at most `2^(-(h₀ + i))`, those of a last stage to at most `2 · 2^(-h₀)`. -/
theorem fullStage_sum (i r : ℕ) :
    ((fullStage i r).map fun p => (1 : ℚ) / 2 ^ p.1).sum ≤ 1 / 2 ^ (h₀ + i) := by
  unfold fullStage
  have h40 := h₀_eq
  refine (sum_stage_le _ _ _ (by omega)).trans (le_of_eq ?_)
  have e2 : 2 * (h₀ + i) - (h₀ + i - 1) = (h₀ + i) + 1 := by omega
  rw [e2, pow_succ, mul_comm, ← div_div, div_self two_ne_zero]

theorem lastStage_sum (i r : ℕ) :
    ((lastStage i r).map fun p => (1 : ℚ) / 2 ^ p.1).sum ≤ 2 / 2 ^ h₀ := by
  unfold lastStage
  refine (sum_stage_le _ _ _ (by omega)).trans (le_of_eq ?_)
  have e2 : 2 * (h₀ + i) - (h₀ + 2 * i) = h₀ := by omega
  rw [e2]

/-- The pairs of the schedule above the threshold: the first pair, the pairs of the complete
stages before `I` and those of the last stage `I`. -/
theorem mem_schedule {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ∃ I : ℕ, (∀ i < I, (dbl (h₀ + i, rStart i)).2 < Nat.log 2 N / 16) ∧
      Nat.log 2 N / 16 ≤ (dbl (h₀ + I, rStart I)).2 ∧ 9652 * 2 ^ I < Nat.log 2 N / 16 ∧
      ∀ p, p ∈ schedule N ↔ p = (h₀, r₀) ∨ (∃ i < I, p ∈ fullStage i (rStart i)) ∨
        p ∈ lastStage I (rStart I) := by
  obtain ⟨I, h1, h2, h3, h4⟩ := schedule_eq hN
  refine ⟨I, h1, h2, h3, fun p => ?_⟩
  rw [h4]
  simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, or_assoc]

theorem length_fullStage (i r : ℕ) : (fullStage i r).length = h₀ + i := by
  have h40 := h₀_eq
  simp only [fullStage, decRun, List.length_cons, List.length_map, List.length_range]
  omega

theorem length_lastStage (i r : ℕ) : (lastStage i r).length = h₀ + 2 * i + 1 := by
  simp only [lastStage, decRun, List.length_cons, List.length_map, List.length_range]

theorem length_fullStages (I : ℕ) :
    ((List.range I).flatMap fun i => fullStage i (rStart i)).length ≤ I * (h₀ + I) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, length_fullStage]
    nlinarith [ih]

theorem sum_fullStages (I : ℕ) :
    (((List.range I).flatMap fun i => fullStage i (rStart i)).map
      fun p => (1 : ℚ) / 2 ^ p.1).sum ≤ 2 / 2 ^ h₀ - 2 / 2 ^ (h₀ + I) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := fullStage_sum I (rStart I)
    have e : (2 : ℚ) / 2 ^ (h₀ + (I + 1)) = 1 / 2 ^ (h₀ + I) := by
      rw [← add_assoc, pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    rw [e]
    have e' : (2 : ℚ) / 2 ^ (h₀ + I) = 1 / 2 ^ (h₀ + I) + 1 / 2 ^ (h₀ + I) := by ring
    linarith

private theorem sq_le_two_pow (I : ℕ) : I * I ≤ 2 * 2 ^ I := by
  induction I with
  | zero => simp
  | succ I ih =>
    have h1 : I < 2 ^ I := Nat.lt_two_pow_self
    rw [pow_succ]
    nlinarith [ih, h1]

/-- Consecutive pairs differ by a doubling or by a decreasing update. -/
private def Steps : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (b = dbl a ∨ b = dec a) ∧ Steps (b :: l)

private theorem steps_singleton (a : ℕ × ℕ) : Steps [a] := by
  simp [Steps]

private theorem steps_cons {a b : ℕ × ℕ} {l : List (ℕ × ℕ)} :
    Steps (a :: b :: l) ↔ (b = dbl a ∨ b = dec a) ∧ Steps (b :: l) := by
  simp [Steps]

private theorem Steps.getElem {l : List (ℕ × ℕ)} (h : Steps l) (t : ℕ)
    (ht : t + 1 < l.length) :
    l[t + 1] = dbl l[t] ∨ l[t + 1] = dec l[t] := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    cases l with
    | nil => simp at ht
    | cons b l =>
      obtain ⟨h1, h2⟩ := steps_cons.1 h
      cases t with
      | zero => exact h1
      | succ t => exact ih h2 t (by simpa using ht)

private theorem decRun_succ (q : ℕ × ℕ) (m : ℕ) :
    decRun q (m + 1) = dec q :: decRun (dec q) m := by
  unfold decRun
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem steps_decRun (q : ℕ × ℕ) (m : ℕ) (l : List (ℕ × ℕ))
    (hl : Steps (dec^[m] q :: l)) :
    Steps (q :: (decRun q m ++ l)) := by
  induction m generalizing q with
  | zero => exact hl
  | succ m ih =>
    rw [decRun_succ, List.cons_append, steps_cons]
    exact ⟨Or.inr rfl, ih (dec q) hl⟩

private theorem steps_stageParams (z fuel i r : ℕ) :
    Steps ((h₀ + i, r) :: stageParams z fuel i r) := by
  induction fuel generalizing i r with
  | zero =>
    rw [stageParams]
    exact steps_singleton _
  | succ fuel ih =>
    rw [stageParams]
    split_ifs with h1
    · rw [lastStage, steps_cons]
      refine ⟨Or.inl rfl, ?_⟩
      have h2 := steps_decRun (dbl (h₀ + i, r)) (h₀ + 2 * i) [] (steps_singleton _)
      rwa [List.append_nil] at h2
    · rw [fullStage, List.cons_append, steps_cons]
      refine ⟨Or.inl rfl, steps_decRun _ _ _ ?_⟩
      have e : dec^[h₀ + i - 1] (dbl (h₀ + i, r)) = (h₀ + (i + 1), stageEnd (h₀ + i) r) := by
        refine Prod.ext ?_ rfl
        rw [dec_iterate_fst]
        show 2 * (h₀ + i) - (h₀ + i - 1) = h₀ + (i + 1)
        have h40 := h₀_eq
        omega
      rw [e]
      exact ih (i + 1) _

/-- **The parameter tests never fail above the threshold** (prop::names): for
`N ≥ 2^(16 (r₀ + 1))` every pair of the schedule has `h ≥ h₀` and `h + 1 ≤ r ≤ ⌊⌊log N⌋/8⌋`. -/
theorem schedule_paramOK {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ∀ p ∈ schedule N, ParamOK N p.1 p.2 := by
  obtain ⟨I, hlt, hI, h9, hmem⟩ := mem_schedule hN
  have h40 := h₀_eq
  have hr0 := r₀_eq
  have hcap : 2 * (Nat.log 2 N / 16) ≤ Nat.log 2 N / 8 := by omega
  intro p hp
  show h₀ ≤ p.1 ∧ p.1 + 1 ≤ p.2 ∧ p.2 ≤ Nat.log 2 N / 8
  rcases (hmem p).1 hp with rfl | ⟨i, hi, hp⟩ | hp
  · refine ⟨le_rfl, ?_, ?_⟩
    · show h₀ + 1 ≤ r₀
      omega
    · show r₀ ≤ Nat.log 2 N / 8
      omega
  · obtain ⟨b1, b2, b3, b4⟩ := fullStage_bounds i hp
    have h5 := rStart_ge (i + 1)
    have h6 := hlt i hi
    refine ⟨by omega, by omega, by omega⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := lastStage_bounds I hp
    have h6 := rStart_lt hN hlt
    have h7 : (dbl (h₀ + I, rStart I)).2 ≤ 2 * rStart I := by
      show 2 * (rStart I - (h₀ + I)) - 20 ≤ 2 * rStart I
      omega
    have h8 : 20 * (2 * (h₀ + I) + 81) ≤ (h₀ + I - 20) * (2 * (h₀ + I) + 81) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨b1, by omega, by omega⟩

/-- def::schedule: the schedule starts at `(h₀, r₀)`. -/
theorem schedule_head (N : ℕ) : (schedule N)[0]? = some (h₀, r₀) := rfl

theorem schedule_length_pos (N : ℕ) : 0 < (schedule N).length := by
  simp [schedule]

/-- def::schedule: consecutive pairs differ by a doubling update (`k = 2` in lem::renew) or by a
decreasing update (`k = 1`). -/
theorem schedule_step (N t : ℕ) (ht : t + 1 < (schedule N).length) :
    (schedule N)[t + 1] = dbl (schedule N)[t] ∨ (schedule N)[t + 1] = dec (schedule N)[t] := by
  exact (steps_stageParams (Nat.log 2 N / 16) (Nat.log 2 N) 0 r₀).getElem t ht

/-- prop::names (the last batch): the schedule ends at `h = h₀` with an exponent `r` such that
`2^r ≥ N^(1/32)`: the cells of the last batch have at most `N^(1 - 1/32)` vertices. -/
theorem schedule_last {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ∃ r, (schedule N).getLast? = some (h₀, r) ∧ Nat.log 2 N + 32 ≤ 32 * r := by
  obtain ⟨I, hlt, hI, h9, h4⟩ := schedule_eq hN
  have hl := lastStage_getLast I (rStart I)
  refine ⟨(dec^[h₀ + 2 * I] (dbl (h₀ + I, rStart I))).2, ?_, ?_⟩
  · rw [h4, List.getLast?_append, hl]
    rfl
  · have hm : (h₀, (dec^[h₀ + 2 * I] (dbl (h₀ + I, rStart I))).2) ∈ lastStage I (rStart I) := by
      refine mem_stage.2 ⟨h₀ + 2 * I, le_rfl, Prod.ext ?_ rfl⟩
      rw [dec_iterate_fst]
      show h₀ = 2 * (h₀ + I) - (h₀ + 2 * I)
      omega
    obtain ⟨-, -, -, b4, b5⟩ := lastStage_bounds I hm
    dsimp only at b4
    omega

/-- prop::names (the totals): the targets of all batches add up to at most `5 · 2^(-40) N`, so
that fewer than `10 · 2^(-40) N < N / 64` senders retire. -/
theorem schedule_sum {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ((schedule N).map fun p => (1 : ℚ) / 2 ^ p.1).sum ≤ 5 / 2 ^ 40 := by
  obtain ⟨I, -, -, -, h4⟩ := schedule_eq hN
  rw [h4, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have h1 := sum_fullStages I
  have h2 := lastStage_sum I (rStart I)
  have h3 : (0 : ℚ) < 2 / 2 ^ (h₀ + I) := by positivity
  have e : (2 : ℚ) ^ h₀ = 2 ^ 40 := by rw [h₀_eq]
  rw [e] at h1 h2
  dsimp only
  rw [e]
  linarith

/-- prop::names (the number of sends, for the union bound): at most `⌊log N⌋` sends (in fact
`O((1 + log log N)²)`). -/
theorem schedule_length {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    (schedule N).length ≤ Nat.log 2 N := by
  obtain ⟨I, -, -, h9, h4⟩ := schedule_eq hN
  rw [h4, List.length_append, List.length_cons, length_lastStage]
  have h1 := length_fullStages I
  have h2 := sq_le_two_pow I
  have h3 : I < 2 ^ I := Nat.lt_two_pow_self
  have h40 := h₀_eq
  have h5 : I * (h₀ + I) = 40 * I + I * I := by
    rw [h40]
    ring
  omega

/-- lem::renew (`h = O(1 + log log N)`): every `h` of the schedule is at most
`2 h₀ + 2 log log N`. -/
theorem schedule_h_le {N : ℕ} (hN : r₀ < Nat.log 2 N / 16) :
    ∀ p ∈ schedule N, p.1 ≤ 2 * h₀ + 2 * Nat.log 2 (Nat.log 2 N) := by
  obtain ⟨I, hlt, hI, h9, hmem⟩ := mem_schedule hN
  have hIL : I ≤ Nat.log 2 (Nat.log 2 N) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    have h1 : 0 < 2 ^ I := by positivity
    omega
  intro p hp
  rcases (hmem p).1 hp with rfl | ⟨i, hi, hp⟩ | hp
  · show h₀ ≤ 2 * h₀ + 2 * Nat.log 2 (Nat.log 2 N)
    omega
  · have b := (fullStage_bounds i hp).2.1
    omega
  · have b := (lastStage_bounds I hp).2.1
    omega

end GraphLinear.Naming
