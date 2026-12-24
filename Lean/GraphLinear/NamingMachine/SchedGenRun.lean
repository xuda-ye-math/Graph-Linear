import GraphLinear.NamingMachine.SchedGen

/-!
# The generator of the schedule on the word RAM: the run

propagation def::schedule: the run of `schedGenImpl` above the threshold `r₀ < ⌊L / 16⌋`.
By `Naming.schedule_eq` the schedule is the first pair, `I` complete stages and one last stage;
the loop over the stages keeps the invariant that the pairs before stage `i` are written
(`SchedGen.pre`) and stops after the last stage with all of `schedule N` written
(`SchedGen.loop_wp`). Every value is at most `L` (the exponents stay below `2 ⌊L / 16⌋` and
the `h` below `2 (h₀ + I)`), and there are at most `L` pairs (`Naming.schedule_length`), so the
`2 L` cells of `SCH` suffice. Each stage costs at most `16` operations per written pair, so
the program costs at most `16 L` operations (`schedGenImpl_spec`).
-/

namespace GraphLinear.NamingMachine

open Structured
open Naming (schedule h₀ r₀ dbl dec decRun fullStage lastStage rStart)

namespace SchedGen

/-- The pairs before stage `i` when the earlier stages are complete. -/
def pre (i : ℕ) : List (ℕ × ℕ) :=
  (h₀, r₀) :: (List.range i).flatMap fun k => fullStage k (rStart k)

/-- A complete stage appends its pairs. -/
theorem pre_succ (i : ℕ) : pre (i + 1) = pre i ++ fullStage i (rStart i) := by
  simp [pre, List.range_succ, List.flatMap_append]

/-- The written prefix grows with the stages. -/
theorem length_pre_mono {i j : ℕ} (h : i ≤ j) : (pre i).length ≤ (pre j).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [pre_succ, List.length_append]
    omega

variable {w v d : ℕ}

/-- The start: the constants, `⌊L / 16⌋` and the first pair `(h₀, r₀)` written. Fifteen
operations. -/
theorem init_wp {L : ℕ} {σ : HState} (hL : σ.var (v + 26) = L)
    (hlen : (σ.arr (d + 28)).length = 2 * L) (h1 : 1 ≤ L) (hw : 4 * L < 2 ^ w)
    (hw10 : 10 ^ 10 < 2 ^ w) :
    WP w (init v d) (fun k ρ => k = 15 ∧ ∃ c, St v d L (pre 0) (h₀ + 0, rStart 0) c 1 ρ) σ := by
  have h16 : 16384 < 2 ^ w := by
    have : (16384 : ℕ) < 10 ^ 10 := by norm_num
    omega
  have e1 : pre 0 = [] ++ [(40, 16384)] := by simp [pre, Naming.h₀_eq, Naming.r₀_eq]
  have e2 : (h₀ + 0, rStart 0) = (40, 16384) := by simp [Naming.h₀_eq, Naming.r₀_eq, rStart]
  rw [e1, e2]
  subst hL
  wp_simp [SchedGen.init]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, h16, ?_⟩
  refine (pushPair_wp (L := σ.var (v + 26)) (l := []) (q := (40, 16384)) (c := σ.var (v + 47))
    (f := σ.var (v + 48)) ?_ (by simp only [List.length_nil]; omega) (by omega)).mono ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hlen, pairVals]
  · rintro k ρ ⟨rfl, hS⟩
    exact ⟨by omega, rfl, σ.var (v + 47), hS.setFl 1⟩

/-- The invariant of the loop over the stages after a cost `k`: either the stages before
`i ≤ I` are complete, the current pair is `(h₀ + i, rStart i)` and the flag is set, or the
whole schedule is written and the flag is cleared; the cost is paid by `16` per written pair. -/
def Inv (v d N I : ℕ) (k : ℕ) (ρ : HState) : Prop :=
  (∃ i c, i ≤ I ∧ St v d (Nat.log 2 N) (pre i) (h₀ + i, rStart i) c 1 ρ ∧
    k + 16 ≤ 16 * (pre i).length) ∨
  (∃ q c, St v d (Nat.log 2 N) (schedule N) q c 0 ρ ∧ k + 16 ≤ 16 * (schedule N).length)

/-- The variant of the loop over the stages. -/
def var (v I : ℕ) (ρ : HState) : ℕ := if ρ.var (v + 48) = 0 then 0 else h₀ + I + 1 - ρ.var (v + 43)

/-- **The loop over the stages**, above the threshold, with the stages unrolled by
`Naming.schedule_eq`: it writes the whole schedule. -/
theorem loop_wp {N I c : ℕ} {ρ : HState} (hth : r₀ < Nat.log 2 N / 16)
    (hlt : ∀ i < I, (dbl (h₀ + i, rStart i)).2 < Nat.log 2 N / 16)
    (hI : Nat.log 2 N / 16 ≤ (dbl (h₀ + I, rStart I)).2) (h9 : 9652 * 2 ^ I < Nat.log 2 N / 16)
    (h4 : schedule N = (h₀, r₀) :: ((List.range I).flatMap fun i => fullStage i (rStart i)) ++
      lastStage I (rStart I))
    (hw : 4 * Nat.log 2 N < 2 ^ w)
    (hS : St v d (Nat.log 2 N) (pre 0) (h₀ + 0, rStart 0) c 1 ρ) :
    WP w (.loop (v + 48) (stage v d)) (fun k ρ' => k + 15 ≤ 16 * (schedule N).length ∧
      ∃ q c, St v d (Nat.log 2 N) (schedule N) q c 0 ρ') ρ := by
  have hsched : schedule N = pre I ++ lastStage I (rStart I) := by
    rw [h4, pre, List.cons_append]
  have hlen := Naming.schedule_length hth
  have h40 := Naming.h₀_eq
  have hI2 : I < 2 ^ I := Nat.lt_two_pow_self
  refine wp_loop (Inv v d N I) (var v I) ?_ ?_ (Or.inl ⟨0, c, Nat.zero_le _, hS, ?_⟩)
  · rintro k ρ (⟨i, c, hi, hS, hk⟩ | ⟨q, c, hS, hk⟩) hfl
    · have hR : rStart i < Nat.log 2 N / 16 :=
        Naming.rStart_lt hth fun j hj => hlt j (by omega)
      rcases Nat.lt_or_ge i I with hiI | hiI
      · have hl : (pre i).length + (h₀ + i) ≤ Nat.log 2 N := by
          have h1 := length_pre_mono (Nat.succ_le_of_lt hiI)
          rw [pre_succ, List.length_append, Naming.length_fullStage] at h1
          have h2 : (pre I).length ≤ (schedule N).length := by
            rw [hsched, List.length_append]
            omega
          omega
        refine (stage_full_wp hS (hlt i hiI) (by omega) hl (by omega) (by omega)
          (by omega)).mono ?_
        rintro k' ρ' ⟨rfl, hS'⟩
        have e : dec^[h₀ + i - 1] (dbl (h₀ + i, rStart i)) = (h₀ + (i + 1), rStart (i + 1)) := by
          refine Prod.ext ?_ rfl
          rw [Naming.dec_iterate_fst]
          show 2 * (h₀ + i) - (h₀ + i - 1) = h₀ + (i + 1)
          omega
        have e2 : pre i ++ (dbl (h₀ + i, rStart i) :: decRun (dbl (h₀ + i, rStart i)) (h₀ + i - 1))
            = pre (i + 1) := by
          rw [pre_succ]
          rfl
        rw [e, e2] at hS'
        refine ⟨Or.inl ⟨i + 1, 0, by omega, hS', ?_⟩, ?_⟩
        · rw [pre_succ, List.length_append, Naming.length_fullStage]
          omega
        · simp only [var, hS'.fl, hS.fl, hS'.h, hS.h, one_ne_zero, reduceIte]
          omega
      · obtain rfl : i = I := le_antisymm hi hiI
        have hl : (pre i).length + 1 + (2 * (h₀ + i) - 40) ≤ Nat.log 2 N := by
          have h2 := congrArg List.length hsched
          rw [List.length_append, Naming.length_lastStage] at h2
          omega
        refine (stage_last_wp hS hI (by omega) hl (by omega) (by omega) (by omega)).mono ?_
        rintro k' ρ' ⟨rfl, hS'⟩
        have e : 2 * (h₀ + i) - 40 = h₀ + 2 * i := by omega
        rw [e] at hS'
        have e2 : pre i ++ (dbl (h₀ + i, rStart i) :: decRun (dbl (h₀ + i, rStart i)) (h₀ + 2 * i))
            = schedule N := hsched.symm
        rw [e2] at hS'
        refine ⟨Or.inr ⟨_, 0, hS', ?_⟩, ?_⟩
        · have h2 := congrArg List.length hsched
          rw [List.length_append, Naming.length_lastStage] at h2
          rw [e] at *
          omega
        · simp only [var, hS'.fl, hS.fl, hS.h, one_ne_zero, reduceIte]
          omega
    · exact absurd hS.fl hfl
  · rintro k ρ (⟨i, c, hi, hS, hk⟩ | ⟨q, c, hS, hk⟩) hfl
    · rw [hS.fl] at hfl
      exact absurd hfl one_ne_zero
    · exact ⟨by omega, q, c, hS⟩
  · simp [pre]

end SchedGen

open SchedGen in
/-- **The schedule** (def::schedule): `schedGenImpl` meets `SchedGenSpec`; it costs at most
`16 L` operations. -/
theorem schedGenImpl_spec : SchedGenSpec schedGenImpl := by
  intro w t v d N σ hN hL hth h1 ht hw10 hw4 hlen
  obtain ⟨I, hlt, hI, h9, h4⟩ := Naming.schedule_eq hth
  have hlenS := Naming.schedule_length hth
  have hmain : WP w (schedGenImpl t v d) (fun k τ => k ≤ 16 * (schedule N).length ∧
      ∃ q c, St v d (Nat.log 2 N) (schedule N) q c 0 τ) σ := by
    rw [schedGenImpl, wp_seq]
    refine (init_wp hL hlen (by omega) hw4 hw10).mono ?_
    rintro k ρ ⟨rfl, c, hS⟩
    refine (loop_wp hth hlt hI h9 h4 hw4 hS).mono ?_
    rintro k' τ ⟨hk', q, c', hS'⟩
    exact ⟨by omega, q, c', hS'⟩
  refine (hmain.frame'.used_frame ?_).mono ?_
  · intro A _
    simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair, Stmt.Pushes]
  · rintro k τ ⟨⟨⟨hk, q, c, hS⟩, hF⟩, hU⟩
    have hwr : ∀ B, B ≠ d + 28 → τ.arr B = σ.arr B := fun B hB => hF.arr B (by
      simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Writes, hB])
    refine ⟨by omega, hS.cnt, hS.sch, ⟨⟨fun x hx => hF.var x ?_, fun B hB => hwr B hB, hF.live,
      hU, hF.out ?_, (hF.tape ?_).1, (hF.tape ?_).2⟩, hF.inp ?_, fun B => ?_⟩⟩
    · simp only [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Assigns, false_or]
      beta_reduce at hx
      omega
    · simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Prints]
    · simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Moves]
    · simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Moves]
    · simp [schedGenImpl, SchedGen.init, stage, dblStep, decLoop, decStep, pushPair,
        Stmt.Reads]
    · by_cases hB : B = d + 28
      · rw [hB, hS.len, hlen]
      · rw [hwr B hB]

end GraphLinear.NamingMachine
