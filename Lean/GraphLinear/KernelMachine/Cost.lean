import GraphLinear.Kernel.Checks
import GraphLinear.KernelMachine.Branch

/-!
# The kernel procedure on the machine: the cost of the branch

With `X = n + m + 1`, `u` the number of ambiguous vertices and `KK = 40300 + 3 cS + regBound S`:

* `runCost_stagesG_le`: the branch on the first graph costs at most
  `KK X + 100 (ℓ² + 1) + localShare (locCost A j W) u`, where
  `localShare c u = 20 (u + 1)² + c u` is the share of the local canonization (the `u × u`
  table of the small relation and the local routine);
* `runCost_stagesG_of_declines`: at most `12920 X + 100 (ℓ² + 1) + 2` when the procedure
  declines;
* `runCost_stagesH_le`: in the comparison mode every step on the second graph is charged to the
  number `U` of ambiguous vertices of the first graph, whatever the second graph is;
* `exit_sound`, `exit_iff_checks`: the rejections of the comparison mode never reject a graph
  isomorphic to an accepted first graph, and are exactly the differences of the checked values.

`localShare_le` bounds the share of the local canonization by the canonization bound of the
model: the gadget has at most `27 (u + 1)⁴` points and `b (27 (u + 1)⁴) ≤ 9 b u`, so for `j ≥ 1`
the share is at most `(18200 + regBound W) f (A 9^j + 8) j u`. With `sq_scale_le` for the scale
of the algorithm this gives the kernel share of the counted cost
(`runCost_stagesG_le_counted`, `runCost_stagesH_le_counted`):
`branchConst cS S W * (n + m + 1 + f (A 9^j + 8) j u)`.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Decomp HEGraph Kernel Routines Routines.Local

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)} {ℓ U : ℕ}
  {loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)} {R : Procs} {W : Program} {A j cS : ℕ}
  {S : Program} {t a : ℕ}

/-! ### The cost of the stages -/

/-- The constant of the linear part of the cost of the branch. -/
def KK (cS : ℕ) (S : Program) : ℕ := 40300 + 3 * cS + Program.regBound S

/-- The share of the local canonization on `u` points: the `u × u` table of the small relation
and the local routine. -/
def localShare (c : ℕ → ℕ) (u : ℕ) : ℕ := 20 * (u + 1) ^ 2 + c u

theorem costOf_front : costOf (frontStages G es ℓ R t a) =
    12920 * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1) + 2 := by
  simp only [costOf, frontStages, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    decompose, leaves, firstTest, balls, seedNames, messages, colours, testStage]
  ring

theorem costOf_back : costOf (backStages G es ℓ loc R W A j cS S t a) =
    (27340 + 3 * cS + Program.regBound S) * (n + es.length + 1) +
      localShare (locCost A j W) (numAmbiguous G ℓ) := by
  simp only [costOf, backStages, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    decoRanks, words, records, small, localStage, positions, treeTrav, pathSort, cycBlock,
    freeBlock, emit, localShare]
  ring

theorem KK_mul (cS : ℕ) (S : Program) (X : ℕ) : KK cS S * X =
    12920 * X + (27340 + 3 * cS + Program.regBound S) * X + 40 * X := by
  rw [KK]
  ring

/-- **The cost of the branch on the first graph**: linear in `n + m`, plus the share of one
local canonization on `u = numAmbiguous G ℓ` points. -/
theorem runCost_stagesG_le :
    runCost (stagesG G es ℓ loc R W A j cS S t a) ≤
      KK cS S * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1) +
        localShare (locCost A j W) (numAmbiguous G ℓ) := by
  refine (runCost_le_costOf _).trans ?_
  rw [stagesG, costOf_append, costOf_front, costOf_back, KK_mul]
  omega

/-- **The cost of the branch when the kernel procedure declines**: linear in `n + m`, without
any local canonization. -/
theorem runCost_stagesG_of_declines (h : ¬ KernelAccepts G ℓ) :
    runCost (stagesG G es ℓ loc R W A j cS S t a) ≤
      12920 * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1) + 2 := by
  rw [stagesG, (runCost_append _ _).2 (decOf_front.2 h),
    ← costOf_front (G := G) (es := es) (ℓ := ℓ) (R := R) (t := t) (a := a)]
  exact runCost_le_costOf _

/-- **The cost of the branch in the comparison mode**: linear in `n + m`, plus the share of one
local canonization on `U` points, the number of ambiguous vertices of the first graph, whatever
the second graph is. -/
theorem runCost_stagesH_le :
    runCost (stagesH G es ℓ U loc R W A j cS S t a) + 2 ≤
      KK cS S * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1) + localShare (locCost A j W) U := by
  have hf := runCost_le_costOf (frontStages G es ℓ R t a)
  rw [costOf_front] at hf
  rw [KK_mul, stagesH]
  by_cases hd : decOf (frontStages G es ℓ R t a)
  · rw [(runCost_append _ _).2 hd]
    omega
  · have h1 := (runCost_append (frontStages G es ℓ R t a)
      (guardStage t 998 1800 3600 (numAmbiguous G ℓ = U) ::
        backStages G es ℓ loc R W A j cS S t a)).1
    have h4 : (guardStage t 998 1800 3600 (numAmbiguous G ℓ = U)).cost = 2 := rfl
    by_cases hu : numAmbiguous G ℓ = U
    · have h2 := runCost_cons_of_not_dec
        (S := guardStage t 998 1800 3600 (numAmbiguous G ℓ = U))
        (backStages G es ℓ loc R W A j cS S t a) (not_not.2 hu)
      have h3 := runCost_le_costOf (backStages G es ℓ loc R W A j cS S t a)
      rw [costOf_back, hu] at h3
      omega
    · have h2 := runCost_cons_of_dec (S := guardStage t 998 1800 3600 (numAmbiguous G ℓ = U))
        (backStages G es ℓ loc R W A j cS S t a) hu
      omega

/-! ### The rejections of the comparison mode -/

/-- The rejection of the comparison mode is sound: a graph isomorphic to an accepted graph is
accepted and has the same number of ambiguous vertices. -/
theorem exit_sound {G H : Graph n} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {ℓ : ℕ} (hG : KernelAccepts G ℓ) :
    ¬ (¬ KernelAccepts H ℓ ∨ numAmbiguous H ℓ ≠ numAmbiguous G ℓ) := by
  rintro (h | h)
  · exact h ((kernelAccepts_iso e ℓ).2 hG)
  · exact h (numAmbiguous_iso e ℓ)

/-- On an accepted first graph, the comparison mode rejects the second graph exactly when its
checked values (the two test bits and the number of ambiguous vertices) differ from those of
the first graph. -/
theorem exit_iff_checks {G H : Graph n} [DecidableRel G.Adj] [DecidableRel H.Adj] {ℓ : ℕ}
    (hG : KernelAccepts G ℓ) :
    (¬ KernelAccepts H ℓ ∨ numAmbiguous H ℓ ≠ numAmbiguous G ℓ) ↔
      ¬ ((kernelChecks H ℓ).firstTest = (kernelChecks G ℓ).firstTest ∧
        (kernelChecks H ℓ).numAmbiguous = (kernelChecks G ℓ).numAmbiguous ∧
        (kernelChecks H ℓ).secondTest = (kernelChecks G ℓ).secondTest) := by
  have hG' := (kernelAccepts_iff_checks G ℓ).1 hG
  have e1 : (kernelChecks H ℓ).numAmbiguous = numAmbiguous H ℓ := rfl
  have e2 : (kernelChecks G ℓ).numAmbiguous = numAmbiguous G ℓ := rfl
  rw [kernelAccepts_iff_checks H ℓ, hG'.1, hG'.2, e1, e2]
  tauto

/-! ### The scale and the canonization bound -/

theorem sq_le_two_pow_succ : ∀ B : ℕ, B ^ 2 ≤ 2 ^ (B + 1)
  | 0 => by norm_num
  | k + 1 => by
    have ih := sq_le_two_pow_succ k
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have e : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [e, pow_succ 2 (k + 1)]
    omega

/-- The scale of the algorithm satisfies the bound used for the capped product of the first
test. -/
theorem sq_scale_le (n : ℕ) : Scales.ℓ n ^ 2 ≤ 4 * (n + 1) := by
  have hB : Scales.b n ^ 2 ≤ 4 * (n + 1) := by
    have h1 := Scales.two_pow_b_sub_one_lt n
    have h2 := Scales.one_le_b n
    have h3 := sq_le_two_pow_succ (Scales.b n)
    have h4 : 2 ^ (Scales.b n + 1) = 4 * 2 ^ (Scales.b n - 1) := by
      rw [show Scales.b n + 1 = Scales.b n - 1 + 2 by omega, pow_add]
      ring
    omega
  have hc : Nat.clog 2 (Scales.b n) ≤ Scales.b n :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rcases le_total (Nat.clog 2 (Scales.b n)) 2 with h | h
  · rw [Scales.ℓ, max_eq_left h]
    omega
  · rw [Scales.ℓ, max_eq_right h]
    exact (Nat.pow_le_pow_left hc 2).trans hB

/-- The bit length of the order of the gadget is at most nine times the bit length of the
number of points. -/
theorem b_gadget_le (u : ℕ) : Scales.b (27 * (u + 1) ^ 4) ≤ 9 * Scales.b u := by
  refine Nat.clog_le_of_le_pow ?_
  have h4 : (u + 1) ^ 4 ≤ (u + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h5 : 32 ≤ (u + 2) ^ 5 :=
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ (u + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h0 : 1 ≤ (u + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc 27 * (u + 1) ^ 4 + 2 ≤ (u + 2) ^ 4 * 32 := by omega
    _ ≤ (u + 2) ^ 4 * (u + 2) ^ 5 := Nat.mul_le_mul_left _ h5
    _ = (u + 2) ^ 9 := by ring
    _ ≤ (2 ^ Scales.b u) ^ 9 := Nat.pow_le_pow_left (Scales.add_two_le_two_pow_b u) 9
    _ = 2 ^ (9 * Scales.b u) := by rw [← pow_mul, mul_comm]

/-- The canonization bound at the order of the gadget is a canonization bound at the number of
points, with the constant `A 9^j`. -/
theorem f_gadget_le (A j u : ℕ) :
    Scales.f A j (27 * (u + 1) ^ 4) ≤ Scales.f (A * 9 ^ j) j u := by
  refine Nat.pow_le_pow_right two_pos ?_
  calc A * Scales.b (27 * (u + 1) ^ 4) ^ j ≤ A * (9 * Scales.b u) ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b_gadget_le u) j)
    _ = A * 9 ^ j * Scales.b u ^ j := by rw [mul_pow, mul_assoc]

/-- **The share of the local canonization is a canonization bound**: for the constants `A`, `j`
of the Wiebking hypothesis, with the constant `A 9^j + 8`. -/
theorem localShare_le (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (W : Program) (u : ℕ) :
    localShare (locCost A j W) u ≤
      (18200 + Program.regBound W) * Scales.f (A * 9 ^ j + 8) j u := by
  have h1 := localCost_le A j W u
  have hf := (f_gadget_le A j u).trans (Scales.f_mono_A j u (Nat.le_add_right _ 8))
  have h8 : (u + 2) ^ 8 ≤ Scales.f (A * 9 ^ j + 8) j u :=
    (Scales.add_two_pow_le_f 8 u hj).trans (Scales.f_mono_A j u (Nat.le_add_left _ _))
  have hu1 : (u + 1) ^ 8 ≤ (u + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hu2 : (u + 1) ^ 2 ≤ (u + 2) ^ 8 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hu3 : u ≤ (u + 2) ^ 8 :=
    (Nat.le_add_right u 2).trans (Nat.le_self_pow (by norm_num) _)
  have hpos := Scales.one_le_f (A * 9 ^ j + 8) j u
  have hr : Program.regBound W ≤ Program.regBound W * Scales.f (A * 9 ^ j + 8) j u :=
    Nat.le_mul_of_pos_right _ hpos
  rw [localShare, locCost, add_mul]
  omega

/-- The constant of the cost of the kernel branch against the counted cost. -/
def branchConst (cS : ℕ) (S W : Program) : ℕ := KK cS S + Program.regBound W + 18700

theorem linear_add_share_le (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (cS : ℕ) (S W : Program)
    (n X u : ℕ) (hX : n + 1 ≤ X) :
    KK cS S * X + 100 * (Scales.ℓ n ^ 2 + 1) + localShare (locCost A j W) u ≤
      branchConst cS S W * (X + Scales.f (A * 9 ^ j + 8) j u) := by
  have h1 := localShare_le A hj W u
  have h2 := sq_scale_le n
  have h3 : (KK cS S + 500) * X ≤ branchConst cS S W * X :=
    Nat.mul_le_mul_right _ (by unfold branchConst; omega)
  have h4 : (18200 + Program.regBound W) * Scales.f (A * 9 ^ j + 8) j u ≤
      branchConst cS S W * Scales.f (A * 9 ^ j + 8) j u :=
    Nat.mul_le_mul_right _ (by unfold branchConst; omega)
  rw [Nat.mul_add (branchConst cS S W)]
  rw [add_mul] at h3
  omega

/-- **The cost of the kernel branch against the counted cost** (`kernel prop::completion`,
`model lem::relations`): at the scale of the algorithm and for `j ≥ 1`, the branch on the first
graph costs at most a constant times `n + m + 1 + f (A 9^j + 8) j u`, with `u` the number of
ambiguous vertices. -/
theorem runCost_stagesG_le_counted (hj : 1 ≤ j) :
    runCost (stagesG G es (Scales.ℓ n) loc R W A j cS S t a) ≤
      branchConst cS S W * (n + es.length + 1 +
        Scales.f (A * 9 ^ j + 8) j (numAmbiguous G (Scales.ℓ n))) :=
  runCost_stagesG_le.trans (linear_add_share_le A hj cS S W n _ _ (by omega))

/-- **The cost of the comparison mode against the counted cost of the first graph**: at most
the same constant times `n + m + 1 + f (A 9^j + 8) j U`, whatever the second graph is. -/
theorem runCost_stagesH_le_counted (hj : 1 ≤ j) :
    runCost (stagesH G es (Scales.ℓ n) U loc R W A j cS S t a) + 2 ≤
      branchConst cS S W * (n + es.length + 1 + Scales.f (A * 9 ^ j + 8) j U) :=
  runCost_stagesH_le.trans (linear_add_share_le A hj cS S W n _ _ (by omega))

end GraphLinear.KernelMachine
