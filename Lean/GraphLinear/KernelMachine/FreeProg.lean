import GraphLinear.KernelMachine.ForestRank
import GraphLinear.KernelMachine.FreeTrav
import GraphLinear.Routines.Queue
import GraphLinear.Routines.Radix
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Scopes

/-!
# The program of the stage `freeBlock`

The block of the free trees on the word RAM, at the variable base `t` and the array base `a` of
the graph. It reads the rows (arrays `a + 2`, `a + 3`), the kinds (array `a + 1003`), `n` (`t`)
and `1` (`t + 4`); it writes the variables `t + 3200, …, t + 3479` and the arrays
`a + 1036` (the output) and `a + 1100, …, a + 1259` (scratch).

1. `countFreeP`: the number `F` of free vertices into `t + 3200`; the constants `0`, `n + 1`,
   `2 n + 1` into `t + 3201, t + 3202, t + 3203`; the output array `a + 1036` of `F` cells.
2. `freeBody`, inside the scopes of the scratch arrays `DG, RD, QU, PAR, MK, RK, PT, KY1, KY2,
   ORD, CH, STK` (`a + 1100, …, a + 1112`, all of `n` cells except `EN = a + 1111` of `n + 1`):
   * `freePeelPhase`: degrees, the queue of leaf removal and the rounds `RD` (`freeRnd`);
   * `freeParPhase`: the parents `PAR` towards the centres (`freePar`) and the marks `MK = 1`;
   * `forestRankP` at `t + 3400`, `a + 1200`: the level ranks `RK` of the forest of `PAR`;
   * `freeKeyPhase`: the partners `PT` (`freePt`), the keys `KY1`, `KY2` and the number of trees in
     `t + 3204` (`freeNT`);
   * `freeSortPhase`: the radix sort of the vertices by the keys into `ORD` (`freeOrd`);
   * `freeKidsPhase`: the radix sort by parents and ranks, the children lists `CH` with the block
     ends `EN`;
   * `freeOutPhase`: for the first `freeNT` vertices of `ORD`, the centres of their trees, each
     followed by its traversal (`dfsProg`), into `a + 1036` (`freeOut`).

The windows: `countFreeP` `t + 3200`, `t + 3205, …, t + 3209`; `freePeelPhase`
`t + 3220, …, t + 3239`; `freeParPhase` `t + 3240, …, t + 3249`; `freeKeyPhase` `t + 3204`,
`t + 3260, …, t + 3289`; `freeSortPhase` `t + 3300, …, t + 3309`; `freeKidsPhase`
`t + 3310, …, t + 3319`; `freeOutPhase` `t + 3320, …, t + 3339`; `forestRankP`
`t + 3400, …, t + 3479`. Scratch of the radix sorts `a + 1120, …, a + 1124` and
`a + 1130, …, a + 1134`, of `forestRankP` `a + 1200, …, a + 1259`.
-/

namespace GraphLinear.KernelMachine

open Structured Routines

/-! ### The count -/

/-- The count of the free vertices into `t + 3200`. -/
def countFreeP (t a : ℕ) : Stmt :=
  .seq (.const (t + 3200) 0) <|
  forLoop (t + 3205) t (t + 3206) (t + 4) <|
    .seq (.load (t + 3207) (a + 1003) (t + 3205)) <|
    .seq (.alu .eq (t + 3207) (t + 3207) (t + 4)) <|
    .alu .add (t + 3200) (t + 3200) (t + 3207)

/-! ### The rounds of leaf removal -/

/-- The initialization at the vertex `v` in `t + 3220`: its degree `DG[v]`, the round `RD[v] = 0`,
and `v` enqueued when it is free with at most one neighbour. -/
def freePeelInit (t a : ℕ) : Stmt :=
  .seq (.load (t + 3222) (a + 3) (t + 3220)) <|
  .seq (.alu .add (t + 3223) (t + 3220) (t + 4)) <|
  .seq (.load (t + 3223) (a + 3) (t + 3223)) <|
  .seq (.alu .sub (t + 3224) (t + 3223) (t + 3222)) <|
  .seq (.store (a + 1100) (t + 3220) (t + 3224)) <|
  .seq (.store (a + 1101) (t + 3220) (t + 3201)) <|
  .seq (.load (t + 3225) (a + 1003) (t + 3220)) <|
  .seq (.alu .eq (t + 3225) (t + 3225) (t + 4)) <|
  .seq (.alu .lt (t + 3226) (t + 3224) (t + 3227)) <|
  .seq (.alu .mul (t + 3226) (t + 3226) (t + 3225)) <|
  .ite (t + 3226) (enq (a + 1102) (t + 3229) (t + 4) (t + 3220)) .skip

/-- One entry `u` of the row of the removed vertex (position in `t + 3232`, end in `t + 3233`):
decrement `DG[u]`; when it becomes `1`, enqueue `u` with the round in `t + 3231`. -/
def freePeelScan (t a : ℕ) : Stmt :=
  .seq (.load (t + 3235) (a + 2) (t + 3232)) <|
  .seq (.load (t + 3236) (a + 1100) (t + 3235)) <|
  .seq (.alu .sub (t + 3236) (t + 3236) (t + 4)) <|
  .seq (.store (a + 1100) (t + 3235) (t + 3236)) <|
  .seq (.alu .eq (t + 3237) (t + 3236) (t + 4)) <|
  .seq (.ite (t + 3237)
    (.seq (enq (a + 1102) (t + 3229) (t + 4) (t + 3235)) (.store (a + 1101) (t + 3235) (t + 3231)))
    .skip) <|
  .seq (.alu .add (t + 3232) (t + 3232) (t + 4)) <|
  .alu .lt (t + 3234) (t + 3232) (t + 3233)

/-- One removal: dequeue `x`, the round `RD[x] + 1` of the vertices it turns into leaves, the scan
of its row. -/
def freePeelRound (t a : ℕ) : Stmt :=
  .seq (deq (a + 1102) (t + 3228) (t + 4) (t + 3230)) <|
  .seq (.load (t + 3231) (a + 1101) (t + 3230)) <|
  .seq (.alu .add (t + 3231) (t + 3231) (t + 4)) <|
  .seq (.load (t + 3232) (a + 3) (t + 3230)) <|
  .seq (.alu .add (t + 3233) (t + 3230) (t + 4)) <|
  .seq (.load (t + 3233) (a + 3) (t + 3233)) <|
  .seq (.alu .lt (t + 3234) (t + 3232) (t + 3233)) <|
  .seq (.loop (t + 3234) (freePeelScan t a)) <|
  .alu .lt (t + 3238) (t + 3228) (t + 3229)

/-- **The rounds of simultaneous leaf removal** on the free vertices into `RD = a + 1101`
(`freeRnd`), with the degrees `DG = a + 1100` and the queue `QU = a + 1102`. -/
def freePeelPhase (t a : ℕ) : Stmt :=
  .seq (.const (t + 3227) 2) <| .seq (.const (t + 3228) 0) <| .seq (.const (t + 3229) 0) <|
  .seq (forLoop (t + 3220) t (t + 3221) (t + 4) (freePeelInit t a)) <|
  .seq (.alu .lt (t + 3238) (t + 3228) (t + 3229)) <|
  .loop (t + 3238) (freePeelRound t a)

/-! ### The parents -/

/-- One entry `u` of the row of `v`: the parent becomes `u + 1` when `RD[v] < RD[u]`. -/
def freeParScan (t a : ℕ) : Stmt :=
  .seq (.load (t + 3247) (a + 2) (t + 3244)) <|
  .seq (.load (t + 3248) (a + 1101) (t + 3247)) <|
  .seq (.alu .lt (t + 3249) (t + 3243) (t + 3248)) <|
  .seq (.ite (t + 3249) (.alu .add (t + 3242) (t + 3247) (t + 4)) .skip) <|
  .seq (.alu .add (t + 3244) (t + 3244) (t + 4)) <|
  .alu .lt (t + 3246) (t + 3244) (t + 3245)

/-- The vertex `v` in `t + 3240`: its parent `PAR[v]` and its mark `MK[v] = 1`. -/
def freeParBody (t a : ℕ) : Stmt :=
  .seq (.const (t + 3242) 0) <|
  .seq (.load (t + 3243) (a + 1101) (t + 3240)) <|
  .seq (.load (t + 3244) (a + 3) (t + 3240)) <|
  .seq (.alu .add (t + 3245) (t + 3240) (t + 4)) <|
  .seq (.load (t + 3245) (a + 3) (t + 3245)) <|
  .seq (.alu .lt (t + 3246) (t + 3244) (t + 3245)) <|
  .seq (.loop (t + 3246) (freeParScan t a)) <|
  .seq (.store (a + 1103) (t + 3240) (t + 3242)) <|
  .store (a + 1104) (t + 3240) (t + 4)

/-- **The parents towards the centres** `PAR = a + 1103` (`freePar`) and the marks
`MK = a + 1104`. -/
def freeParPhase (t a : ℕ) : Stmt := forLoop (t + 3240) t (t + 3241) (t + 4) (freeParBody t a)

/-! ### The keys of the trees -/

/-- One entry `u` of the row of the centre `v`: the partner becomes `u + 1` when `PAR[u] = 0`. -/
def freeKeyScan (t a : ℕ) : Stmt :=
  .seq (.load (t + 3270) (a + 2) (t + 3267)) <|
  .seq (.load (t + 3271) (a + 1103) (t + 3270)) <|
  .seq (.alu .eq (t + 3271) (t + 3271) (t + 3201)) <|
  .seq (.ite (t + 3271) (.alu .add (t + 3266) (t + 3270) (t + 4)) .skip) <|
  .seq (.alu .add (t + 3267) (t + 3267) (t + 4)) <|
  .alu .lt (t + 3269) (t + 3267) (t + 3268)

/-- The scan of the row of the centre `v` for its partner. -/
def freeKeyPt (t a : ℕ) : Stmt :=
  .seq (.load (t + 3267) (a + 3) (t + 3260)) <|
  .seq (.alu .add (t + 3268) (t + 3260) (t + 4)) <|
  .seq (.load (t + 3268) (a + 3) (t + 3268)) <|
  .seq (.alu .lt (t + 3269) (t + 3267) (t + 3268)) <|
  .loop (t + 3269) (freeKeyScan t a)

/-- The lead flag of a centre `v` with the partner `q = PT[v] - 1`: `RK[v] < RK[q]`, or equal
ranks and `v < q`. -/
def freeKeyLead (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 3275) (t + 3266) (t + 4)) <|
  .seq (.load (t + 3276) (a + 1105) (t + 3275)) <|
  .seq (.alu .lt (t + 3277) (t + 3272) (t + 3276)) <|
  .seq (.alu .eq (t + 3278) (t + 3272) (t + 3276)) <|
  .seq (.alu .lt (t + 3279) (t + 3260) (t + 3275)) <|
  .seq (.alu .mul (t + 3278) (t + 3278) (t + 3279)) <|
  .alu .add (t + 3274) (t + 3277) (t + 3278)

/-- The vertex `v` in `t + 3260`: the centre flag, the partner `PT[v]`, the lead flag, the keys
`KY1[v]`, `KY2[v]`, and the count of the lead centres in `t + 3204`. -/
def freeKeyBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 3262) (a + 1003) (t + 3260)) <|
  .seq (.alu .eq (t + 3262) (t + 3262) (t + 4)) <|
  .seq (.load (t + 3263) (a + 1103) (t + 3260)) <|
  .seq (.alu .eq (t + 3264) (t + 3263) (t + 3201)) <|
  .seq (.alu .mul (t + 3265) (t + 3262) (t + 3264)) <|
  .seq (.const (t + 3266) 0) <|
  .seq (.ite (t + 3265) (freeKeyPt t a) .skip) <|
  .seq (.store (a + 1106) (t + 3260) (t + 3266)) <|
  .seq (.load (t + 3272) (a + 1105) (t + 3260)) <|
  .seq (.alu .eq (t + 3273) (t + 3266) (t + 3201)) <|
  .seq (.ite (t + 3265) (.ite (t + 3273) (.const (t + 3274) 1) (freeKeyLead t a))
    (.const (t + 3274) 0)) <|
  .seq (.ite (t + 3274)
    (.seq (.ite (t + 3273) (.alu .add (t + 3280) (t + 3272) (t + 3201))
        (.alu .add (t + 3280) (t + 3272) t)) <|
      .seq (.ite (t + 3273) (.const (t + 3281) 0) (.alu .add (t + 3281) (t + 3276) (t + 4))) <|
      .alu .add (t + 3204) (t + 3204) (t + 4))
    (.seq (.alu .add (t + 3280) t t) (.const (t + 3281) 0))) <|
  .seq (.store (a + 1107) (t + 3260) (t + 3280)) <|
  .store (a + 1108) (t + 3260) (t + 3281)

/-- **The partners and the keys of the trees**: `PT = a + 1106` (`freePt`), `KY1 = a + 1107`,
`KY2 = a + 1108` (`freeKey1`, `freeKey2`) and the number of trees in `t + 3204` (`freeNT`). -/
def freeKeyPhase (t a : ℕ) : Stmt :=
  .seq (.const (t + 3204) 0) (forLoop (t + 3260) t (t + 3261) (t + 4) (freeKeyBody t a))

/-! ### The sorts -/

/-- Copy the first `lim` cells of `src` into `dst` (index `i`, flag `f`, value `x`). -/
def freeCopyP (i lim f one x src dst : ℕ) : Stmt :=
  forLoop i lim f one (.seq (.load x src i) (.store dst i x))

/-- **The order of the trees**: the vertices sorted stably by the keys `KY1`, `KY2` into
`ORD = a + 1109` (`freeOrd`). -/
def freeSortPhase (t a : ℕ) : Stmt :=
  radix2Prog (t + 3300) t (t + 3203) (t + 3202) (a + 1107) (a + 1108) (a + 1120) (a + 1121)
    (a + 1122) (a + 1123) (a + 1124) (freeCopyP (t + 3306) t (t + 3307) (t + 4) (t + 3308) (a +
      1124)
      (a + 1109))

/-- **The children lists**: the vertices sorted stably by parents and ranks into `CH = a + 1110`,
with the block ends in `EN = a + 1111`. -/
def freeKidsPhase (t a : ℕ) : Stmt :=
  radix2Prog (t + 3310) t (t + 3202) t (a + 1103) (a + 1105) (a + 1130) (a + 1131) (a + 1132)
    (a + 1133) (a + 1134)
    (.seq (freeCopyP (t + 3316) t (t + 3317) (t + 4) (t + 3318) (a + 1134) (a + 1110))
      (freeCopyP (t + 3316) (t + 3202) (t + 3317) (t + 4) (t + 3318) (a + 1133) (a + 1111)))

/-! ### The output -/

/-- The tree of the lead centre `ORD[i]` (`i` in `t + 3320`): the traversal of the lead centre,
then that of its partner, if any. -/
def freeOutBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 3330) (a + 1109) (t + 3320)) <|
  .seq (.load (t + 3323) (a + 1106) (t + 3330)) <|
  .seq (dfsProg (t + 3330) (t + 4) (a + 1110) (a + 1111) (a + 1112) (a + 1036)) <|
  .ite (t + 3323)
    (.seq (.alu .sub (t + 3330) (t + 3323) (t + 4))
      (dfsProg (t + 3330) (t + 4) (a + 1110) (a + 1111) (a + 1112) (a + 1036)))
    .skip

/-- **The output**: the trees of the first `freeNT` vertices of `ORD` into `a + 1036`
(`freeOut`), with the stack `STK = a + 1112`. -/
def freeOutPhase (t a : ℕ) : Stmt :=
  .seq (.const (t + 3331) 0) (forLoop (t + 3320) (t + 3204) (t + 3321) (t + 4) (freeOutBody t a))

/-! ### The stage -/

/-- The scratch arrays of the body with the variables of their lengths. -/
def freeScopes (t a : ℕ) : List (ℕ × ℕ) :=
  [(a + 1100, t), (a + 1101, t), (a + 1102, t), (a + 1103, t), (a + 1104, t), (a + 1105, t),
    (a + 1106, t), (a + 1107, t), (a + 1108, t), (a + 1109, t), (a + 1110, t),
    (a + 1111, t + 3202), (a + 1112, t)]

/-- The phases of the body. -/
def freePhases (t a : ℕ) : Stmt :=
  .seq (freePeelPhase t a) <| .seq (freeParPhase t a) <|
  .seq (forestRankP (t + 3400) (a + 1200) t (a + 1103) (a + 1104) (a + 1105)) <|
  .seq (freeKeyPhase t a) <| .seq (freeSortPhase t a) <| .seq (freeKidsPhase t a) (freeOutPhase t a)

/-- The block of the free trees, after the allocation of the output array. -/
def freeBody (t a : ℕ) : Stmt := scopes (freeScopes t a) (freePhases t a)

/-- **The program of the stage `freeBlock`.** -/
def freeBlockP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (countFreeP t a) <| .seq (.const (t + 3201) 0) <| .seq (.alu .add (t + 3202) t (t + 4)) <|
  .seq (.alu .add (t + 3203) (t + 3202) t) <|
  .scope (a + 1036) (t + 3200) <| .seq (freeBody t a) k

/-! ### The windows of the phases -/

/-- The variables written by `countFreeP`. -/
def freeCountV (t x : ℕ) : Prop := x = t + 3200 ∨ t + 3205 ≤ x ∧ x < t + 3210

/-- The variables written by `freePeelPhase`. -/
def freePeelV (t x : ℕ) : Prop := t + 3220 ≤ x ∧ x < t + 3240

/-- The variables written by `freeParPhase`. -/
def freeParV (t x : ℕ) : Prop := t + 3240 ≤ x ∧ x < t + 3250

/-- The variables written by `freeKeyPhase`. -/
def freeKeyV (t x : ℕ) : Prop := x = t + 3204 ∨ t + 3260 ≤ x ∧ x < t + 3290

/-- The variables written by `freeSortPhase`. -/
def freeSortV (t x : ℕ) : Prop := t + 3300 ≤ x ∧ x < t + 3310

/-- The variables written by `freeKidsPhase`. -/
def freeKidsV (t x : ℕ) : Prop := t + 3310 ≤ x ∧ x < t + 3320

/-- The variables written by `freeOutPhase`. -/
def freeOutV (t x : ℕ) : Prop := t + 3320 ≤ x ∧ x < t + 3340

/-! ### Syntactic facts -/

theorem countFreeP_assigns {t a x : ℕ} (h : (countFreeP t a).Assigns x) : freeCountV t x := by
  simp only [countFreeP, forLoop, Stmt.Assigns] at h
  unfold freeCountV
  omega

theorem countFreeP_writes {t a B : ℕ} : ¬ (countFreeP t a).Writes B := by
  simp [countFreeP, forLoop, Stmt.Writes]

theorem freePeelPhase_assigns {t a x : ℕ} (h : (freePeelPhase t a).Assigns x) :
    freePeelV t x := by
  simp only [freePeelPhase, freePeelInit, freePeelRound, freePeelScan, forLoop, enq, deq,
    Stmt.Assigns, or_false, false_or] at h
  unfold freePeelV
  omega

theorem freePeelPhase_writes {t a B : ℕ} (h : (freePeelPhase t a).Writes B) :
    B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102 := by
  simp only [freePeelPhase, freePeelInit, freePeelRound, freePeelScan, forLoop, enq, deq,
    Stmt.Writes, or_false, false_or] at h
  omega

theorem freeParPhase_assigns {t a x : ℕ} (h : (freeParPhase t a).Assigns x) :
    freeParV t x := by
  simp only [freeParPhase, freeParBody, freeParScan, forLoop, Stmt.Assigns, or_false] at h
  unfold freeParV
  omega

theorem freeParPhase_writes {t a B : ℕ} (h : (freeParPhase t a).Writes B) :
    B = a + 1103 ∨ B = a + 1104 := by
  simp only [freeParPhase, freeParBody, freeParScan, forLoop, Stmt.Writes, or_false,
    false_or] at h
  omega

theorem freeKeyPhase_assigns {t a x : ℕ} (h : (freeKeyPhase t a).Assigns x) :
    freeKeyV t x := by
  simp only [freeKeyPhase, freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead, forLoop,
    Stmt.Assigns, or_false, false_or] at h
  unfold freeKeyV
  omega

theorem freeKeyPhase_writes {t a B : ℕ} (h : (freeKeyPhase t a).Writes B) :
    B = a + 1106 ∨ B = a + 1107 ∨ B = a + 1108 := by
  simp only [freeKeyPhase, freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead, forLoop,
    Stmt.Writes, or_false, false_or] at h
  omega

theorem freeSortPhase_assigns {t a x : ℕ} (h : (freeSortPhase t a).Assigns x) :
    freeSortV t x := by
  simp only [freeSortPhase, freeCopyP, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass,
    iotaRound, countPass, countRound, prefixPass, prefixRound, placePass, placeRound, forLoop,
    Stmt.Assigns, or_false, false_or] at h
  unfold freeSortV
  omega

theorem freeSortPhase_writes {t a B : ℕ} (h : (freeSortPhase t a).Writes B) :
    B = a + 1109 ∨ a + 1120 ≤ B ∧ B < a + 1125 := by
  simp only [freeSortPhase, freeCopyP, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass,
    iotaRound, countPass, countRound, prefixPass, prefixRound, placePass, placeRound, forLoop,
    Stmt.Writes, or_false, false_or] at h
  omega

theorem freeKidsPhase_assigns {t a x : ℕ} (h : (freeKidsPhase t a).Assigns x) :
    freeKidsV t x := by
  simp only [freeKidsPhase, freeCopyP, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass,
    iotaRound, countPass, countRound, prefixPass, prefixRound, placePass, placeRound, forLoop,
    Stmt.Assigns, or_false, false_or] at h
  unfold freeKidsV
  omega

theorem freeKidsPhase_writes {t a B : ℕ} (h : (freeKidsPhase t a).Writes B) :
    B = a + 1110 ∨ B = a + 1111 ∨ a + 1130 ≤ B ∧ B < a + 1135 := by
  simp only [freeKidsPhase, freeCopyP, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass,
    iotaRound, countPass, countRound, prefixPass, prefixRound, placePass, placeRound, forLoop,
    Stmt.Writes, or_false, false_or] at h
  omega

theorem freeOutPhase_assigns {t a x : ℕ} (h : (freeOutPhase t a).Assigns x) :
    freeOutV t x := by
  simp only [freeOutPhase, freeOutBody, dfsProg, popRound, pushRound, forLoop, Stmt.Assigns,
    or_false, false_or] at h
  unfold freeOutV
  omega

theorem freeOutPhase_writes {t a B : ℕ} (h : (freeOutPhase t a).Writes B) :
    B = a + 1036 ∨ B = a + 1112 := by
  simp only [freeOutPhase, freeOutBody, dfsProg, popRound, pushRound, forLoop, Stmt.Writes,
    or_false, false_or] at h
  omega

/-- No phase but `forestRankP` reads or prints, moves the tape or pushes. -/
theorem freePhases_syn {t a : ℕ} :
    (¬ (countFreeP t a).Reads ∧ ¬ (countFreeP t a).Prints ∧ ¬ (countFreeP t a).Moves ∧
      ∀ A, ¬ (countFreeP t a).Pushes A) ∧
    (¬ (freePeelPhase t a).Reads ∧ ¬ (freePeelPhase t a).Prints ∧
      ¬ (freePeelPhase t a).Moves ∧ ∀ A, ¬ (freePeelPhase t a).Pushes A) ∧
    (¬ (freeParPhase t a).Reads ∧ ¬ (freeParPhase t a).Prints ∧
      ¬ (freeParPhase t a).Moves ∧ ∀ A, ¬ (freeParPhase t a).Pushes A) ∧
    (¬ (freeKeyPhase t a).Reads ∧ ¬ (freeKeyPhase t a).Prints ∧
      ¬ (freeKeyPhase t a).Moves ∧ ∀ A, ¬ (freeKeyPhase t a).Pushes A) ∧
    (¬ (freeSortPhase t a).Reads ∧ ¬ (freeSortPhase t a).Prints ∧
      ¬ (freeSortPhase t a).Moves ∧ ∀ A, ¬ (freeSortPhase t a).Pushes A) ∧
    (¬ (freeKidsPhase t a).Reads ∧ ¬ (freeKidsPhase t a).Prints ∧
      ¬ (freeKidsPhase t a).Moves ∧ ∀ A, ¬ (freeKidsPhase t a).Pushes A) ∧
    (¬ (freeOutPhase t a).Reads ∧ ¬ (freeOutPhase t a).Prints ∧
      ¬ (freeOutPhase t a).Moves ∧ ∀ A, ¬ (freeOutPhase t a).Pushes A) := by
  simp [countFreeP, freePeelPhase, freePeelInit, freePeelRound, freePeelScan, freeParPhase,
    freeParBody, freeParScan, freeKeyPhase, freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead,
    freeSortPhase, freeKidsPhase, freeCopyP, radix2Prog, sortIdxProg, csortProg, csortBody,
    iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound, placePass, placeRound,
    freeOutPhase, freeOutBody, dfsProg, popRound, pushRound, forLoop, enq, deq, Stmt.Reads,
    Stmt.Prints, Stmt.Moves, Stmt.Pushes]

end GraphLinear.KernelMachine
