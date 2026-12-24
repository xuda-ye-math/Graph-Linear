import GraphLinear.KernelMachine.CycMidB
import GraphLinear.KernelMachine.Contracts

/-!
# The program of the stage `cycBlock`

`cycBlockP cS S t a k`: the constants (`t + 2901` zero, `t + 2902` the number `n + 1` of keys
of the parents), the count of the block (`cycCountPhase`), the allocation of the output array
`a + 1035` with this count (also kept in the variable `t + 2900`), the block itself
(`cycBody`: the children lists again, then `cycMid`) and the continuation. The variables of the
stage are `t + 2900, …, t + 3199`, its scratch arrays `a + 1100, …, a + 1219`
(`cycCountPhase_assigns`, `cycBody_assigns`, `cycBody_writes`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Routines Decomp Kernel

/-- The block of the pure cycles, after the allocation of the output array. -/
def cycBody (cS : ℕ) (S : Machine.Program) (t a : ℕ) : Stmt :=
  radix2Prog (t + 2910) t (t + 2902) t (a + 1002) (a + 1021) (a + 1100) (a + 1101) (a + 1102)
    (a + 1103) (a + 1104) (cycMid cS S t a)

/-- **The program of the stage `cycBlock`**, for a routine `S` of Shiloach's theorem with the
constant `cS`. -/
def cycBlockP (cS : ℕ) (S : Machine.Program) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 2901) 0) <| .seq (.alu .add (t + 2902) t (t + 4)) <|
  .seq (cycCountPhase t a) <| .seq (.alu .add (t + 2900) (t + 2931) (t + 2901)) <|
  .scope (a + 1035) (t + 2900) <| .seq (cycBody cS S t a) k

theorem cycCountPhase_assigns {t a x : ℕ} (h : (cycCountPhase t a).Assigns x) :
    t + 2910 ≤ x ∧ x ≤ t + 2938 := by
  simp only [cycCountPhase, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound,
    countPass, countRound, prefixPass, prefixRound, placePass, placeRound, countProg, countBody,
    forLoop, dfsProg, popRound, pushRound, Stmt.Assigns, false_or, or_false] at h
  omega

theorem cycBody_assigns {cS : ℕ} {S : Machine.Program} {t a x : ℕ}
    (h : (cycBody cS S t a).Assigns x) : t + 2910 ≤ x ∧ x ≤ t + 3068 := by
  simp only [cycBody, cycMid, cycMidB, cycMidC, cycTail, radix2Prog, sortIdxProg, csortProg,
    csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound, placePass,
    placeRound, forLoop, dfsProg, popRound, pushRound, scanProg, scanBody, walkProg, walkInit,
    walkRound, nextProg, nextRound, wordsProg, cycWordsBody, wordsPre, wordsPost, rotProg, rotFill,
    rotCopy, listRankBody, setupPass, listRound, entryRound, rankPhase, loopInit, posStep,
    buildPass, buildRound, copyPass, copyRound, denseRank2Prog, scanPass, scanRound, copyRes,
    copyResRound, keysProg, keysBody, outProg, outBody, outInner, Stmt.Assigns, false_or,
    or_false] at h
  omega

theorem cycCountPhase_writes {t a B : ℕ} (h : (cycCountPhase t a).Writes B) :
    a + 1100 ≤ B ∧ B < a + 1300 := by
  simp only [cycCountPhase, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound,
    countPass, countRound, prefixPass, prefixRound, placePass, placeRound, countProg, countBody,
    forLoop, dfsProg, popRound, pushRound, Stmt.Writes, false_or, or_false] at h
  omega

theorem cycBody_writes {cS : ℕ} {S : Machine.Program} {t a B : ℕ}
    (h : (cycBody cS S t a).Writes B) : B = a + 1035 ∨ a + 1100 ≤ B ∧ B < a + 1300 := by
  simp only [cycBody, cycMid, cycMidB, cycMidC, cycTail, radix2Prog, sortIdxProg, csortProg,
    csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound, placePass,
    placeRound, forLoop, dfsProg, popRound, pushRound, scanProg, scanBody, walkProg, walkInit,
    walkRound, nextProg, nextRound, wordsProg, cycWordsBody, wordsPre, wordsPost, rotProg, rotFill,
    rotCopy, listRankBody, setupPass, listRound, entryRound, rankPhase, loopInit, posStep,
    buildPass, buildRound, copyPass, copyRound, denseRank2Prog, scanPass, scanRound, copyRes,
    copyResRound, keysProg, keysBody, outProg, outBody, outInner, Stmt.Writes, false_or,
    or_false] at h
  omega

theorem cycBody_syn {cS : ℕ} {S : Machine.Program} {t a : ℕ} :
    ¬ (cycBody cS S t a).Reads ∧ ¬ (cycBody cS S t a).Prints ∧ ¬ (cycBody cS S t a).Moves ∧
      ∀ A, ¬ (cycBody cS S t a).Pushes A := by
  simp [cycBody, cycMid, cycMidB, cycMidC, cycTail, radix2Prog, sortIdxProg, csortProg,
    csortBody, iotaPass, iotaRound, countPass, countRound, prefixPass, prefixRound, placePass,
    placeRound, forLoop, dfsProg, popRound, pushRound, scanProg, scanBody, walkProg, walkInit,
    walkRound, nextProg, nextRound, wordsProg, cycWordsBody, wordsPre, wordsPost, rotProg, rotFill,
    rotCopy, listRankBody, setupPass, listRound, entryRound, rankPhase, loopInit, posStep,
    buildPass, buildRound, copyPass, copyRound, denseRank2Prog, scanPass, scanRound, copyRes,
    copyResRound, keysProg, keysBody, outProg, outBody, outInner, Stmt.Reads, Stmt.Prints,
    Stmt.Moves, Stmt.Pushes]

theorem cycCountPhase_syn {t a : ℕ} :
    ¬ (cycCountPhase t a).Reads ∧ ¬ (cycCountPhase t a).Prints ∧ ¬ (cycCountPhase t a).Moves ∧
      ∀ A, ¬ (cycCountPhase t a).Pushes A := by
  simp [cycCountPhase, radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound,
    countPass, countRound, prefixPass, prefixRound, placePass, placeRound, countProg, countBody,
    forLoop, dfsProg, popRound, pushRound, Stmt.Reads, Stmt.Prints, Stmt.Moves, Stmt.Pushes]

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {w : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The contract of the block** after the allocation of the output array. -/
theorem cycBody_wp {cS : ℕ} {S : Machine.Program} (hS : External.ShiloachSpec cS S)
    {H : List (ℕ × ℕ)} (hR : Peel.IsRowsOf G (row H)) (hH : ∀ p ∈ H, p.1 < n)
    {t a : ℕ} {ρ : HState}
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 2901) = 0)
    (hK : ρ.var (t + 2902) = n + 1)
    (a2 : ∀ v < n, ∀ k < deg H v, (ρ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : ρ.arr (a + 3) = tab (n + 1) (off H))
    (a1000 : ρ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (a1002 : ρ.arr (a + 1002) = tab n (ext0 (dpar G)))
    (a1003 : ρ.arr (a + 1003) = tab n (ext0 (kind G)))
    (a1021 : ρ.arr (a + 1021) = tab n (ext0 (decoForest G).levelRank))
    (a1022 : ρ.arr (a + 1022) = tab n (coreRk G))
    (aOUT : (ρ.arr (a + 1035)).length = #(cycPart G))
    (hl : ∀ i, 1100 ≤ i → i ≤ 1219 → a + i ∉ ρ.live)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w)
    (hcap : ρ.used + 500 * n + 500 + cS * (n + 1) < 2 ^ w)
    (hw : 8 * n + 10 + H.length < 2 ^ w) :
    WP w (cycBody cS S t a) (fun c τ =>
      c ≤ 2 * cS * ((cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length +
          (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length) +
        (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length *
          (2 * Machine.Program.regBound S) + 14 * H.length + 1500 * n + 1500 ∧
      τ.arr (a + 1035) =
        cycOut (row H) (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G)) ρ := by
  unfold cycBody
  refine radix2Prog_wp (m := n) (N := n) (K₁ := n + 1) (K₂ := n) (k₁ := ext0 (dpar G))
    (k₂ := ext0 (decoForest G).levelRank)
    (fun i hi => ⟨hi, ext0_dpar_lt G i, ext0_levelRank_lt G hi⟩) (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by omega)
    (by
      intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact hl _ (by omega) (by omega))
    hn hK hn a1002 a1021 fun τ hτ => ?_
  have hv : ∀ x, ¬ (t + 2910 ≤ x ∧ x ≤ t + 2910 + 5) → τ.var x = ρ.var x :=
    fun x hx => hτ.keeps.var x hx
  have ha : ∀ i, i < 1100 → τ.arr (a + i) = ρ.arr (a + i) := fun i hi =>
    hτ.keeps.arr _ (by rintro (h | h | h | h | h) <;> omega)
  refine (cycMid_wp hS hR hH (by rw [hv _ (by omega), hn]) (by rw [hv _ (by omega), h1])
    (by rw [hv _ (by omega), h0]) (by rw [ha 2 (by omega)]; exact a2)
    (by rw [ha 3 (by omega), a3]) (by rw [ha 1000 (by omega), a1000])
    (by rw [ha 1003 (by omega), a1003]) (by rw [ha 1022 (by omega), a1022]) hτ.out₂ hτ.ends₂
    (by rw [ha 1035 (by omega), aOUT])
    (fun i h h' => by rw [hτ.live]; simp only [List.mem_cons, not_or]
                      exact ⟨by omega, by omega, by omega, by omega, by omega,
                        hl i (by omega) h'⟩) hcdw
    (by rw [hτ.used]; omega) hw).mono ?_
  rintro c τ' ⟨hc, hO⟩
  refine ⟨by omega, ?_⟩
  simp only [HState.free_arr, show a + 1035 ≠ a + 1103 by omega, show a + 1035 ≠ a + 1104 by omega,
    show a + 1035 ≠ a + 1101 by omega, show a + 1035 ≠ a + 1102 by omega,
    show a + 1035 ≠ a + 1100 by omega, ↓reduceIte]
  exact hO

end GraphLinear.KernelMachine
