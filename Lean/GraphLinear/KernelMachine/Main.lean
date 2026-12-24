import GraphLinear.KernelMachine.BallsRun
import GraphLinear.KernelMachine.BranchRuns
import GraphLinear.KernelMachine.Colours
import GraphLinear.KernelMachine.CycBlockSpec
import GraphLinear.KernelMachine.DecoRanks
import GraphLinear.KernelMachine.DecomposeMain
import GraphLinear.KernelMachine.Emit
import GraphLinear.KernelMachine.FirstTestRun
import GraphLinear.KernelMachine.ForestRank
import GraphLinear.KernelMachine.FreeBlockSpec
import GraphLinear.KernelMachine.Leaves
import GraphLinear.KernelMachine.Messages
import GraphLinear.KernelMachine.PathSort
import GraphLinear.KernelMachine.Positions
import GraphLinear.KernelMachine.Records
import GraphLinear.KernelMachine.SeedNames
import GraphLinear.KernelMachine.SmallStage
import GraphLinear.KernelMachine.TreeTrav
import GraphLinear.KernelMachine.Words

/-!
# The stages of the kernel procedure on the word RAM

`procs` collects the programs of the stages of the kernel branch: the decomposition, the first
test, the balls, the seed names, the messages, the colours, the ranks of the decorations, the
words, the records, the small relation, the positions, the traversals, the path list, the
blocks of the pure cycles and of the free trees, and the output labelling. `contracts` states
that they meet the contracts of `KernelMachine.Contracts`, so that the theorems of the kernel
branch (`branch_runs`, `branchH_runs`) hold for them without hypotheses on the stages.

The stages of the seed names and of the ranks of the decorations are instances of their
versions for an arbitrary ranking routine of rooted forests, at the routine `forestRankP`; the
output labelling uses the canonical traversals and the path list of the stages before it.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
open Routines Pilot

/-! ### The stages that use the ranking of rooted forests -/

/-- The ranking of rooted forests meets the contract that the stage of the seed names asks
of its ranking routine. -/
theorem forestRankSpec : SeedPhases.ForestRankSpec forestRankP :=
  fun hac hmk hnv hN hP hM hR hd hRK hl hcap hw =>
    forestRank_wp hac hmk hnv hN hP hM hR hd hRK hl hcap hw

/-- The program of the stage of the seed names. -/
def seedNamesP (t a : ℕ) (k : Stmt) : Stmt := seedNamesWith forestRankP t a k

/-- The contract of the stage of the seed names. -/
theorem seedNames_spec (R : Procs) (hR : R.seedNames = seedNamesP) :
    StageSpec (fun _ _ es _ _ t a => seedNames es R t a) fun G _ ℓ => FirstTest G ℓ :=
  seedNamesWith_spec forestRankSpec R hR

/-- The program of the stage of the ranks of the decorations. -/
def decoRanksP (t a : ℕ) (k : Stmt) : Stmt := decoRanksWith forestRankP t a k

/-- The contract of the stage of the ranks of the decorations. -/
theorem decoRanks_spec (R : Procs) (hR : R.decoRanks = decoRanksP) :
    StageSpec (fun _ _ es _ _ t a => decoRanks es R t a) fun G _ ℓ => KernelAccepts G ℓ :=
  fun G _ es ℓ U loc t a w hes _ hw hℓ =>
    decoRanksWith_spec (fun hac hmk hnv hN hP hM hR hd hRK hl hcap hw =>
      forestRank_wp hac hmk hnv hN hP hM hR hd hRK hl hcap hw) R hR G es ℓ U loc t a w hes
      trivial hw hℓ

/-- The contract of the stage of the output labelling. -/
theorem emit_spec (R : Procs) (hR : R.emit = emitP) :
    StageSpec (fun _ _ es _ _ t a => emit es R t a) fun G _ ℓ => KernelAccepts G ℓ :=
  emit_spec_of (fun G _ v => isCanonTrav_trav G v)
    (fun G _ _ hG _ hB => isPathList_pathList G hG hB) R hR

/-! ### The instances -/

/-- The programs of the stages of the kernel branch. -/
def procs : Procs where
  decompose := decomposeP
  firstTest := firstTestP
  balls := ballsP
  seedNames := seedNamesP
  messages := messagesP
  colours := coloursP
  decoRanks := decoRanksP
  words := wordsP
  records := recordsP
  small := smallP
  positions := positionsP
  treeTrav := treeTravP
  pathSort := pathSortP
  cycBlock := cycBlockP
  freeBlock := freeBlockP
  emit := emitP

/-- **The contracts of the stages of the kernel branch.** -/
theorem contracts : Contracts procs where
  decompose := decompose_spec procs rfl
  leaves := leaves_spec
  firstTest := firstTest_spec procs rfl
  balls := balls_spec procs rfl
  seedNames := seedNames_spec procs rfl
  messages := messages_spec procs rfl
  colours := colours_spec procs rfl
  decoRanks := decoRanks_spec procs rfl
  words := words_spec procs rfl
  records := records_spec procs rfl
  small := small_spec procs rfl
  positions := positions_spec procs rfl
  treeTrav := treeTrav_spec procs rfl
  pathSort := pathSort_spec procs rfl
  cycBlock := cycBlock_spec procs rfl
  freeBlock := freeBlock_spec procs rfl
  emit := emit_spec procs rfl

end GraphLinear.KernelMachine
