import GraphLinear.KernelMachine.FreeCanon
import GraphLinear.KernelMachine.FreeForestEq
import GraphLinear.KernelMachine.FreeKey
import GraphLinear.KernelMachine.FreeLink
import GraphLinear.KernelMachine.FreeOut
import GraphLinear.KernelMachine.FreePeelRun
import GraphLinear.KernelMachine.FreeSpec

/-!
# The block of the free trees: the contract of the stage

The contracts of the phases of `freeBlockP` (the count of the free vertices, the rounds of leaf
removal, the parents towards the centres, the partners and keys of the trees, the order of the
trees, the children lists and the output) and the three links to the specification (the free
vertices span a forest, the parents from the rounds root every free tree at its centres, the
output list is a block of the free trees) fill the structure `FreeItems` (`freeItems`). The
composition `FreeItems.freeBlock_spec` then gives the contract of the stage `freeBlock`
(`freeBlock_spec`, `kernel prop::completion` step 4).
-/

namespace GraphLinear.KernelMachine

open Structured Kernel

/-- The contracts of the phases and the links of the block of the free trees hold. -/
theorem freeItems : FreeItems where
  freeCount_wp := freeCount_wp
  freePeel_wp := freePeel_wp
  freePar_wp := freePar_wp
  freeKey_wp := freeKey_wp
  freeSort_wp := freeSort_wp
  freeKids_wp := freeKids_wp
  freeOutPhase_wp := freeOutPhase_wp
  freeRows_of := freeRows_of
  fForest_eq := fForest_eq
  freeOut_isPartBlock := freeOut_isPartBlock

/-- **The contract of the stage `freeBlock`**: the program `freeBlockP` computes, within the
budget of the stage, the output array `1036` holding a block of the free trees of the graph and
the number of free vertices in the variable `3200`. -/
theorem freeBlock_spec (R : Procs) (hR : R.freeBlock = freeBlockP) :
    StageSpec (fun G _ es _ _ t a => freeBlock G es R t a) fun G _ ℓ => KernelAccepts G ℓ :=
  freeItems.freeBlock_spec R hR

end GraphLinear.KernelMachine
