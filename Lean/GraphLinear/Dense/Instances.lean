import GraphLinear.Dense.CompStage
import GraphLinear.Dense.Complete
import GraphLinear.Dense.FinalStage
import GraphLinear.Dense.Init
import GraphLinear.Dense.PickCells
import GraphLinear.Dense.PropStep
import GraphLinear.Dense.RefineStage
import GraphLinear.Dense.SelectPhase
import GraphLinear.Dense.SizeTest

/-!
# The routines of the second procedure on the word RAM

`procs` collects the stage routines of the second procedure: the scales, the refinement by a
marked set, the size test, the choice of the cells, the start and one step of the propagation
phase, the final naming, the stage of the components and the completion. `contracts` states
that they meet the contracts of `Dense.Contracts`, so that the theorems of the dense branch
(`dense_runs`, `denseG_runs`, `denseH_runs`) hold for them without hypotheses on the stages.
-/

namespace GraphLinear.Dense

/-- The stage routines of the second procedure. -/
def procs : Procs where
  denseInit := denseInit
  refineStage := refineStage
  sizeTest := sizeTest
  pickCells := pickCells
  initProp := initProp
  propStep := PropStep.propStep
  finalStage := finalStage
  compStage := compStage
  complete := complete

/-- **The stage routines of the second procedure meet their contracts.** -/
theorem contracts : Contracts procs where
  denseInit := denseInit_spec
  refineStage := refineStage_spec
  sizeTest := sizeTest_spec
  pickCells := pickCells_spec
  selectPhase := selectPhase_spec procs refineStage_spec sizeTest_spec pickCells_spec
  initProp := initProp_spec
  propStep := propStep_spec
  finalStage := finalStage_spec
  compStage := compStage_spec
  complete := complete_spec

end GraphLinear.Dense
