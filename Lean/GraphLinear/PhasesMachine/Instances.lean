import GraphLinear.PhasesMachine.CompactLinks
import GraphLinear.PhasesMachine.LogCap
import GraphLinear.PhasesMachine.Labelling
import GraphLinear.PhasesMachine.LogAct
import GraphLinear.PhasesMachine.StartStage
import GraphLinear.PhasesMachine.LocalRun
import GraphLinear.PhasesMachine.CompScan
import GraphLinear.PhasesMachine.HistRun
import GraphLinear.PhasesMachine.RestrictRun
import GraphLinear.PhasesMachine.PrepRun
import GraphLinear.PhasesMachine.Glue

/-!
# The written routines of the phases and the facts of the phases

components def::phases on the word RAM: the written routines of the phases (`procsImpl`: the
preparation, the components, the histogram, the removed set with its local instance and the
restriction) meet their contracts (`contractsImpl`), the written glue and the local run meet
theirs (`glueSpec`, `localRunSpec`), and with the links of the compact instance, of the words
of the log and of the records they give the facts of the phases (`factsImpl`).
-/

namespace GraphLinear.PhasesMachine

/-- The written routines of the phases. -/
def procsImpl : Procs where
  prep := prepImpl
  comps := compsImpl
  hist := histImpl
  pieces := piecesImpl
  restrict := restrictImpl

/-- The written routines of the phases meet their contracts. -/
theorem contractsImpl : Contracts procsImpl :=
  ⟨prepImpl_spec, compsImpl_spec, histImpl_spec, piecesImpl_spec, restrictImpl_spec⟩

/-- The written glue meets its contracts: the log of `(u, h)`, the empty histogram and the start
of the phases. -/
theorem glueSpec : GlueSpec :=
  ⟨logAct_wp_of_le_one, emptyHist_wp_of_le_one, fun hB => startStage_wp hB⟩

/-- The written local run meets its contract. -/
theorem localRunSpec : LocalRunSpec :=
  ⟨localRun_wp_of_labels⟩

/-- The facts of the phases: the links of the compact instance, the words of the log and the
records, the contracts of the glue and of the local run. -/
theorem factsImpl : Facts :=
  ⟨compactLinks, wordLinks, recordLinks, glueSpec, localRunSpec⟩

end GraphLinear.PhasesMachine
