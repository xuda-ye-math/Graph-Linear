import GraphLinear.External.Hypotheses
import GraphLinear.Kernel.Accept
import GraphLinear.KernelMachine.StagesBack

/-!
# The kernel procedure on the machine: the contracts of the stages

The kernel branch is proved correct and fast from the contracts of its stages. `StageSpec S hyp`
is the common form of these contracts: for every graph `G` with an edge list `es`, every scale
`ℓ`, every local canonization function `loc`, all bases and every word length `w` with
`4096 (n + m + 1) < 2 ^ w` and `ℓ ^ 10 < 2 ^ w`, under the hypothesis `hyp G ℓ` on the graph,
the stage `S` meets `Stage.Spec` for the tables `FL` and `VL`. The stages between the two tests
may assume the first test, the stages after the second test that the procedure accepts.
`Contracts R` bundles the contracts for the programs `R`.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Decomp HEGraph Kernel

/-- **The form of the contract of a stage of the kernel branch.** -/
def StageSpec
    (S : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj], List (Fin n × Fin n) → ℕ →
      (∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) → ℕ → ℕ → Stage)
    (hyp : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj], ℕ → Prop) : Prop :=
  ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n)) (ℓ U : ℕ)
    (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (t a w : ℕ), IsEdgeList G es → hyp G ℓ →
    4096 * (n + es.length + 1) < 2 ^ w → ℓ ^ 10 < 2 ^ w →
    (S G es ℓ loc t a).Spec w t a (FL G es ℓ loc) (VL G es ℓ U)

/-- **The contracts of the stages of the kernel branch**, for the programs `R`. -/
structure Contracts (R : Procs) : Prop where
  /-- The decomposition (`kernel lem::decomposition`). -/
  decompose : StageSpec (fun G _ es _ _ t a => decompose G es R t a) fun _ _ _ => True
  /-- The leaf counts. -/
  leaves : StageSpec (fun _ _ es _ _ t a => leaves es t a) fun _ _ _ => True
  /-- The first test. -/
  firstTest : StageSpec (fun G _ es ℓ _ t a => firstTest G es ℓ R t a) fun _ _ _ => True
  /-- The balls of the candidates, when the first test passes. -/
  balls : StageSpec (fun _ _ es _ _ t a => balls es R t a) fun G _ ℓ => FirstTest G ℓ
  /-- The names of the seeds, when the first test passes. -/
  seedNames : StageSpec (fun _ _ es _ _ t a => seedNames es R t a) fun G _ ℓ => FirstTest G ℓ
  /-- The messages (`kernel lem::queue`). -/
  messages : StageSpec (fun G _ es _ _ t a => messages G es R t a) fun G _ ℓ => FirstTest G ℓ
  /-- The colours and the second test. -/
  colours : StageSpec (fun G _ es ℓ _ t a => colours G es ℓ R t a) fun G _ ℓ => FirstTest G ℓ
  /-- The ranks of the decorations. -/
  decoRanks : StageSpec (fun _ _ es _ _ t a => decoRanks es R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The words. -/
  words : StageSpec (fun G _ es _ _ t a => words G es R t a) fun G _ ℓ => KernelAccepts G ℓ
  /-- The records. -/
  records : StageSpec (fun G _ es _ _ t a => records G es R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The small relation. -/
  small : StageSpec (fun G _ es ℓ _ t a => small G es ℓ R t a) fun G _ ℓ => KernelAccepts G ℓ
  /-- The branch list. -/
  positions : StageSpec (fun G _ es ℓ loc t a => positions G es ℓ loc R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The traversals of the decorated trees. -/
  treeTrav : StageSpec (fun G _ es _ _ t a => treeTrav G es R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The path list. -/
  pathSort : StageSpec (fun G _ es ℓ loc t a => pathSort G es ℓ loc R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The block of the pure cycles, for a routine of Shiloach's theorem. -/
  cycBlock : ∀ (cS : ℕ) (S : Program), ShiloachSpec cS S →
    StageSpec (fun G _ es _ _ t a => cycBlock G es R t a cS S) fun G _ ℓ => KernelAccepts G ℓ
  /-- The block of the free trees. -/
  freeBlock : StageSpec (fun G _ es _ _ t a => freeBlock G es R t a)
    fun G _ ℓ => KernelAccepts G ℓ
  /-- The labelling. -/
  emit : StageSpec (fun _ _ es _ _ t a => emit es R t a) fun G _ ℓ => KernelAccepts G ℓ

end GraphLinear.KernelMachine
