import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.Local

/-!
# The kernel procedure on the machine: the branch

The kernel branch is the pipeline of the stages: `frontStages` up to the second test, then
`backStages`. `branchProg R W cS S t a k kN` is its program on the first graph (`k` is run when
the procedure accepts, `kN` when it declines); `branchHProg` is the comparison mode on a second
graph, which rejects as soon as one of the tests fails or the number of ambiguous vertices
differs from the number `U` of the first graph, before the stages after the second test. Both
are the chains `runAll` of the lists of stages `stagesG` and `stagesH`.

The chain conditions (`chainG`, `chainH`: every stage reads only facts established before it,
and no stage writes an array or a variable that carries a fact) and the windows (`inRangeG`,
`inRangeH`: variables `1000, …, 3600`, arrays `1000, …, 1999`) are decided by evaluation. The
contracts of all stages follow from `Contracts R` and the contract of the local canonization
(`front_specs`, `back_specs`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Decomp HEGraph Kernel Routines Relations
  Routines.Tape

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n)) (ℓ U : ℕ)
  (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (R : Procs) (W : Program) (A j cS : ℕ)
  (S : Program) (t a : ℕ) {w : ℕ}

/-! ### The stages and the programs -/

/-- The stages up to the second test. -/
noncomputable def frontStages : List Stage :=
  [decompose G es R t a, leaves es t a, firstTest G es ℓ R t a,
    testStage t 1222 (FirstTest G ℓ), balls es R t a, seedNames es R t a, messages G es R t a,
    colours G es ℓ R t a, testStage t 1801 (SecondTest G ℓ)]

/-- The stages after the second test. -/
noncomputable def backStages : List Stage :=
  [decoRanks es R t a, words G es R t a, records G es R t a, small G es ℓ R t a,
    localStage W A j t a (numAmbiguous G ℓ), positions G es ℓ loc R t a, treeTrav G es R t a,
    pathSort G es ℓ loc R t a, cycBlock G es R t a cS S, freeBlock G es R t a, emit es R t a]

/-- **The stages of the kernel branch** on the first graph. -/
noncomputable def stagesG : List Stage :=
  frontStages G es ℓ R t a ++ backStages G es ℓ loc R W A j cS S t a

/-- **The stages of the kernel branch in the comparison mode**: before the stages after the
second test, the number of ambiguous vertices is compared with the number `U` of the first graph
(in the variable `998`). -/
noncomputable def stagesH : List Stage :=
  frontStages G es ℓ R t a ++ guardStage t 998 1800 3600 (numAmbiguous G ℓ = U) ::
    backStages G es ℓ loc R W A j cS S t a

/-- The program of the stages after the second test, with its continuation. -/
def backProg (k : Stmt) : Stmt :=
  R.decoRanks t a <| R.words t a <| R.records t a <| R.small t a <| localP W t a <|
    R.positions t a <| R.treeTrav t a <| R.pathSort t a <| R.cycBlock cS S t a <|
    R.freeBlock t a <| R.emit t a k

/-- **The kernel branch on the first graph**: `k` is run when the procedure accepts, with the
labelling in the array `1037`; `kN` is run when it declines. -/
def branchProg (k kN : Stmt) : Stmt :=
  R.decompose t a <| leavesP t a <| R.firstTest t a <| .ite (t + 1222)
    (R.balls t a <| R.seedNames t a <| R.messages t a <| R.colours t a <|
      .ite (t + 1801) (backProg R W cS S t a k) kN) kN

/-- **The kernel branch in the comparison mode**: the second graph is rejected as soon as one
of its tests fails or its number of ambiguous vertices differs from that of the first graph. -/
def branchHProg (k : Stmt) : Stmt :=
  R.decompose t a <| leavesP t a <| R.firstTest t a <| .ite (t + 1222)
    (R.balls t a <| R.seedNames t a <| R.messages t a <| R.colours t a <|
      .ite (t + 1801) (.seq (.alu .eq (t + 3600) (t + 998) (t + 1800))
        (.ite (t + 3600) (backProg R W cS S t a k) (reject (t + 3600)))) (reject (t + 3600)))
    (reject (t + 3600))

theorem runAll_stagesG (k kN : Stmt) :
    runAll (stagesG G es ℓ loc R W A j cS S t a) k kN = branchProg R W cS S t a k kN := rfl

theorem runAll_stagesH (k : Stmt) :
    runAll (stagesH G es ℓ U loc R W A j cS S t a) k (reject (t + 3600)) =
      branchHProg R W cS S t a k := rfl

/-! ### The shapes and the chain conditions -/

/-- The shapes of the stages up to the second test. -/
def frontShapes : List Shape :=
  [decomposeShape, leavesShape, firstTestShape, { needV := [1222] }, ballsShape,
    seedNamesShape, messagesShape, coloursShape, { needV := [1801] }]

/-- The shapes of the stages after the second test. -/
def backShapes : List Shape :=
  [decoRanksShape, wordsShape, recordsShape, smallShape, localShape, positionsShape,
    treeTravShape, pathSortShape, cycBlockShape, freeBlockShape, emitShape]

/-- The shape of the comparison of the numbers of ambiguous vertices. -/
def guardShape : Shape := { needV := [998, 1800], vlo := 3600, vhi := 3601 }

theorem stagesG_shapes :
    (stagesG G es ℓ loc R W A j cS S t a).map Stage.toShape = frontShapes ++ backShapes := rfl

theorem stagesH_shapes :
    (stagesH G es ℓ U loc R W A j cS S t a).map Stage.toShape =
      frontShapes ++ guardShape :: backShapes := rfl

set_option maxRecDepth 100000 in
/-- The stages of the first graph form a well-formed chain: every stage reads only facts
established before it, and no stage writes an array or a variable that carries a fact. -/
theorem chainG : Chain [2, 3] [0, 1, 4, 999] (frontShapes ++ backShapes) := by decide

set_option maxRecDepth 100000 in
/-- The stages of the comparison mode form a well-formed chain. -/
theorem chainH : Chain [2, 3] [0, 1, 4, 998, 999] (frontShapes ++ guardShape :: backShapes) := by
  decide

set_option maxRecDepth 100000 in
/-- The stages use the variables `1000, …, 3600` and the arrays `1000, …, 1999`. -/
theorem inRangeG : ∀ S ∈ frontShapes ++ backShapes, S.InRange 1000 3601 1000 2000 := by decide

set_option maxRecDepth 100000 in
theorem inRangeH :
    ∀ S ∈ frontShapes ++ guardShape :: backShapes, S.InRange 1000 3601 1000 2000 := by decide

/-! ### Which stages decline -/

variable {G es ℓ U loc R W A j cS S t a}

/-- A stage up to the second test declines exactly when the kernel procedure declines. -/
theorem decOf_front : decOf (frontStages G es ℓ R t a) ↔ ¬ KernelAccepts G ℓ := by
  constructor
  · rintro ⟨T, hT, hd⟩
    simp only [frontStages, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim
    · exact fun h => hd h.1
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim
    · exact hd.elim
    · exact fun h => hd h.2
  · intro h
    by_cases hF : FirstTest G ℓ
    · exact ⟨testStage t 1801 (SecondTest G ℓ), by unfold frontStages; mem_tac,
        fun h2 => h ⟨hF, h2⟩⟩
    · exact ⟨testStage t 1222 (FirstTest G ℓ), by unfold frontStages; mem_tac, hF⟩

/-- No stage after the second test declines. -/
theorem not_decOf_back : ¬ decOf (backStages G es ℓ loc R W A j cS S t a) := by
  rintro ⟨T, hT, hd⟩
  simp only [backStages, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hd

theorem decOf_stagesG :
    decOf (stagesG G es ℓ loc R W A j cS S t a) ↔ ¬ KernelAccepts G ℓ := by
  rw [stagesG, decOf_append, decOf_front, or_iff_left not_decOf_back]

theorem decOf_stagesH :
    decOf (stagesH G es ℓ U loc R W A j cS S t a) ↔
      ¬ KernelAccepts G ℓ ∨ numAmbiguous G ℓ ≠ U := by
  rw [stagesH, decOf_append, decOf_front]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, List.mem_cons_self .., h⟩⟩
  rintro ⟨T, hT, hd⟩
  rcases List.mem_cons.1 hT with rfl | hT
  · exact hd
  · exact absurd ⟨T, hT, hd⟩ not_decOf_back

/-! ### The contracts of the stages -/

/-- The contracts of the stages up to the second test. -/
theorem front_specs (hC : Contracts R) (hes : IsEdgeList G es)
    (hw : 4096 * (n + es.length + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w) :
    Specs w t a (FL G es ℓ loc) (VL G es ℓ U) (frontStages G es ℓ R t a) :=
  ⟨hC.decompose G es ℓ U loc t a w hes trivial hw hℓ, fun _ =>
    ⟨hC.leaves G es ℓ U loc t a w hes trivial hw hℓ, fun _ =>
    ⟨hC.firstTest G es ℓ U loc t a w hes trivial hw hℓ, fun _ =>
    ⟨testStage_spec (by unfold VL; mem_tac), fun hF =>
    ⟨hC.balls G es ℓ U loc t a w hes (not_not.1 hF) hw hℓ, fun _ =>
    ⟨hC.seedNames G es ℓ U loc t a w hes (not_not.1 hF) hw hℓ, fun _ =>
    ⟨hC.messages G es ℓ U loc t a w hes (not_not.1 hF) hw hℓ, fun _ =>
    ⟨hC.colours G es ℓ U loc t a w hes (not_not.1 hF) hw hℓ, fun _ =>
    ⟨testStage_spec (by unfold VL; mem_tac), fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The stage of the local canonization of the small relation of the kernel procedure. -/
theorem local_spec {κW : ℕ} {F : ∀ u, Graph u → Graph u} (hW : WiebkingSpec A j W κW F)
    (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    (localStage W A j t a (numAmbiguous G ℓ)).Spec w t a
      (FL G es ℓ (locOf (hW.canonizerAt w))) (VL G es ℓ U) := by
  refine (localStage_spec hW t a (qInst G ℓ) hok).congr
    (fun σ hσ => ⟨fun p hp hi => ?_, fun p hp hx => ?_⟩)
    fun τ hτ => ⟨fun p hp hi => ?_, fun p hp hx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hσ.1 _ (mem_FLK (by unfold FLK; mem_tac)) hi
    · exact hσ.1 _ (mem_FLK (by unfold FLK; mem_tac)) hi
    · simp [localStage, localShape, is] at hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hσ.2 _ (by unfold VL; mem_tac) hx
  · have hq : is 1029 (Input.permWords (locOf (hW.canonizerAt w) _ (qInst G ℓ))) ∈
        FL G es ℓ (locOf (hW.canonizerAt w)) := mem_FLK (by unfold FLK; mem_tac)
    have hi' : p.1 = 1029 := by simpa [localStage, localShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ _) hp hq hi'
    exact hτ.1 _ (by mem_tac) hi
  · exact absurd hx (by simp [localStage, localShape])

/-- The contracts of the stages after the second test, for the local canonization of the tape
program `W` at the word length `w`. -/
theorem back_specs {κW : ℕ} {F : ∀ u, Graph u → Graph u} (hC : Contracts R)
    (hW : WiebkingSpec A j W κW F) (hS : ShiloachSpec cS S) (hes : IsEdgeList G es)
    (hK : KernelAccepts G ℓ) (hw : 4096 * (n + es.length + 1) < 2 ^ w) (hℓ : ℓ ^ 10 < 2 ^ w)
    (hok : LocalOK w κW (numAmbiguous G ℓ)) :
    Specs w t a (FL G es ℓ (locOf (hW.canonizerAt w))) (VL G es ℓ U)
      (backStages G es ℓ (locOf (hW.canonizerAt w)) R W A j cS S t a) :=
  ⟨hC.decoRanks G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.words G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.records G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.small G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨local_spec hW hok, fun _ =>
    ⟨hC.positions G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.treeTrav G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.pathSort G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.cycBlock cS S hS G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.freeBlock G es ℓ U _ t a w hes hK hw hℓ, fun _ =>
    ⟨hC.emit G es ℓ U _ t a w hes hK hw hℓ, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end GraphLinear.KernelMachine
