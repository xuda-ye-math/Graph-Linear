import GraphLinear.KernelMachine.Encoding
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.IncidenceGraph

/-!
# The kernel procedure on the machine: the tables of the arrays and of the variables

The contents of the arrays and of the variables of the kernel branch, as tables for
`Structured.Holds`. Offsets of arrays are relative to the array base `a` of the graph, offsets
of variables to its variable base `t`.

Arrays: `2` (entries) and `3` (offsets) are the incidence lists, as left by `Incidence.build`;
`1000, …, 1037` are the arrays of the branch, each equal to a value of the kernel specification
under the encodings of `KernelMachine.Encoding` (`FLK`); the last three are relational: the
blocks of the pure cycles and of the free trees, and the words of a labelling `π` with
`kernelRel (lcOf loc) ℓ G π`.

Variables: `0` (`n`), `1` (`2 m`), `4` (the constant `1`) come with the incidence lists; `998`
is the number `U` of ambiguous vertices of the first graph (comparison mode) and `999` the
scale `ℓ`; `1000, 1001, 1002` the numbers of kernel arcs, of branch vertices and of internal
vertices of the suppressed paths; `1220, 1221, 1222` the number of candidates, the maximum
degree of the kernel and the bit of the first test; `1400` the number of seeds;
`1800, 1801, 1802` the number of ambiguous vertices, the bit of the second test and the number
of named vertices; `2900` and `3200` the sizes of the blocks of the pure cycles and of the free
trees.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Decomp HEGraph Kernel Routines

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n)) (ℓ U : ℕ)
  (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k))

/-- The rows of the incidence lists of the edge list `es`. -/
def rows : ℕ → List ℕ := row (half (vals es))

/-- The entries of the table of arrays for the incidence lists. -/
def FL0 : List (ℕ × (List ℕ → Prop)) :=
  [(2, fun l => l.length = (half (vals es)).length ∧ ∀ v < n, ∀ k < deg (half (vals es)) v,
      l[off (half (vals es)) v + k]? = (rows es v)[k]?),
    is 3 (tab (n + 1) (off (half (vals es))))]

/-- The entries of the table of arrays of the kernel branch. -/
noncomputable def FLK : List (ℕ × (List ℕ → Prop)) :=
  [ -- the decomposition
    is 1000 (List.ofFn fun v => coreDeg G v),
    is 1001 (List.ofFn fun v => bit (v ∈ branchSet G)),
    is 1002 (List.ofFn (dpar G)),
    is 1003 (List.ofFn (kind G)),
    is 1004 (tab (n + 1) (koff G (rows es))),
    is 1005 (atab G (rows es) fun h => h.1.fst.val),
    is 1006 (atab G (rows es) fun h => vnum G ((kernel G).head h)),
    is 1007 (atab G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h)),
    is 1008 (tab ((arcs G (rows es)).length + 1) (offs (ints G (rows es)))),
    is 1009 (ints G (rows es)).flatten,
    -- the first test and the seeds
    is 1010 (List.ofFn fun v => leafCount G v),
    is 1011 (klist G (candidates G ℓ)),
    is 1012 (kflags G (retained G ℓ)),
    is 1013 (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1)),
    -- the messages and the colours
    is 1014 (atab G (rows es) fun h => (msgVal (msg G ℓ h)).1),
    is 1015 (atab G (rows es) fun h => (msgVal (msg G ℓ h)).2),
    is 1016 (ktab G (chiRank G ℓ)),
    is 1017 (kflags G (ambiguousSet G ℓ)),
    is 1018 (ktab G (namedPos G ℓ)),
    is 1019 ((namedList G ℓ).map (vnum G)),
    is 1020 (klist G (ambiguousSet G ℓ)),
    -- the decorations, the words and the records
    is 1021 (List.ofFn (decoForest G).levelRank),
    is 1022 (List.ofFn fun v => bit (v ∈ core G) * coreRank G v),
    is 1023 (atab G (rows es) fun h => wordRank G (storedWord G h)),
    is 1024 (atab G (rows es) fun h => bit (word G h = storedWord G h)),
    is 1025 (atab G (rows es) fun h => bit (IsStored G h)),
    is 1026 (atab G (rows es) fun h =>
      recordRank G ((kernel G).vtx h) ((kernel G).head h)),
    -- the small relation and its local canonization
    is 1027 (List.ofFn (qInst G ℓ).vc),
    is 1028 (pcMat (qInst G ℓ)),
    is 1029 (Input.permWords (loc _ (qInst G ℓ))),
    -- the restoration
    is 1030 (ktab G fun x => (branchList G loc ℓ).idxOf x),
    is 1031 ((branchList G loc ℓ).map (vnum G)),
    is 1032 (tab (n + 1) (offs (trs G))),
    is 1033 (trs G).flatten,
    is 1034 ((pathList G (rows es) (branchList G loc ℓ)).map (arcIdx G (rows es))),
    (1035, fun l => ∃ L, IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L ∧
      l = L.map Fin.val),
    (1036, fun l => ∃ L, IsPartBlock G (fun _ => Forest.freeForestCanonRel) (freePart G) L ∧
      l = L.map Fin.val),
    (1037, fun l => ∃ π, kernelRel (lcOf loc) ℓ G π ∧ l = Input.permWords π)]

/-- **The table of the arrays.** -/
noncomputable def FL : List (ℕ × (List ℕ → Prop)) := FL0 es ++ FLK G es ℓ loc

/-- **The table of the variables.** -/
noncomputable def VL : List (ℕ × ℕ) :=
  [(0, n), (1, 2 * es.length), (4, 1), (998, U), (999, ℓ),
    (1000, (arcs G (rows es)).length), (1001, #(branchSet G)),
    (1002, (ints G (rows es)).flatten.length),
    (1220, numCandidates G ℓ), (1221, kernelMaxDegree G), (1222, bit (FirstTest G ℓ)),
    (1400, #(seeds G ℓ)),
    (1800, numAmbiguous G ℓ), (1801, bit (SecondTest G ℓ)), (1802, (namedList G ℓ).length),
    (2900, #(cycPart G)), (3200, #(freePart G))]

theorem FLK_fst : (FLK G es ℓ loc).map Prod.fst =
    [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013,
      1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028,
      1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037] := rfl

theorem FL_fst : (FL G es ℓ loc).map Prod.fst =
    [2, 3, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013,
      1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028,
      1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037] := rfl

/-- The offsets of the table of the arrays are distinct. -/
theorem FL_nodup : ((FL G es ℓ loc).map Prod.fst).Nodup := by
  rw [FL_fst]
  decide

variable {G es ℓ loc}

theorem mem_FLK {p : ℕ × (List ℕ → Prop)} (h : p ∈ FLK G es ℓ loc) :
    p ∈ FL G es ℓ loc :=
  List.mem_append_right _ h

/-- The entry of the labelling in the table of the arrays. -/
theorem mem_pi : ((1037, fun l => ∃ π, kernelRel (lcOf loc) ℓ G π ∧ l = Input.permWords π) :
    ℕ × (List ℕ → Prop)) ∈ FL G es ℓ loc :=
  mem_FLK (by unfold FLK; mem_tac)

end GraphLinear.KernelMachine
