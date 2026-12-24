# What the Lean theorems say, and the modelling decisions behind them

This note is for a reader who wants to judge whether the Lean theorems in this directory say
what the paper *Random Graph Isomorphism in Linear Expected Time at Every Edge Probability*
says. Lean checks that the proofs are correct. Lean cannot check that the *definitions* the
theorems are stated with mean what a reader expects: that is the purpose of this review. About
1,100 lines have to be read; the other 190,000 are proof.

Every decision below was taken while formalizing, without the author of the paper. Most items
end with a question. Comments on the items are what is asked for.

The formalization follows the proof outline in `Pseudo-Proofs/` and the paper as of commit
`ffe2634`.

## 1. The statements

`GraphLinear/MainTheorems.lean` (the algorithm of the current version of the paper):

```lean
theorem theorem1 (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C : ℝ), Exact fmt κ P ∧ JointBounds fmt κ P C

theorem theorem2 (fmt : Format) (hW : ∃ A j, WiebkingHyp A j) (hS : ShiloachHyp) :
    ∃ (κ : ℕ) (P : Program) (C D : ℝ), Exact fmt κ P ∧ 0 < D ∧ IndepBounds fmt κ P C D ∧
      TemplateBounds fmt κ P C D
```

In words. Theorem 1: for every input grammar there is one deterministic program on a word RAM
that is exact on every input and whose running time `T(G) = sup_H T(G, H)` satisfies
`E[T(G)] ≤ C (n + p n²)` and `Pr[T(G) > C (n + p n²)] ≤ exp (-(log₂ n)⁴)` under `G(n, p)`, for
all `n ≥ 1` and all `p ∈ [0, 1]`. Theorem 2: the same with `n + μ` for independent edges whose
probabilities all lie in `[D/n, 1 - D/n]` (`μ` the mean number of edges), in particular for the
template laws `G_F(p)`. `MainTheorems.theorems` gives both for one program and one `C`;
`MainTheorems.paper` adds `lem::exact` (worst case) and `thm::uniform`.

`GraphLinear/Statement.lean` has Theorem 1 for the algorithm of the first public version of the
paper (commit `5a8a036`: second procedure by selection and propagation).

Checked: `lake --wfail build GraphLinear` passes (Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); `#print axioms` of the four theorems gives
`propext`, `Classical.choice`, `Quot.sound`; the library contains no `sorry`, `axiom` or
`native_decide`.

## 2. What has to be read

| File | Lines | Content |
|---|---|---|
| `GraphLinear/Machine/Basic.lean` | 253 | the machine: instructions, one step, halting, running time, initial state, word size |
| `GraphLinear/Input/Format.lean` | 130 | the four input grammars, `Presents` |
| `GraphLinear/Input/Spec.lean` | 118 | the required output, `Exact`, `Time`, `TimeSup` |
| `GraphLinear/External/Hypotheses.lean` | 158 | the two cited results as hypotheses |
| `GraphLinear/Probability/Bounds.lean` | 76 | `WorstCaseBound`, `UniformBounds`, `JointBounds` |
| `GraphLinear/Probability/BoundsIndep.lean` | 175 | `InRange`, `meanEdges`, `IndepBounds`, `TemplateBounds` |
| `GraphLinear/Random/Indep.lean` | 172 | the law of independent edges, the template law |
| `GraphLinear/MainTheorems.lean` | 76 | the statements |

Also used, and with the files above the complete list of what the statements depend on:

- `Graph n` (`GraphLinear/Basic.lean`): a simple graph on `Fin n`;
- `Scales.b n = ⌈log₂ (n + 2)⌉` and `Scales.f A j u = 2 ^ (A · b(u) ^ j)`
  (`GraphLinear/Scales.lean`);
- `Random.gnp` (`GraphLinear/Random/Bridge.lean`): an abbreviation of Mathlib's
  `SimpleGraph.binomialRandom (Fin n) p`;
- `Random.hetWeight` and `Random.vertexPairs` (`GraphLinear/Random/Flips.lean`), which
  `Random.indep` unfolds to;
- four small definitions of program fragments in `GraphLinear/Machine/Facts.lean`
  (`Instr.TapeOnly`, `Instr.RamOnly`, `TapeProgram`, `RamRoutine`), used by the two hypotheses.

Everything else in the library is proof.

## 3. The decisions

### A. The machine

The paper: "We use a deterministic word RAM with `O(log(n+2))` bits per word, enough for
polynomially bounded indices. Each word access, comparison or elementary arithmetic operation
on indices costs one step. General canonization may also use a sequential work tape at bit
cost."

**A1. A unit-cost word RAM with multiplication.** Finitely many registers, a memory addressed
by words, a read-only input stream, a write-only output stream and one work tape of bits.
Every instruction costs one step, including `mul`, `div`, `mod`. Jump targets are constants of
the program text (no indirect jump).
*Question: do `mul`, `div` and `mod` count as "elementary arithmetic operations" at unit cost,
or should the model be more restrictive (an AC⁰ RAM)?*

**A2. Words of `κ ⌈log₂ (n + 2)⌉` bits, `κ` chosen by the theorem.** `κ` is a constant: it
depends on the grammar and on the program of the canonization hypothesis, not on `n`.
*Question: is `w = κ ⌈log₂ (n + 2)⌉` with an existential constant `κ` the intended reading of
"`O(log(n+2))` bits per word"?*

**A3. Overflow is a fault, and a fault is infinite time.** An instruction whose result does not
fit a word, or a read past the end of the input, stops the machine without halting; such a run
has running time `⊤`, which breaks every bound. So the theorems imply that the program never
overflows. *Question: none expected; this is the strict reading.*

**A4. Arbitrary initial memory.** The `2 ^ w` memory cells hold arbitrary words at the start
and every bound is for the worst initial content. Nothing is initialized for free.
*Question: none expected; a zeroed memory would give a weaker theorem.*

**A5. The program text may contain large constants.** A program is a finite list of
instructions and is the same for all `n`, but a `const` instruction may carry any natural
number; it faults when the number is not a word at run time. The program of the paper's
algorithm contains the constants of the naming procedure (one of them has about 3,700 bits)
and loads them only behind a test that makes them words.
*Question: is a program whose text contains such constants acceptable as "one algorithm"?*

### B. Input and output

**B1. One program per input grammar.** The four grammars of the paper are covered (edge list
or neighbor lists, delimited by lengths or by end markers); the grammar is a parameter of the
theorem, so there are four programs, not one that detects the grammar.
*Question: is that the meaning of "only the input grammar and the computational model are
fixed in advance"?*

**B2. Only valid inputs of equal order.** The statements speak about two graphs on the same
vertex set `[n]`, each given by a valid presentation ("We assume valid inputs"). Nothing is
claimed for malformed input, and a target `H` of a different order is not an input at all.
*Question: is that the intended scope?*

**B3. The output.** The sorted edge list of a canonical copy of `G`, a numbering of `G` onto
it, then `0` if `G ≇ H` or `1` and an isomorphism `G ≅ H`. The canonical copy must depend only
on the isomorphism class of `G` (`Exact`, `IsCanonForm`).
*Question: is this the output the paper means (one image per vertex, one record per edge, then
the answer)?*

**B4. The running time.** `T(G, H)` is the maximum over all relabellings of `G` and of `H`, all
their presentations (all orders and orientations of the lists) and all initial memories;
`T(G) = sup_H T(G, H)` over all `H` on `[n]`. *Question: is this the paper's `def::cost`?*

### C. Probability

**C1. `G(n, p)`** is Mathlib's binomial random graph. Expectations are integrals of
`[0, ∞]`-valued functions; an infinite running time is the value `∞`.

**C2. Theorem 1 holds for all `n ≥ 1` and all `p ∈ [0, 1]`** with one constant `C`. For `n = 0`
the expectation bound would read `E[T] ≤ 0`, which is false, so `n ≥ 1` is necessary.

**C3. The law of Theorem 2** (`Random.indep n pe`): a probability `pe e ∈ [0, 1]` for every
unordered pair `e`; the values on pairs `{v, v}` play no role (`indep_congr`). The range
`InRange D n pe` asks `D/n ≤ pe e ≤ 1 - D/n` for every pair of distinct vertices, and
`μ = Σ_e pe e` over these pairs. The library proves: it is a probability measure, each pair is
an edge with its own probability, the edges are independent, and constant probabilities give
`G(n, p)`.

**C4. The constants are existential and astronomically large.** The theorems say "there are
`C` and `D`". The proof gives no usable values: the naming procedure of the second procedure
declines every graph with fewer than `2^262160` vertices, and for `2 ≤ n < 2 D` the range of
Theorem 2 is empty, so Theorem 2 says something only for very large `n`. For smaller `n` the
bounds of Theorem 1 hold because `C` is large. The paper's proof takes `D` "sufficiently
large" and uses large absolute constants (`Pseudo-Proofs/README.md`); the formalization had to
pick explicit values and did not try to make them small.
*Question: is this how the paper means its theorems, and should the size of the constants be
stated next to the formal theorems?*

### D. The two cited results

They are hypotheses, stated as propositions about programs of this same machine.

**D1. Canonization (Wiebking 2020), `WiebkingHyp A j`.** There is a *tape program* (a Turing
machine with finitely many registers: no memory access, no streams) that, given a simple graph
on `[u]` as a unary order and an adjacency matrix on an otherwise blank tape, halts within
`2 ^ (A ⌈log₂ (u + 2)⌉ ^ j)` steps with the head back at `0` and the tape holding a numbering
`π` with `π K = F u K` for an isomorphism-invariant canonical form `F`. The main theorems take
any `A` and `j`.
*Question: is this a fair statement of what the cited paper proves (it treats more general
objects; the step from a published algorithm to a Turing machine with this running time is
assumed here)?*

**D2. Least rotation (Shiloach 1981), `ShiloachSpec cS S`.** A RAM routine that finds the least
start of a lexicographically least rotation of a string of words within `cS (|x| + 1)` steps
and as many extra cells. It could be proved instead of assumed (a few thousand lines).

**D3. The constants depend on the cited programs.** The paper's "absolute constants" `κ`, `K`,
`C`, `D` are, in the Lean statements, constants chosen after the two hypotheses: they depend on
the grammar and on the programs that the hypotheses provide, and not on `n`, on the edge
probabilities or on the graphs.

### E. Scope

Not formalized: the lower bounds (`Pseudo-Proofs/optimality.md`), the corollaries `cor::sparse`
and `cor::snapshots`, the experiments.

Where the formal statements differ in form from the proof outline (explicit constants and
thresholds instead of asymptotic notation, a different but equivalent threshold in two
lemmas, readings chosen where the outline is brief), working reports say so lemma by lemma.
They are not part of this directory and are available on request. None of the outline's
statements was found false.

## 4. What a different decision would cost

| Decision | If changed | Rough cost |
|---|---|---|
| A4 zeroed initial memory | a weaker theorem; follows from the present one | none |
| A1 no unit-cost `mul` / `div` | the routines that use them need other code | weeks |
| B1 one program for all grammars | a dispatcher in front of the four programs | days |
| B2 behaviour on malformed input | a validating parser and a new output clause | days to weeks |
| D2 prove Shiloach's routine | a new routine with its proof | about a week |
| D1 prove the canonization | out of reach | — |
| A2, A3, B3, B4, C1 to C3 | these fix what the theorem *is*; a change means restating and re-checking the top level | days each |
