# Lean 4 formalization of the two main theorems

A machine-checked proof, in Lean 4 with Mathlib, of the two main theorems of *Random Graph
Isomorphism in Linear Expected Time at Every Edge Probability*: one deterministic program on a
unit-cost word RAM that is exact on every input and runs in expected time `O(n + p n²)` under
`G(n, p)` for every `p` (Theorem 1), and in expected time `O(n + μ)` for independent edges with
probabilities in `[D/n, 1 - D/n]`, in particular for the template laws `G_F(p)` (Theorem 2).

The statements are in [`GraphLinear/MainTheorems.lean`](GraphLinear/MainTheorems.lean). What
they mean, and every modelling decision behind them, is in [`DECISIONS.md`](DECISIONS.md):
**read that file first**. It lists the eight files (about 1,100 lines) that a reader has to
trust; the rest of the library (923 modules, about 190,000 lines) is proof.

## What is assumed

Two published results are hypotheses of the theorems and are not proved here
([`GraphLinear/External/Hypotheses.lean`](GraphLinear/External/Hypotheses.lean)):

- canonization of graphs in time `exp (O((log n) ^ j))` (Wiebking 2020), as `WiebkingHyp`;
- the least rotation of a string in linear time (Shiloach 1981), as `ShiloachHyp`.

There is no other hypothesis: the library contains no `sorry`, no `axiom` and no
`native_decide`, and `#print axioms` of the main theorems gives the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`.

Not formalized: the lower bounds, the corollaries `cor::sparse` and `cor::snapshots`, the
experiments.

## How to check it

With [elan](https://github.com/leanprover/elan) installed, from this directory:

```
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The toolchain (Lean 4.36.0) and the Mathlib
revision are pinned in `lean-toolchain` and `lake-manifest.json`. To see the axioms a theorem
depends on, add `#print axioms GraphLinear.MainTheorems.theorem1` at the end of
`GraphLinear/MainTheorems.lean`.

## Layout

The formalization follows the proof outline in [`Pseudo-Proofs/`](../Pseudo-Proofs) (as of
commit `ffe2634`); docstrings cite its labels, for example `linear cor::joint`.

| Part | Folders of `GraphLinear/` |
|---|---|
| The machine and its program logic | `Machine`, `Structured`, `Routines` |
| Input, output, the cited results | `Input`, `External` |
| Probability | `Probability`, `Random`, `Trials`, `Samples` |
| The programs and their running times | `Pilot`, `Dense`, `KernelMachine`, `BlocksMachine`, `NamingMachine`, `PhasesMachine`, `Driver`, `DriverV2` |
| The mathematics of the procedures (refinement, kernel, comparison, names, blocks, phases) and their probability bounds | the other folders |
| The statements | `MainTheorems.lean` (current algorithm), `Statement.lean` (Theorem 1, algorithm of the first version) |

## How it was made

The Lean code was written by AI agents (Claude, through Claude Code) working in parallel under
human direction. Every proof is checked by Lean. The definitions that the statements depend on
were read against the paper by reviewing agents; they have not yet been read by the author of
the paper, which is what `DECISIONS.md` asks for.
