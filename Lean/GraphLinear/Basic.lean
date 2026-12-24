import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Graphs on an initial segment of the natural numbers

The inputs of the comparison are simple undirected graphs on `[n] = {0, …, n - 1}`.
-/

namespace GraphLinear

/-- A simple undirected graph on `[n]`. -/
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

end GraphLinear
