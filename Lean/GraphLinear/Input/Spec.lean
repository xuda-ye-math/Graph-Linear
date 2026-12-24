import GraphLinear.Input.Format
import GraphLinear.Machine.Basic

/-!
# The required output, exactness and the running time `T(G, H)`

The output stream of a run on `G, H` must hold (`model def::input`, `def::canonical`,
`lem::exact_comparison`):

1. the sorted edge list of the canonical copy `K` of `G`: the pairs `a < b` of adjacent
   vertices of `K` in lexicographic order, two words each, then the marker `n` (`edgeWords`);
2. the numbering: the images `π 0, …, π (n - 1)` of an isomorphism `π : G ≅ K` (`permWords`);
3. the decision: `0` if `G` and `H` are not isomorphic, otherwise `1` followed by the images of
   an isomorphism `σ : G ≅ H`.

The canonical part comes first, so it is produced even on rejection. `Exact fmt κ P` says that
the machine program `P`, on words of `wordSize κ n` bits, halts with the required output on every
presentation of every pair of graphs on `[n]` and from every initial memory, the canonical copy
being an isomorphism invariant (`linear lem::exact`).

`Time fmt κ P G H` is `T(G, H)` of `def::cost`: the maximum running time over all numberings
of both graphs (all graphs isomorphic to `G` and `H`), all their presentations (all list orders
and orientations) and all initial memories. It is a supremum in `ℕ∞`, hence always defined;
the index set is finite and nonempty. `TimeSup fmt κ P G = sup_H T(G, H)` over all graphs `H`
on `[n]`.
-/

namespace GraphLinear.Input

open Machine

variable {n : ℕ}

/-- The sorted edge list of a graph: the pairs `a < b` of adjacent vertices in lexicographic
order, two words each, followed by the marker `n`. -/
noncomputable def edgeWords (K : Graph n) : List ℕ := by
  classical
  exact ((List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    if a < b ∧ K.Adj a b then [(a : ℕ), b] else []) ++ [n]

/-- The list of images `f 0, …, f (n - 1)` of a map on `[n]`. -/
def permWords (f : Fin n → Fin n) : List ℕ := List.ofFn fun i => (f i : ℕ)

/-- A canonical form: a graph on `[n]` for each graph on `[n]` that depends only on the
isomorphism class. -/
def IsCanonForm (canon : ∀ n, Graph n → Graph n) : Prop :=
  ∀ n (G G' : Graph n), Nonempty (G ≃g G') → canon n G = canon n G'

/-- `out` is the required output on `G, H` when `K` is the canonical copy of `G`: the sorted
edge list of `K`, the images of a numbering `π : G ≅ K`, and then `0` if `G ≇ H` or `1`
followed by the images of an isomorphism `σ : G ≅ H`. -/
def OutputSpec (K G H : Graph n) (out : List ℕ) : Prop :=
  ∃ π : G ≃g K, (IsEmpty (G ≃g H) ∧ out = edgeWords K ++ permWords π ++ [0]) ∨
    ∃ σ : G ≃g H, out = edgeWords K ++ permWords π ++ 1 :: permWords σ

/-- **Exactness** (`linear lem::exact`, `cor::joint`). On words of `wordSize κ n` bits, for
every pair of graphs on `[n]`, every presentation of both in the grammar `fmt` and every
initial memory, `P` halts with the required output for one isomorphism-invariant choice of the
canonical copy. -/
def Exact (fmt : Format) (κ : ℕ) (P : Program) : Prop :=
  ∃ canon, IsCanonForm canon ∧
    ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∀ g : Garbage (wordSize κ n), ∃ t s, HaltsIn (wordSize κ n) P (init _ (x ++ y) g) t s ∧
        OutputSpec (canon n G) G H s.out

/-- **`T(G, H)`** (`def::cost`): the maximum running time of `P` on words of `wordSize κ n`
bits over all numberings `G' ≅ G`, `H' ≅ H`, all presentations of `G'` and `H'` in the grammar
`fmt`, and all initial memories. -/
noncomputable def Time (fmt : Format) (κ : ℕ) (P : Program) (G H : Graph n) : ℕ∞ :=
  ⨆ (G' : Graph n) (_ : Nonempty (G ≃g G')) (H' : Graph n) (_ : Nonempty (H ≃g H'))
    (x : List ℕ) (_ : Presents fmt n G' x) (y : List ℕ) (_ : Presents fmt n H' y)
    (g : Garbage (wordSize κ n)), runTime (wordSize κ n) P (init _ (x ++ y) g)

/-- **`T(G) = sup_H T(G, H)`**, over all graphs `H` on `[n]`. -/
noncomputable def TimeSup (fmt : Format) (κ : ℕ) (P : Program) (G : Graph n) : ℕ∞ :=
  ⨆ H : Graph n, Time fmt κ P G H

/-! ### Basic facts -/

variable {fmt : Format} {κ : ℕ} {P : Program}

/-- Every single run is bounded by `T(G, H)`. -/
theorem runTime_le_time {G H G' H' : Graph n} (hG : Nonempty (G ≃g G'))
    (hH : Nonempty (H ≃g H')) {x y : List ℕ} (hx : Presents fmt n G' x)
    (hy : Presents fmt n H' y) (g : Garbage (wordSize κ n)) :
    runTime (wordSize κ n) P (init _ (x ++ y) g) ≤ Time fmt κ P G H :=
  le_iSup_of_le G' <| le_iSup_of_le hG <| le_iSup_of_le H' <| le_iSup_of_le hH <|
    le_iSup_of_le x <| le_iSup_of_le hx <| le_iSup_of_le y <| le_iSup_of_le hy <|
      le_iSup_of_le g le_rfl

/-- A bound on every single run bounds `T(G, H)`. -/
theorem time_le {G H : Graph n} {B : ℕ∞}
    (h : ∀ G' H' : Graph n, Nonempty (G ≃g G') → Nonempty (H ≃g H') → ∀ x y,
      Presents fmt n G' x → Presents fmt n H' y → ∀ g : Garbage (wordSize κ n),
        runTime (wordSize κ n) P (init _ (x ++ y) g) ≤ B) :
    Time fmt κ P G H ≤ B :=
  iSup_le fun G' => iSup_le fun hG => iSup_le fun H' => iSup_le fun hH => iSup_le fun x =>
    iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun g =>
      h G' H' hG hH x y hx hy g

theorem time_le_timeSup (G H : Graph n) : Time fmt κ P G H ≤ TimeSup fmt κ P G :=
  le_iSup (fun H => Time fmt κ P G H) H

theorem timeSup_le {G : Graph n} {B : ℕ∞} (h : ∀ H : Graph n, Time fmt κ P G H ≤ B) :
    TimeSup fmt κ P G ≤ B :=
  iSup_le h

/-- `T(G, H)` is a maximum over a nonempty set: `G` and `H` have presentations, and every run
on them, from every initial memory, is bounded by `T(G, H)`. -/
theorem exists_run_le_time (G H : Graph n) :
    ∃ x y, Presents fmt n G x ∧ Presents fmt n H y ∧
      ∀ g : Garbage (wordSize κ n), runTime (wordSize κ n) P (init _ (x ++ y) g) ≤
        Time fmt κ P G H := by
  obtain ⟨x, hx⟩ := exists_presents fmt G
  obtain ⟨y, hy⟩ := exists_presents fmt H
  exact ⟨x, y, hx, hy, fun g => runTime_le_time ⟨.refl⟩ ⟨.refl⟩ hx hy g⟩

end GraphLinear.Input
