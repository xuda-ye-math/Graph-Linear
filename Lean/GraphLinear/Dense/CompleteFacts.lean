import GraphLinear.Dense.CompleteRec
import GraphLinear.Dense.CompleteOutput
import GraphLinear.Routines.TapeRun

/-!
# The loop over the components: context and invariant

`Ctx` collects what the loop over the components reads from the state `σ₀` in which it starts
(after the allocation of `REC` and `ROFF`): the incidence lists, the components stored with their
offsets, the global colours, the marks of the remaining vertices, the sizes, the dead scratch
arrays, the blank tape and the free cells. `LoopInv j` is the state after `j` components: the
records of the first `j` components written into `REC` (`recFlat`, of length `recLen`), their
offsets in `ROFF`, the labels of their vertices in `LAB`, and the frame. The records of all
components fit into the `3 n + 2 m` cells of `REC` (`recLen_le`), and the rows of all their
vertices have at most `2 m` entries in all (`sum_deg_le`).
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape Structured Structured.Incidence Pilot
open scoped Classical

variable {n : ℕ}

/-- The lists of the components as lists of natural numbers. -/
abbrev valsOf (Ts : List (List (Fin n))) : List (List ℕ) := Ts.map fun T => T.map (·.val)

/-- The total length of the records of the first `j` lists. -/
noncomputable def recLen (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (Ts : List (List (Fin n))) (j : ℕ) : ℕ :=
  ∑ i ∈ range j, (recList X I C (Ts.getD i [])).length

/-- The records of the first `j` lists, one after the other. -/
noncomputable def recFlat (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (Ts : List (List (Fin n))) (j : ℕ) : List ℕ :=
  ((List.range j).map fun i => recList X I C (Ts.getD i [])).flatten

section Records

variable {X : Graph n} {I : Input n} {C : Relations.GraphCanonizer} {Ts : List (List (Fin n))}

theorem recFlat_succ (j : ℕ) :
    recFlat X I C Ts (j + 1) = recFlat X I C Ts j ++ recList X I C (Ts.getD j []) := by
  simp [recFlat, List.range_succ]

theorem recLen_succ (j : ℕ) :
    recLen X I C Ts (j + 1) = recLen X I C Ts j + (recList X I C (Ts.getD j [])).length := by
  simp [recLen, sum_range_succ]

theorem length_recFlat (j : ℕ) : (recFlat X I C Ts j).length = recLen X I C Ts j := by
  induction j with
  | zero => simp [recFlat, recLen]
  | succ j ih => rw [recFlat_succ, recLen_succ, List.length_append, ih]

theorem recLen_mono {i j : ℕ} (h : i ≤ j) : recLen X I C Ts i ≤ recLen X I C Ts j :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- The records of all lists fit into `3 n + 2 m` cells. -/
theorem recLen_le (hL : Listing X I Ts) {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {j : ℕ} (hj : j ≤ Ts.length) : recLen X I C Ts j ≤ 3 * n + 2 * es.length :=
  (recLen_mono hj).trans (sum_length_recList_le hL hes C)

end Records

/-- The rows of the vertices of the lists have at most `2 m` entries in all. -/
theorem sum_deg_le {X : Graph n} {I : Input n} {Ts : List (List (Fin n))} (hL : Listing X I Ts)
    (es : List (Fin n × Fin n)) :
    ∑ j ∈ range Ts.length, (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum ≤
      2 * es.length := by
  have h1 : ∑ j ∈ range Ts.length, (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum =
      ((valsOf Ts).flatten.map (deg (half (vals es)))).sum := by
    have := sum_range_getD (valsOf Ts) (fun l => (l.map (deg (half (vals es)))).sum) []
    rw [List.length_map] at this
    rw [this]
    simp [List.map_flatten, List.sum_flatten, Function.comp_def]
  have hnd : (valsOf Ts).flatten.Nodup := by
    rw [← List.map_flatten]
    exact hL.nodup_flatten.map Fin.val_injective
  have hlt : ∀ x ∈ (valsOf Ts).flatten, x < n := by
    intro x hx
    rw [← List.map_flatten] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.isLt
  have hv : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  rw [h1, ← List.sum_toFinset _ hnd]
  calc ∑ x ∈ (valsOf Ts).flatten.toFinset, deg (half (vals es)) x
      ≤ ∑ x ∈ range n, deg (half (vals es)) x :=
        sum_le_sum_of_subset fun x hx => mem_range.2 (hlt x (List.mem_toFinset.1 hx))
    _ = 2 * es.length := by
        rw [← off, off_eq_length (fst_mem_half hv), length_half]
        simp [vals]

/-- The context of the loop over the components, in the state `σ₀` in which it starts. -/
structure Ctx (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (I : Input n)
    (Ts : List (List (Fin n))) (σ₀ : HState) : Prop where
  rows : HasRows t a n (vals es) σ₀
  sep : Sep t a v d
  nv : σ₀.var (v + 9) = Ts.length
  bv : σ₀.var (v + 20) = 3 * n + 2 * es.length
  fa : ∀ j < Ts.length, ∀ i (hi : i < (Ts.getD j []).length),
    (σ₀.arr (d + 12))[offs (valsOf Ts) j + i]? = some ((Ts.getD j [])[i] : ℕ)
  oc : ∀ j ≤ Ts.length, (σ₀.arr (d + 13))[j]? = some (offs (valsOf Ts) j)
  sr : ∀ x ∈ rest I, (σ₀.arr (d + 10))[(x : ℕ)]? = some (sigRank X I x)
  marks : σ₀.arr (d + 4) = List.ofFn fun x : Fin n => if x ∈ rest I then 1 else 0
  live : ∃ L, σ₀.live = (d + 21) :: (d + 20) :: L ∧ ∀ i, 20 ≤ i → i < 100 → d + i ∉ L
  roffLen : (σ₀.arr (d + 21)).length = Ts.length + 2
  tape : σ₀.tape = fun _ => false
  head : σ₀.head = 0
  cap : σ₀.used + 100 * (n + es.length + 1) + n * n + M < 2 ^ w

/-- The arrays that the loop over the components writes. -/
def LoopArrs (d : ℕ) (A : ℕ) : Prop :=
  A = d + 5 ∨ A = d + 11 ∨ A = d + 20 ∨ A = d + 21 ∨ (d + 22 ≤ A ∧ A < d + 100)

/-- The state after the first `j` components. -/
structure LoopInv (v d n : ℕ) (X : Graph n) (I : Input n) (C : Relations.GraphCanonizer)
    (Ts : List (List (Fin n))) (B : ℕ) (σ₀ ρ : HState) (j : ℕ) : Prop where
  p : ρ.var (v + 22) = recLen X I C Ts j
  recs : ρ.arr (d + 20) = padArr (recFlat X I C Ts j) B
  roff : ρ.arr (d + 21) = tab (Ts.length + 2) fun i => if i < j then recLen X I C Ts i else 0
  lab : ∀ j' < j, ∀ i (hi : i < (Ts.getD j' []).length),
    (ρ.arr (d + 5))[((Ts.getD j' [])[i] : ℕ)]? = some (permTab (labOf X I C (Ts.getD j' [])) i)
  labLen : (ρ.arr (d + 5)).length = n
  locLen : (ρ.arr (d + 11)).length = n
  keeps : Keeps (win v 22 200) (LoopArrs d) σ₀ ρ
  live : ρ.live = σ₀.live
  used : ρ.used = σ₀.used
  dead : ∀ i, 22 ≤ i → i < 100 → ρ.arr (d + i) = []

end GraphLinear.Dense.Complete
