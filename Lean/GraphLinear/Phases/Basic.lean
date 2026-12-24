import GraphLinear.Pieces.Select
import GraphLinear.Blocks.Thin
import GraphLinear.Blocks.Cut
import GraphLinear.Scales

/-!
# The phases of the second procedure: definitions

components def::phases. The input is a graph `J` on a vertex set `V ⊆ Fin n` with initial
colours `c₀`. Step 1: three counting rounds on `J` give `P`; the fixed matrix is
`A = Thin(J, P)` (`startMat`) and the first colours are `P⁺⁺`, five rounds on `J` (`start`).
Step 2: phase `i` has parameter `t = 2 ^ i`, active set `S_i` and colours `c_i`; it computes
`E_i = Cut(A | S_i, c_i, t)` with the last colours `q_i` (`5 t + 1` rounds) and removes the
vertices `R_i` of the components of `E_i` (on `S_i`, loops ignored) of order at most `2 t`.
Step 3: `S_{i+1} = S_i \ R_i` with the colours `q_i`. The colours are kept uncompressed: a round
reads only the order type of the colours on the active set (`Blocks.roundsOn_congr_ord`), and
`Phases.stateAtC_spec` shows that compressing them changes nothing else.
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-! ### Definitions

Everything lives on `Fin n` with an active set. Only the entries of the matrices inside the
active set and the colours of the active vertices are used. -/

/-- The state before a phase: the active set and the current colours (meaningful on the active
set). -/
structure State (n : ℕ) where
  /-- The active vertices. -/
  act : Finset (Fin n)
  /-- The current colours. -/
  col : Fin n → ℕ

/-- The colours after `k` counting rounds on the active restriction of `A` from the current
colours. -/
def roundsAt (A : Mat n) (s : State n) (k : ℕ) : Fin n → ℕ := roundsOn A s.act s.col k

/-- The last colours of the phase with parameter `t`: `5 t + 1` rounds. -/
def lastCol (A : Mat n) (s : State n) (t : ℕ) : Fin n → ℕ := roundsAt A s (5 * t + 1)

/-- The temporary matrix `E = Cut(A | active, current colours, t)` of the phase. -/
def cutMat (A : Mat n) (s : State n) (t : ℕ) : Mat n := cut A s.act s.col t

/-- The vertices removed by the phase: those in components of `E` of order at most `2 t`. -/
noncomputable def removed (A : Mat n) (s : State n) (t : ℕ) : Finset (Fin n) :=
  Pieces.small (cutMat A s t) s.act (2 * t)

/-- The state after the phase: the survivors with the last colours. (The paper compresses the
colours "in their previous order"; a round reads only the order type of the colours on the
active set, and `stateAtC_spec` shows that the compressed run has the same active sets, cut
matrices, last colours and removed sets.) -/
noncomputable def next (A : Mat n) (s : State n) (t : ℕ) : State n :=
  ⟨s.act \ removed A s t, lastCol A s t⟩

/-- components def::phases, steps 2 and 3: the state before phase `i`, whose parameter is
`t = 2 ^ i`. -/
noncomputable def stateAt (A : Mat n) (s₀ : State n) : ℕ → State n
  | 0 => s₀
  | i + 1 => next A (stateAt A s₀ i) (2 ^ i)

/-- The active set `S_i` before phase `i`. -/
noncomputable def actAt (A : Mat n) (s₀ : State n) (i : ℕ) : Finset (Fin n) :=
  (stateAt A s₀ i).act

/-- The colours `c_i` before phase `i`. -/
noncomputable def colAt (A : Mat n) (s₀ : State n) (i : ℕ) : Fin n → ℕ :=
  (stateAt A s₀ i).col

/-- The cut matrix `E_i` of phase `i`. -/
noncomputable def cutAt (A : Mat n) (s₀ : State n) (i : ℕ) : Mat n :=
  cutMat A (stateAt A s₀ i) (2 ^ i)

/-- The last colours `q_i` of phase `i`. -/
noncomputable def lastAt (A : Mat n) (s₀ : State n) (i : ℕ) : Fin n → ℕ :=
  lastCol A (stateAt A s₀ i) (2 ^ i)

/-- The set `R_i` removed in phase `i`. -/
noncomputable def removedAt (A : Mat n) (s₀ : State n) (i : ℕ) : Finset (Fin n) :=
  removed A (stateAt A s₀ i) (2 ^ i)

/-- The component order histogram of `E_i` on the active set of phase `i` (all components). -/
noncomputable def histAt (A : Mat n) (s₀ : State n) (i : ℕ) : Multiset ℕ :=
  Pieces.hist (cutAt A s₀ i) (actAt A s₀ i)

/-- components def::phases, step 1: the colours after `k` rounds on `J` (on the vertex set `V`)
from the initial colours `c₀`. -/
noncomputable def prepCol (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) (k : ℕ) :
    Fin n → ℕ :=
  roundsOn (adjMat J) V c₀ k

/-- components def::phases, step 1: the fixed matrix `A = Thin(J, P)`, `P` = three rounds. -/
noncomputable def startMat (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) : Mat n :=
  thin (adjMat J) V (prepCol J V c₀ 3)

/-- components def::phases, step 1: the state before the first phase: all of `V` with the
colours `P⁺⁺` (five rounds in all). -/
noncomputable def start (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) : State n :=
  ⟨V, prepCol J V c₀ 5⟩

/-- The state `s'` with the matrix `A'` is a copy by `σ` of the state `s` with the matrix `A`:
the active set, the colours on it and the matrix inside it are carried by `σ`. (With `σ = 1`:
the phases read the matrix and the colours only inside the active set.) -/
structure IsCopy (σ : Equiv.Perm (Fin n)) (A A' : Mat n) (s s' : State n) : Prop where
  act : s'.act = s.act.map σ.toEmbedding
  col : ∀ x ∈ s.act, s'.col (σ x) = s.col x
  mat : ∀ x ∈ s.act, ∀ y ∈ s.act, A' (σ x) (σ y) = A x y

/-! ### Basic facts -/

theorem actAt_zero (A : Mat n) (s₀ : State n) : actAt A s₀ 0 = s₀.act := rfl

theorem colAt_zero (A : Mat n) (s₀ : State n) : colAt A s₀ 0 = s₀.col := rfl

theorem actAt_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    actAt A s₀ (i + 1) = actAt A s₀ i \ removedAt A s₀ i := rfl

theorem colAt_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    colAt A s₀ (i + 1) = lastAt A s₀ i := rfl

theorem lastAt_eq (A : Mat n) (s₀ : State n) (i : ℕ) :
    lastAt A s₀ i = roundsAt A (stateAt A s₀ i) (5 * 2 ^ i + 1) := rfl

theorem removedAt_eq (A : Mat n) (s₀ : State n) (i : ℕ) :
    removedAt A s₀ i = Pieces.small (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i) := rfl

theorem removedAt_subset (A : Mat n) (s₀ : State n) (i : ℕ) :
    removedAt A s₀ i ⊆ actAt A s₀ i :=
  Pieces.small_subset _ _ _

theorem actAt_succ_subset (A : Mat n) (s₀ : State n) (i : ℕ) :
    actAt A s₀ (i + 1) ⊆ actAt A s₀ i := sdiff_subset

/-- The active sets decrease. -/
theorem actAt_antitone (A : Mat n) (s₀ : State n) {i i' : ℕ} (h : i ≤ i') :
    actAt A s₀ i' ⊆ actAt A s₀ i := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact (actAt_succ_subset A s₀ _).trans ih

theorem actAt_subset (A : Mat n) (s₀ : State n) (i : ℕ) : actAt A s₀ i ⊆ s₀.act :=
  actAt_antitone A s₀ (Nat.zero_le i)

/-- The kept colours of `Thin` are the colours of the first state: `P⁺⁺` is five rounds. -/
theorem prepCol_five (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    roundsOn (adjMat J) V (prepCol J V c₀ 3) 2 = (start J V c₀).col :=
  (roundsOn_add _ _ _ 3 2).symm

/-- The first matrix is symmetric on `V` (refinement lem::thin). -/
theorem startMat_isSymmOn (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    IsSymmOn (startMat J V c₀) V :=
  thin_isSymmOn (adjMat_isSymmOn J V) _

/-- components lem::order, "undo the initial block changes of thin": `J` and `A` differ by block
changes on the colours of the first state (refinement lem::thin). -/
theorem startMat_blockChange (J : Graph n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) :
    BlockChange V (start J V c₀).col (adjMat J) (startMat J V c₀) := by
  have h := thin_blockChange (adjMat_isSymmOn J V) (prepCol J V c₀ 3)
  rwa [prepCol_five] at h

/-- The cut matrix of a phase is symmetric on the active set. -/
theorem cutAt_isSymmOn {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i : ℕ) :
    IsSymmOn (cutAt A s₀ i) (actAt A s₀ i) :=
  cut_isSymmOn (hA.mono (actAt_subset A s₀ i)) _ _

/-- components lem::order: the change between `E_i` and the active restriction of `A` is
constant on every pair of last colours (refinement lem::cut). -/
theorem cutAt_blockChange {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i : ℕ) :
    BlockChange (actAt A s₀ i) (lastAt A s₀ i) A (cutAt A s₀ i) :=
  cut_blockChange (hA.mono (actAt_subset A s₀ i)) _ _

/-- The last colours of a phase refine its first colours. -/
theorem lastAt_refinesOn (A : Mat n) (s₀ : State n) (i : ℕ) :
    RefinesOn (actAt A s₀ i) (lastAt A s₀ i) (colAt A s₀ i) :=
  roundsOn_refinesOn A _ _ (Nat.zero_le _)

/-- components lem::order, "every later colour determines each of its earlier colours": the
colours before a later phase refine the last colours of an earlier phase. -/
theorem colAt_refinesOn_lastAt (A : Mat n) (s₀ : State n) {i' i : ℕ} (h : i' < i) :
    RefinesOn (actAt A s₀ i) (colAt A s₀ i) (lastAt A s₀ i') := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · exact (((lastAt_refinesOn A s₀ i).mono (actAt_succ_subset A s₀ i)).trans
        ((ih h').mono (actAt_succ_subset A s₀ i)))
    · exact RefinesOn.refl _ _

/-- components lem::order, "no ones cross the boundary": `E_i` is zero between the removed
vertices and the survivors. -/
theorem cutAt_eq_false_of_removed (A : Mat n) (s₀ : State n) (i : ℕ) {x y : Fin n}
    (hx : x ∈ removedAt A s₀ i) (hy : y ∈ actAt A s₀ (i + 1)) :
    cutAt A s₀ i x y = false ∧ cutAt A s₀ i y x = false := by
  rw [actAt_succ, mem_sdiff] at hy
  exact Pieces.eq_false_of_mem_small hx hy.1 hy.2

end GraphLinear.Phases
