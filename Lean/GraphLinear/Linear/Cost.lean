import GraphLinear.Input.Facts
import GraphLinear.Linear.Flow

/-!
# The counted cost of the combined algorithm

The counted cost of `G` for the constants `A`, `j` of the canonization bound `f A j` is

  `countedCost A j G = n + m + 1 + branchCost A j (work G)`,

where the counted work `branchCost` of the branch on the working graph is `f A j u` for the
local call on the `u` ambiguous kernel vertices when the kernel procedure accepts, and the counted
cost of the second procedure when it declines. The summand `n + m + 1` stands for everything that
is linear in the input on every graph: reading, the orientation, the kernel procedure up to its
local call and the output.

The counted cost is the one function of the graph through which the running time is bounded. It
is an isomorphism invariant (`countedCost_iso`), so it bounds the work on every numbering of the
graph, and on every graph it is at most `f (A + 6) j n = 2 ^ ((A + 6) b ^ j)`
(`countedCost_le_f`, the worst case of `linear lem::exact`).
-/

namespace GraphLinear.Linear

open Scales Input

variable {n : ℕ} (Ker : KernelSide) (Sec : DenseSide)

open scoped Classical in
/-- The counted work of the branch on the working graph `X`: the local call on `u = |Q|`
points if the kernel procedure accepts, the counted cost of the second procedure otherwise
(which is `n ℓ + m + f(n)` on the third branch). -/
noncomputable def branchCost (A j : ℕ) (X : Graph n) : ℕ :=
  if Ker.accepts X then f A j (Ker.ambig X) else Sec.count A j X

/-- **The counted cost** of the combined algorithm on `G`, for the constants `A`, `j` of the
canonization bound: `n + m + 1` for reading, the orientation, the kernel procedure up to its
local call and the output, and the counted work of the branch on the working graph. The
summand `1` keeps the cost positive on the graph without vertices. -/
noncomputable def countedCost (A j : ℕ) (G : Graph n) : ℕ :=
  n + edgeCount G + 1 + branchCost Ker Sec A j (work G)

/-- The counted cost contains the linear part `n + m + 1`. -/
theorem le_countedCost (A j : ℕ) (G : Graph n) :
    n + edgeCount G + 1 ≤ countedCost Ker Sec A j G :=
  Nat.le_add_right _ _

/-- The counted work when the kernel procedure accepts: the local call on `u` points. -/
theorem branchCost_of_accepts (A j : ℕ) {X : Graph n} (h : Ker.accepts X) :
    branchCost Ker Sec A j X = f A j (Ker.ambig X) := by
  simp [branchCost, h]

/-- The counted work when the kernel procedure declines: the counted cost of the second
procedure. -/
theorem branchCost_of_not_accepts (A j : ℕ) {X : Graph n} (h : ¬ Ker.accepts X) :
    branchCost Ker Sec A j X = Sec.count A j X := by
  simp [branchCost, h]

/-- The counted work on the third branch: the selection phase and the call on the whole
working graph. -/
theorem branchCost_of_whole (A j : ℕ) {X : Graph n} (h : branch Ker X = .whole) :
    branchCost Ker Sec A j X = n * ℓ n + edgeCount X + f A j n := by
  obtain ⟨h1, h2⟩ := (branch_eq_whole_iff Ker X).1 h
  rw [branchCost_of_not_accepts Ker Sec A j h1, Sec.count_of_none A j X h2]

/-- The counted work of the branch is an isomorphism invariant. -/
theorem branchCost_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (X : Graph n) :
    branchCost Ker Sec A j (σ • X) = branchCost Ker Sec A j X := by
  by_cases h : Ker.accepts X
  · rw [branchCost_of_accepts Ker Sec A j h,
      branchCost_of_accepts Ker Sec A j ((accepts_smul Ker σ X).2 h),
      Ker.ambig_iso (smulIso σ X)]
  · rw [branchCost_of_not_accepts Ker Sec A j h,
      branchCost_of_not_accepts Ker Sec A j fun h' => h ((accepts_smul Ker σ X).1 h'),
      Sec.count_iso A j (smulIso σ X)]

/-- The counted cost is invariant under relabelling. -/
theorem countedCost_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    countedCost Ker Sec A j (σ • G) = countedCost Ker Sec A j G := by
  rw [countedCost, countedCost, edgeCount_smul, work_smul, branchCost_smul]

/-- The counted cost is an isomorphism invariant: it bounds the work on every numbering of the
graph. -/
theorem countedCost_iso (A j : ℕ) {G G' : Graph n} (φ : G ≃g G') :
    countedCost Ker Sec A j G' = countedCost Ker Sec A j G := by
  rw [← φ.toEquiv_smul, countedCost_smul]

/-- The worst case of the counted work of the branch: `f (A + 4) j n`. -/
theorem branchCost_le_f (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (X : Graph n) :
    branchCost Ker Sec A j X ≤ f (A + 4) j n := by
  by_cases h : Ker.accepts X
  · rw [branchCost_of_accepts Ker Sec A j h]
    exact (f_mono A j (Ker.ambig_le X)).trans (f_mono_A j n (by omega))
  · rw [branchCost_of_not_accepts Ker Sec A j h]
    exact Sec.count_le_f A hj X

/-- `linear lem::exact`, the worst case of the counted cost, for every graph:
`n + m + 1 + f (A + 4) j n ≤ (n + 2)² f (A + 4) j n ≤ f (A + 6) j n = 2 ^ ((A + 6) b ^ j)`. -/
theorem countedCost_le_f (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (G : Graph n) :
    countedCost Ker Sec A j G ≤ f (A + 6) j n := by
  have h1 := branchCost_le_f Ker Sec A hj (work G)
  have h2 := edgeCount_le_sq G
  have h3 := one_le_f (A + 4) j n
  calc countedCost Ker Sec A j G ≤ n + n * n + 1 + f (A + 4) j n := by
        unfold countedCost
        omega
    _ ≤ (n + 2) ^ 2 * f (A + 4) j n := by nlinarith
    _ ≤ f (A + 4 + 2) j n := add_two_pow_mul_f_le (A + 4) 2 n hj
end GraphLinear.Linear
