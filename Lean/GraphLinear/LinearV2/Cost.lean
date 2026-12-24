import GraphLinear.LinearV2.Flow

/-!
# The counted cost of the new algorithm

A pure function of the graph that bounds the running time up to a constant factor: `n + m + 1`
for reading, the two counting rounds, the orientation, the kernel procedure up to its local call
and the output; when the shortcut fails, the local call `f A j u` on the `u` ambiguous kernel
vertices if the kernel procedure accepts the working graph, the counted cost of the second
procedure otherwise. It is an isomorphism invariant (`countedCost_iso`), monotone in the
constant `A` of the canonization bound (`countedCost_mono`), and at most
`f (A + slack + 2) j n` on every graph (`countedCost_le_f`, the worst case of `lem::exact`).
-/

namespace GraphLinear.LinearV2

open Scales GraphLinear.Random Input
open Linear (KernelSide Flips work)

variable {n : ℕ} (Ker : KernelSide) (Sec : SecondSide)

open scoped Classical in
/-- The counted work of the branch on the working graph `X`: the local call on `u = |Q|` points
if the kernel procedure accepts, the counted cost of the second procedure otherwise. -/
noncomputable def branchCost (A j : ℕ) (X : Graph n) : ℕ :=
  if Ker.accepts X then f A j (Ker.ambig X) else Sec.count A j X

open scoped Classical in
/-- **The counted cost** of the new algorithm on `G`, for the constants `A`, `j` of the
canonization bound: `n + m + 1` for reading, the two counting rounds, the orientation, the
kernel procedure up to its local call and the output; and, when the shortcut fails, the counted
work of the branch on the working graph. It is a pure function of the graph and uses no edge
probability. -/
noncomputable def countedCost (A j : ℕ) (G : Graph n) : ℕ :=
  n + edgeCount G + 1 + if Shortcut G then 0 else branchCost Ker Sec A j (work G)

/-- The counted cost contains the linear part `n + m + 1`. -/
theorem le_countedCost (A j : ℕ) (G : Graph n) :
    n + edgeCount G + 1 ≤ countedCost Ker Sec A j G :=
  Nat.le_add_right _ _

/-- `linear lem::exact`, step 1: when the shortcut succeeds the counted cost is `n + m + 1`. -/
theorem countedCost_of_shortcut (A j : ℕ) {G : Graph n} (h : Shortcut G) :
    countedCost Ker Sec A j G = n + edgeCount G + 1 := by
  simp [countedCost, h]

/-- The counted cost when the shortcut fails. -/
theorem countedCost_of_not_shortcut (A j : ℕ) {G : Graph n} (h : ¬ Shortcut G) :
    countedCost Ker Sec A j G = n + edgeCount G + 1 + branchCost Ker Sec A j (work G) := by
  simp [countedCost, h]

/-- The counted work when the kernel procedure accepts: the local call on `u` points. -/
theorem branchCost_of_accepts (A j : ℕ) {X : Graph n} (h : Ker.accepts X) :
    branchCost Ker Sec A j X = f A j (Ker.ambig X) := by
  simp [branchCost, h]

/-- The counted work when the kernel procedure declines: the counted cost of the second
procedure. -/
theorem branchCost_of_not_accepts (A j : ℕ) {X : Graph n} (h : ¬ Ker.accepts X) :
    branchCost Ker Sec A j X = Sec.count A j X := by
  simp [branchCost, h]

/-- On the last branch the counted cost covers the call on the whole working graph. -/
theorem le_countedCost_of_whole (A j : ℕ) {G : Graph n} (h : branch Ker Sec G = .whole) :
    n + edgeCount G + 1 + (n + edgeCount (work G) + f A j n) ≤ countedCost Ker Sec A j G := by
  obtain ⟨h1, h2, h3⟩ := (branch_eq_whole_iff Ker Sec G).1 h
  rw [countedCost_of_not_shortcut Ker Sec A j h1, branchCost_of_not_accepts Ker Sec A j h2]
  exact Nat.add_le_add_left (Sec.le_count_of_fails A j _ h3) _

/-- The counted work of the branch is an isomorphism invariant. -/
theorem branchCost_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (X : Graph n) :
    branchCost Ker Sec A j (σ • X) = branchCost Ker Sec A j X := by
  by_cases h : Ker.accepts X
  · rw [branchCost_of_accepts Ker Sec A j h,
      branchCost_of_accepts Ker Sec A j ((Linear.accepts_smul Ker σ X).2 h),
      Ker.ambig_iso (smulIso σ X)]
  · rw [branchCost_of_not_accepts Ker Sec A j h,
      branchCost_of_not_accepts Ker Sec A j fun h' => h ((Linear.accepts_smul Ker σ X).1 h'),
      Sec.count_iso A j (smulIso σ X)]

/-- The counted cost is invariant under relabelling. -/
theorem countedCost_smul (A j : ℕ) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    countedCost Ker Sec A j (σ • G) = countedCost Ker Sec A j G := by
  have hs := shortcut_smul σ G
  unfold countedCost
  rw [Linear.edgeCount_smul, Linear.work_smul, branchCost_smul]
  by_cases h : Shortcut G
  · simp only [h, hs.2 h, ↓reduceIte]
  · simp only [h, mt hs.1 h, ↓reduceIte]

/-- The counted cost is an isomorphism invariant: it bounds the work on every numbering of the
graph. -/
theorem countedCost_iso (A j : ℕ) {G G' : Graph n} (φ : G ≃g G') :
    countedCost Ker Sec A j G' = countedCost Ker Sec A j G := by
  rw [← φ.toEquiv_smul, countedCost_smul]

/-- The counted work of the branch is monotone in the constant of the canonization bound. -/
theorem branchCost_mono {A A' : ℕ} (j : ℕ) (h : A ≤ A') (X : Graph n) :
    branchCost Ker Sec A j X ≤ branchCost Ker Sec A' j X := by
  by_cases ha : Ker.accepts X
  · rw [branchCost_of_accepts Ker Sec A j ha, branchCost_of_accepts Ker Sec A' j ha]
    exact f_mono_A j _ h
  · rw [branchCost_of_not_accepts Ker Sec A j ha, branchCost_of_not_accepts Ker Sec A' j ha]
    exact Sec.count_mono j h X

/-- The counted cost is monotone in the constant of the canonization bound. -/
theorem countedCost_mono {A A' : ℕ} (j : ℕ) (h : A ≤ A') (G : Graph n) :
    countedCost Ker Sec A j G ≤ countedCost Ker Sec A' j G := by
  unfold countedCost
  split_ifs
  · exact le_rfl
  · exact Nat.add_le_add_left (branchCost_mono Ker Sec j h (work G)) _

/-- The worst case of the counted work of the branch: `f (A + slack) j n`. -/
theorem branchCost_le_f (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (X : Graph n) :
    branchCost Ker Sec A j X ≤ f (A + Sec.slack) j n := by
  by_cases h : Ker.accepts X
  · rw [branchCost_of_accepts Ker Sec A j h]
    exact (f_mono A j (Ker.ambig_le X)).trans (f_mono_A j n (by omega))
  · rw [branchCost_of_not_accepts Ker Sec A j h]
    exact Sec.count_le_f A hj X

/-- `linear lem::exact`, the worst case of the counted cost, for every graph:
`n + m + 1 + f (A + slack) j n ≤ (n + 2)² f (A + slack) j n ≤ f (A + slack + 2) j n`. -/
theorem countedCost_le_f (A : ℕ) {j : ℕ} (hj : 1 ≤ j) (G : Graph n) :
    countedCost Ker Sec A j G ≤ f (A + Sec.slack + 2) j n := by
  have h1 := branchCost_le_f Ker Sec A hj (work G)
  have h2 := edgeCount_le_sq G
  have h3 := one_le_f (A + Sec.slack) j n
  calc countedCost Ker Sec A j G ≤ n + n * n + 1 + f (A + Sec.slack) j n := by
        unfold countedCost
        split_ifs <;> omega
    _ ≤ (n + 2) ^ 2 * f (A + Sec.slack) j n := by nlinarith
    _ ≤ f (A + Sec.slack + 2) j n := add_two_pow_mul_f_le (A + Sec.slack) 2 n hj

end GraphLinear.LinearV2
