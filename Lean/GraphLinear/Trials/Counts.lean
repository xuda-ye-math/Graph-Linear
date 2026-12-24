import GraphLinear.Trials.Basic

/-!
# Counts of trials and of events

`occur K A x` is the number of the events `A k`, `k ∈ K`, that occur at the outcome `x`;
`count s x` is the number of successes among the trials of `s`, the number of the success
events that occur (`occur_coord`); `signedCount ε s x` is the signed number of successes, trial
`i` counting `ε i`. `Lipschitz c g` says that changing trial `i` changes `g` by at most `c i`
(`model lem::differences`).
-/

namespace GraphLinear

open Finset

namespace Trials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The number of the events `A k`, `k ∈ K`, that occur. -/
noncomputable def occur {κ : Type*} (K : Finset κ) (A : κ → Set (ι → Bool)) (x : ι → Bool) :
    ℕ := #(K.filter fun k => x ∈ A k)

/-- The number of successes among the trials of `s`. -/
def count (s : Finset ι) (x : ι → Bool) : ℕ := #(s.filter fun i => x i = true)

omit [Fintype ι] [DecidableEq ι] in
/-- The success of trial `i` depends only on trial `i`. -/
theorem coord_detBy (s : Finset ι) :
    ∀ i ∈ s, DetBy ({i} : Set ι) (· ∈ ({x | x i = true} : Set (ι → Bool))) := by
  intro i _ x y hxy
  show (x i = true) = (y i = true)
  rw [hxy i (Set.mem_singleton i)]

omit [Fintype ι] [DecidableEq ι] in
/-- The number of successes is the number of the success events that occur. -/
theorem occur_coord (s : Finset ι) (x : ι → Bool) :
    occur s (fun i => {x : ι → Bool | x i = true}) x = count s x := by
  unfold occur count
  congr 1
  ext i
  simp only [Finset.mem_filter, Set.mem_ofPred_eq]

/-- The signed number of successes among the trials of `s`. -/
def signedCount (ε : ι → ℤ) (s : Finset ι) (x : ι → Bool) : ℤ := ∑ i ∈ s, if x i then ε i else 0

omit [Fintype ι] [DecidableEq ι] in
theorem signedCount_detBy (ε : ι → ℤ) (s : Finset ι) : DetBy (↑s) (signedCount ε s) := by
  intro x y h
  unfold signedCount
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_coe.2 hi)]

/-- Changing trial `i` changes `g` by at most `c i`. -/
def Lipschitz (c : ι → ℝ) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ (x : ι → Bool) (i : ι), |g (Function.update x i true) - g (Function.update x i false)| ≤ c i

end Trials

end GraphLinear
