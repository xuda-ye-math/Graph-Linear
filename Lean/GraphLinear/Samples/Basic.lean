import GraphLinear.Trials.Basic

/-!
# One sample of marks

`anchors def::marks`. A sample is a random set of vertices of `[n]` given by its membership
bits: every vertex is in the sample independently with probability `markRate = 99/100`. A
sample is a function `Fin n → Bool`, so every tool for independent trials applies with
`ι = Fin n` (`sampleProb = Trials.prob` at the rate `99/100`); `sampleSet` gives the set.
-/

namespace GraphLinear

open Finset

namespace Samples

open Random Real

variable {n : ℕ}

/-- The probability of a mark, `99/100` (`anchors def::marks`). -/
noncomputable def markRate : ℝ := 99 / 100

theorem isRates_markRate {ι : Type*} : Trials.IsRates (fun _ : ι => markRate) := fun _ => by
  unfold markRate
  constructor <;> norm_num

/-- One sample: a random set of vertices, given by its membership bits. -/
abbrev Sample (n : ℕ) := Fin n → Bool

/-- The set of the vertices of a sample. -/
def sampleSet (M : Sample n) : Finset (Fin n) := univ.filter fun v => M v = true

@[simp] theorem mem_sampleSet (M : Sample n) (v : Fin n) : v ∈ sampleSet M ↔ M v = true := by
  simp [sampleSet]

/-- The probability of a set of samples: the membership trials are independent with
probability `99/100`. -/
noncomputable def sampleProb (S : Set (Sample n)) : ℝ := Trials.prob (fun _ => markRate) S

/-- The expectation of a function of one sample. -/
noncomputable def sampleExpect (g : Sample n → ℝ) : ℝ := Trials.expect (fun _ => markRate) g

theorem sampleProb_nonneg (S : Set (Sample n)) : 0 ≤ sampleProb S :=
  Trials.prob_nonneg isRates_markRate S

theorem sampleProb_le_one (S : Set (Sample n)) : sampleProb S ≤ 1 :=
  Trials.prob_le_one isRates_markRate S

theorem sampleProb_mono {S T : Set (Sample n)} (h : S ⊆ T) : sampleProb S ≤ sampleProb T :=
  Trials.prob_mono isRates_markRate h

theorem sampleProb_union_le (S T : Set (Sample n)) :
    sampleProb (S ∪ T) ≤ sampleProb S + sampleProb T :=
  Trials.prob_union_le isRates_markRate S T

theorem sampleProb_biUnion_le {κ : Type*} (s : Finset κ) (S : κ → Set (Sample n)) :
    sampleProb (⋃ k ∈ s, S k) ≤ ∑ k ∈ s, sampleProb (S k) :=
  Trials.prob_biUnion_le isRates_markRate s S

/-- A vertex is in the sample with probability `99/100`. -/
theorem sampleProb_mem (v : Fin n) : sampleProb {M : Sample n | M v = true} = 99 / 100 :=
  Trials.prob_coord (fun _ => markRate) v

end Samples

end GraphLinear
