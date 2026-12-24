import GraphLinear.DriverV2.Contracts
import GraphLinear.LinearV2.Second

/-!
# The recorded data of the new second procedure

The driver uses the recorded data of the second procedure only through an abstract predicate
`Log` that depends on the block of the procedure (`LogCongr`). For the new second procedure the
data compared on a second graph are `Phases.dataOf Phases.sidesRule X` (`components
def::phases`, the check list of `linear def::algorithm`: the flag of the naming, the order and
the edge count of `J`, before each phase the active order and the number of ones, the histogram
of the component orders before the component calls).

`dataWords` writes them as words: the histogram of each phase is the sorted list of the
component orders, of length at most the active order `u_i`, so that a phase records no more
words than its work `2 ^ i (u_i + h_i)` (`Phases.phaseWork`) pays for. `secondLog` is the log
with the flag of the naming in `v + 4` and these words in the array `d + 7`; it depends on the
block only (`logCongr_secondLog`). `secondCmp_cond` is the rejection condition of the comparison
mode: different words refute isomorphism, and equal words give the same outcome of the naming.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Scales
open scoped Classical

variable {n : ℕ}

/-- The words of the compared data of the second procedure: `0` on a declined naming;
otherwise `1`, the order and the edge count of `J`, and for every phase `i < b n` the pair
`(u_i, h_i)`, the number of components of `E_i` on the active set and their orders in
increasing order. -/
noncomputable def dataWords (n : ℕ) : Option Phases.RunData → List ℕ
  | none => [0]
  | some d => 1 :: d.size.1 :: d.size.2 :: (List.range (b n)).flatMap fun i =>
      (d.act i).1 :: (d.act i).2 :: Multiset.card (d.hist i) :: (d.hist i).sort (· ≤ ·)

/-- **The log of the new second procedure** in the block `v`, `d`: the flag of the naming in
`v + 4` and the words of the compared data in `d + 7`. -/
noncomputable def secondLog : Driver.LogPred := fun _ v d n X σ =>
  σ.var (v + 4) = (if LinearV2.secondSide.fails X then 0 else 1) ∧
    σ.arr (d + 7) = dataWords n (Phases.dataOf Phases.sidesRule X)

/-- The log of the new second procedure depends only on its block. -/
theorem logCongr_secondLog : LogCongr secondLog := by
  intro w v d n X σ τ h hv ha
  exact ⟨(hv (v + 4) (by omega) (by omega)).trans h.1,
    (ha (d + 7) (by omega) (by omega)).trans h.2⟩

/-- The words of the data of a declined naming start with `0`, those of a successful one with
`1`. -/
theorem dataWords_eq_zero_iff {d : Option Phases.RunData} :
    (dataWords n d).head? = some 0 ↔ d = none := by
  cases d <;> simp [dataWords]

/-- **The rejection condition of the comparison mode for the new second procedure**: the words
of the compared data differ. It refutes isomorphism (`Phases.not_iso_of_dataOf_ne`), and when it
does not hold the naming declines on both graphs or on neither. -/
theorem secondCmp_cond (X Y : Graph n) :
    (dataWords n (Phases.dataOf Phases.sidesRule X) ≠
        dataWords n (Phases.dataOf Phases.sidesRule Y) → ¬ Nonempty (X ≃g Y)) ∧
      (¬ dataWords n (Phases.dataOf Phases.sidesRule X) ≠
          dataWords n (Phases.dataOf Phases.sidesRule Y) →
        (LinearV2.secondSide.fails Y ↔ LinearV2.secondSide.fails X)) := by
  refine ⟨fun h => Phases.not_iso_of_dataOf_ne _ fun h' => h (by rw [h']), fun h => ?_⟩
  have h' := not_not.1 h
  have e : ∀ Z : Graph n, LinearV2.secondSide.fails Z ↔
      (dataWords n (Phases.dataOf Phases.sidesRule Z)).head? = some 0 := fun Z => by
    rw [dataWords_eq_zero_iff, Phases.dataOf_eq_none_iff]
    rfl
  rw [e, e, h']

end GraphLinear.DriverV2
