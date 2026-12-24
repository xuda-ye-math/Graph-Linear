import GraphLinear.Transfer.RowsBounds

/-!
# The rows of a good choice satisfy the hypotheses on rows (`anchors prop::transfer`)

For `D ≥ d' + a`, a law of the range and `n ≥ 16 / η + 2`, the rows of a good choice with any
outside `x` are valid with the conditional failure rate `10^(-8) = 1 - unionRate` and the
collision bound `3 (d'/n)^12` (`rows_valid`, steps X5 and X7): the rows are disjoint, the
requirement and the goodness of a row are events of the row and a collision is an event of the
two rows (`RowsDet`); each prescribed parity has probability at least `1/3`, a row has fewer
than twelve ones with probability at most `e^(-62) ≤ 10^(-8) / 3`, and given every other bit a
good colliding row has probability at most `(d'/n)^12` (`RowsBounds`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real
open Anchors (Bits)

variable {n : ℕ}

/-- **Steps X5 and X7 (the estimates for one row)**: for a good choice and `n ≥ 16 / η + 2` the
rows satisfy the hypotheses of the independent rows with the conditional failure rate `10^(-8)`
and the collision bound `3 (d'/n)^12`: each prescribed parity has probability at least `1/3`, a
row has fewer than twelve ones with probability at most `e^(-62)`, and a prescribed pattern with
at least twelve ones has probability at most `(d'/n)^12`. -/
theorem rows_valid {D : ℝ} (hD : (dMark : ℝ) + aMark ≤ D) {pe : Sym2 (Fin n) → ℝ}
    (hpe : HetRange D n pe) (hn : 16 * Naming.etaInv + 2 ≤ n) (c : Choice n)
    (hc : c ∈ Good (kMask n)) (x : Bits n) :
    (c.rows (kMask n) x).Valid (rates pe) (1 - unionRate) (3 * alpha n ^ 12) := by
  obtain ⟨hθ, -, hα0, hα1, -, -⟩ := rates_spec hD hpe (by omega)
  have hn0 : 0 < n := by omega
  have hmean := RowsBounds.alpha_mul_card_lset_ge hc hn0
  have hok : ∀ v ∈ Residual.rest c.inp,
      1 / 3 ≤ Trials.prob (rates pe) ((c.rows (kMask n) x).ok v) := by
    intro v hv
    exact RowsBounds.prob_ok_ge hc pe x hv (by linarith)
      (RowsBounds.bias_le hα1 (by linarith [hmean v]))
  refine ⟨RowsDet.disjoint_rows c (kMask n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the requirement is an event of the row
    intro v hv y₁ y₂ h
    have e1 := RowsDet.mem_okSet_patch c (kMask n) x hv (RowsBounds.par_lt_two hc v) y₁
    have e2 := RowsDet.mem_okSet_patch c (kMask n) x hv (RowsBounds.par_lt_two hc v) y₂
    have e3 : count (c.rowBits (kMask n) v) y₁ = count (c.rowBits (kMask n) v) y₂ :=
      Anchors.count_detBy (Finset.Subset.refl _) y₁ y₂ h
    apply propext
    show patch (c.allRows (kMask n)) x y₁ ∈ c.okSet v ↔
      patch (c.allRows (kMask n)) x y₂ ∈ c.okSet v
    rw [e1, e2, e3]
  · -- goodness is an event of the row
    intro v hv y₁ y₂ h
    apply propext
    show 12 ≤ count (c.rowBits (kMask n) v) (patch (c.allRows (kMask n)) x y₁) ↔
      12 ≤ count (c.rowBits (kMask n) v) (patch (c.allRows (kMask n)) x y₂)
    have e3 : count (c.rowBits (kMask n) v) y₁ = count (c.rowBits (kMask n) v) y₂ :=
      Anchors.count_detBy (Finset.Subset.refl _) y₁ y₂ h
    rw [RowsDet.count_patch (RowsDet.rowBits_subset c _ hv),
      RowsDet.count_patch (RowsDet.rowBits_subset c _ hv), e3]
  · -- a collision is an event of the two rows
    intro v hv w hw y₁ y₂ h
    apply propext
    show patch (c.allRows (kMask n)) x y₁ ∈ c.collEv (kMask n) v w ↔
      patch (c.allRows (kMask n)) x y₂ ∈ c.collEv (kMask n) v w
    have hv' := RowsDet.adj_patch_congr c (k := kMask n) x hv (y₁ := y₁) (y₂ := y₂)
      fun z hz => h z (Set.mem_union_left _ (Finset.mem_coe.2 hz))
    have hw' := RowsDet.adj_patch_congr c (k := kMask n) x hw (y₁ := y₁) (y₂ := y₂)
      fun z hz => h z (Set.mem_union_right _ (Finset.mem_coe.2 hz))
    simp only [Choice.collEv, Set.mem_ofPred_eq, hv', hw']
  · -- each requirement has positive probability
    intro v hv
    exact lt_of_lt_of_le (by norm_num) (hok v hv)
  · -- a bad row given its requirement
    intro v hv
    have h1 := RowsBounds.prob_bad_le (k := kMask n) (c := c) pe hθ x hv
      (by linarith [hmean v])
    have h4 : 0 ≤ 1 - unionRate := by
      unfold unionRate
      norm_num
    calc Trials.prob (rates pe) ((c.rows (kMask n) x).ok v \ (c.rows (kMask n) x).good v)
        ≤ Real.exp (-62) := h1
      _ ≤ (1 - unionRate) * (1 / 3) := RowsBounds.exp_neg_62_le
      _ ≤ (1 - unionRate) * Trials.prob (rates pe) ((c.rows (kMask n) x).ok v) :=
        mul_le_mul_of_nonneg_left (hok v hv) h4
  · -- a good colliding row
    intro v hv w hw hvw x'
    have h1 := RowsBounds.condExpect_coll_le (k := kMask n) (c := c) pe hθ hα0
      (by linarith) x hv hw hvw x'
    have hα12 : 0 ≤ 3 * alpha n ^ 12 := by positivity
    calc condExpect (rates pe) (c.rowBits (kMask n) v)
          (((c.rows (kMask n) x).ok v ∩ (c.rows (kMask n) x).good v ∩
            (c.rows (kMask n) x).coll v w).indicator 1) x'
        ≤ alpha n ^ 12 := h1
      _ = 3 * alpha n ^ 12 * (1 / 3) := by ring
      _ ≤ 3 * alpha n ^ 12 * Trials.prob (rates pe) ((c.rows (kMask n) x).ok v) :=
        mul_le_mul_of_nonneg_left (hok v hv) hα12

end Transfer

end GraphLinear
