import GraphLinear.Random.Negligible
import GraphLinear.Random.Ranges

/-!
# Negligible bounds on a union of parameter ranges

A family that is negligible on two parameter ranges is negligible on their union (with the
smaller rate and the larger threshold). In particular a family negligible on the small range and
on the middle range of `pairing def::range` is negligible on the whole sparse range.
-/

namespace GraphLinear.Negligible

open Real Scales

variable {P : Type*} {j : ℕ} {q : ℕ → P → ℝ}

/-- Negligibility on a union of two ranges. -/
theorem or {R₁ R₂ : ℕ → P → Prop} (h₁ : Negligible j R₁ q) (h₂ : Negligible j R₂ q) :
    Negligible j (fun n p => R₁ n p ∨ R₂ n p) q := by
  obtain ⟨c₁, hc₁, N₁, h₁⟩ := h₁
  obtain ⟨c₂, hc₂, N₂, h₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, fun n hn p hp => ?_⟩
  have hb : (0 : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by positivity
  rcases hp with hp | hp
  · refine (h₁ n (le_of_max_le_left hn) p hp).trans (exp_le_exp.mpr ?_)
    nlinarith [min_le_left c₁ c₂]
  · refine (h₂ n (le_of_max_le_right hn) p hp).trans (exp_le_exp.mpr ?_)
    nlinarith [min_le_right c₁ c₂]

/-- A family of bounds negligible on the small range and on the middle range is negligible on
the sparse range. -/
theorem sparseRange_of {D : ℝ} {q : ℕ → ℝ → ℝ} (hs : Negligible j (fun n p => SmallRange n p) q)
    (hm : Negligible j (Middle D) q) : Negligible j (SparseRange D) q :=
  (hs.or hm).mono_range fun _ _ hp => hp.small_or_middle

end GraphLinear.Negligible
