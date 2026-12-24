import GraphLinear.Probability.BoundsIndep

/-!
# The range of the second main theorem and the class of laws

The probability statements of the second procedure are stated with the finite sums `hetProb`
for real edge probabilities, uniformly over the range
`{(p_e) : D / n ≤ p_e ≤ 1 - D / n for all pairs e}` (`HetRange`; the trusted `Bounds.InRange`
is its form for probabilities in `unitInterval`). `Negligible` takes a parameter type that does
not depend on `n`; the parameter is therefore a family `EdgeProbs` with one assignment for every
order. The constant `D` is real; where a statement needs `n ≥ 2 D` (so that `D / n ≤ 1 / 2`) it
follows from the range as soon as `n ≥ 2` (`HetRange.two_mul_le`).
-/

namespace GraphLinear

open Finset

namespace Random

open scoped unitInterval

variable {n : ℕ}

/-- The range for real edge probabilities: `D / n ≤ p_e ≤ 1 - D / n` for every pair of
distinct vertices. -/
def HetRange (D : ℝ) (n : ℕ) (pe : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ e, ¬ e.IsDiag → D / n ≤ pe e ∧ pe e ≤ 1 - D / n

/-- The trusted range `Bounds.InRange` is `HetRange` for the real values. -/
theorem inRange_iff_hetRange {D : ℝ} {pe : Sym2 (Fin n) → I} :
    Bounds.InRange D n pe ↔ HetRange D n (fun e => (pe e : ℝ)) := Iff.rfl

theorem HetRange.isProbs {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : 0 ≤ D) :
    IsProbs pe := fun e he => by
  have hDn : 0 ≤ D / n := div_nonneg hD (Nat.cast_nonneg n)
  exact ⟨hDn.trans (h e he).1, (h e he).2.trans (by linarith)⟩

/-- The range is closed under `p_e ↦ 1 - p_e`: the law of the complement is in the class
(`linear prop::excess` step 1c). -/
theorem HetRange.compl {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) :
    HetRange D n (fun e => 1 - pe e) := fun e he =>
  ⟨by linarith [(h e he).2], by linarith [(h e he).1]⟩

theorem HetRange.mono {D D' : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe) (hD : D' ≤ D) :
    HetRange D' n pe := fun e he => by
  have hDn : D' / n ≤ D / n := div_le_div_of_nonneg_right hD (Nat.cast_nonneg n)
  exact ⟨hDn.trans (h e he).1, (h e he).2.trans (by linarith)⟩

/-- The range is empty unless `n ≥ 2 D`: from `n = 2` on, a law of the range has
`2 D ≤ n`. -/
theorem HetRange.two_mul_le {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hn : 2 ≤ n) : 2 * D ≤ n := by
  have he : ¬ (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin n)).IsDiag := by
    simp [Fin.ext_iff]
  have h1 := h _ he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : D / n ≤ 1 - D / n := h1.1.trans h1.2
  have h3 : D / n * n = D := div_mul_cancel₀ D hn0.ne'
  nlinarith

/-- Every probability of the range is in `[θ, 1 - θ]` for `θ ≤ D / n`: the hypothesis of the
transfer `FlipSteps.hetProb_le_of_flipProb_le` from the flip laws (`Random/Flips.lean`). -/
theorem HetRange.flip {D θ : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hθ : θ ≤ D / n) : ∀ e, ¬ e.IsDiag → θ ≤ pe e ∧ pe e ≤ 1 - θ := fun e he =>
  ⟨hθ.trans (h e he).1, (h e he).2.trans (by linarith)⟩

/-- In the range every pair has variance `p_e (1 - p_e) ≥ D / (2 n)` once `2 D ≤ n`. -/
theorem HetRange.variance_ge {D : ℝ} {pe : Sym2 (Fin n) → ℝ} (h : HetRange D n pe)
    (hD : 0 ≤ D) (hn : 1 ≤ n) (h2 : 2 * D ≤ n) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    D / (2 * n) ≤ pe e * (1 - pe e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha0 : 0 ≤ D / n := div_nonneg hD hn0.le
  have ha1 : D / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  have h1 := h e he
  have e1 : D / (2 * n) = D / n / 2 := by
    field_simp
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)]

/-- The transfer from the flip laws for a law of the range: a bound uniform over the
templates at the flip rate `θ ≤ D / n`, `θ < 1 / 2`, holds for every law of the range. -/
theorem HetRange.hetProb_le_of_flipProb_le {D θ ε : ℝ} {pe : Sym2 (Fin n) → ℝ}
    (h : HetRange D n pe) (hθ : θ ≤ D / n) (h1 : θ < 1 / 2) (S : Set (Graph n))
    (hS : ∀ T : Graph n, flipProb T θ S ≤ ε) : hetProb pe S ≤ ε :=
  flipSteps.hetProb_le_of_flipProb_le h1 pe (h.flip hθ) S hS

/-- One assignment of edge probabilities for every order: the parameter of the negligible
families over laws with independent edges. -/
abbrev EdgeProbs := ∀ n : ℕ, Sym2 (Fin n) → ℝ

/-- The second class of laws of `linear prop::excess`, as a range for `Negligible`. -/
def IndepRange (D : ℝ) (n : ℕ) (pe : EdgeProbs) : Prop := HetRange D n (pe n)

/-- The family that is `pe` at the order `n`. -/
noncomputable def EdgeProbs.single (n : ℕ) (pe : Sym2 (Fin n) → ℝ) : EdgeProbs :=
  fun m => if h : m = n then h ▸ pe else fun _ => 0

@[simp] theorem EdgeProbs.single_self (n : ℕ) (pe : Sym2 (Fin n) → ℝ) :
    EdgeProbs.single n pe n = pe := by
  simp [EdgeProbs.single]

end Random

/-- A negligible family may be reparametrized. -/
theorem Negligible.comap {P Q : Type*} {j : ℕ} {R : ℕ → P → Prop} {q : ℕ → P → ℝ}
    (h : Negligible j R q) (g : Q → P) :
    Negligible j (fun n x => R n (g x)) (fun n x => q n (g x)) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, N₀, fun n hn x hx => hN n hn (g x) hx⟩

namespace Random

open scoped unitInterval ENNReal
open MeasureTheory

variable {n : ℕ}

/-- A negligible family over `EdgeProbs` in the explicit form
"there are `c > 0` and `N₀` such that for all `n ≥ N₀` and all `(p_e)` in the range". -/
theorem forall_het_of_negligible {j : ℕ} {D : ℝ} {S : ∀ n : ℕ, Set (Graph n)}
    (h : Negligible j (IndepRange D) fun n pe => hetProb (pe n) (S n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
      hetProb pe (S n) ≤ Real.exp (-c * (Scales.b n : ℝ) ^ (j + 2)) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  refine ⟨c, hc, N₀, fun n hn pe hpe => ?_⟩
  have := hN n hn (EdgeProbs.single n pe) (by simpa [IndepRange] using hpe)
  simpa using this

/-- The converse: the explicit form gives a negligible family. -/
theorem negligible_of_forall_het {j : ℕ} {D : ℝ} {S : ∀ n : ℕ, Set (Graph n)}
    (h : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → ℝ, HetRange D n pe →
      hetProb pe (S n) ≤ Real.exp (-c * (Scales.b n : ℝ) ^ (j + 2))) :
    Negligible j (IndepRange D) fun n pe => hetProb (pe n) (S n) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, N₀, fun n hn pe hpe => hN n hn (pe n) hpe⟩

/-- The class is closed under complements: a negligible event of the class is negligible for
the complement graph (`linear prop::excess` step 1c: the second procedure is run on `G` or on
its complement). -/
theorem negligible_compl_het {j : ℕ} {D : ℝ} {S : ∀ n : ℕ, Set (Graph n)}
    (h : Negligible j (IndepRange D) fun n pe => hetProb (pe n) (S n)) :
    Negligible j (IndepRange D) fun n pe => hetProb (pe n) {G | Gᶜ ∈ S n} := by
  have h' := Negligible.comap h (fun (pe : EdgeProbs) => (fun n e => 1 - pe n e : EdgeProbs))
  refine (h'.mono_range fun n pe hpe => HetRange.compl hpe).mono 0 fun n _ pe _ => ?_
  rw [hetProb_compl_preimage]

/-- The middle range of `G(n, p)` is inside the class: a negligible event of the class is
negligible for `G(n, p)` on `D / n ≤ p ≤ 1 - D / n` (`linear prop::excess` step 2). -/
theorem gnp_mid_of_indep {j : ℕ} {D : ℝ} {S : ∀ n : ℕ, Set (Graph n)}
    (h : Negligible j (IndepRange D) fun n pe => hetProb (pe n) (S n)) :
    Negligible j (fun n (p : ℝ) => D / n ≤ p ∧ p ≤ 1 - D / n) fun n p => prob n p (S n) := by
  have h' := Negligible.comap h (fun (p : ℝ) => (fun n _ => p : EdgeProbs))
  refine h'.mono_range (fun n p hp e _ => hp) |>.mono 0 fun n _ p _ => ?_
  rw [hetProb_const]

/-- The measure form: a negligible family of the class bounds `indep n pe` uniformly over the
trusted range `Bounds.InRange`. -/
theorem indep_le_of_negligible {j : ℕ} {D : ℝ} {S : ∀ n : ℕ, Set (Graph n)}
    (h : Negligible j (IndepRange D) fun n pe => hetProb (pe n) (S n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ pe : Sym2 (Fin n) → I, Bounds.InRange D n pe →
      indep n pe (S n) ≤ ENNReal.ofReal (Real.exp (-c * (Scales.b n : ℝ) ^ (j + 2))) := by
  obtain ⟨c, hc, N₀, hN⟩ := forall_het_of_negligible h
  refine ⟨c, hc, N₀, fun n hn pe hpe => ?_⟩
  rw [indep_apply]
  exact ENNReal.ofReal_le_ofReal (hN n hn _ hpe)

/-- The second class of laws as a set of measures. -/
def indepClass (D : ℝ) (n : ℕ) : Set (Measure (Graph n)) :=
  {ν | ∃ pe : Sym2 (Fin n) → I, Bounds.InRange D n pe ∧ ν = indep n pe}

theorem indep_mem_indepClass {D : ℝ} {pe : Sym2 (Fin n) → I} (h : Bounds.InRange D n pe) :
    indep n pe ∈ indepClass D n := ⟨pe, h, rfl⟩

/-- `G(n, p)` with `D / n ≤ p ≤ 1 - D / n` is in the class. -/
theorem gnp_mem_indepClass {D : ℝ} {p : I} (h0 : D / n ≤ (p : ℝ)) (h1 : (p : ℝ) ≤ 1 - D / n) :
    gnp n p ∈ indepClass D n :=
  ⟨fun _ => p, fun _ _ => ⟨h0, h1⟩, (indep_const n p).symm⟩

/-- `G_F(p)` with `D / n ≤ p ≤ 1 - D / n` is in the class. -/
theorem template_mem_indepClass {D : ℝ} (F : Graph n) {p : I} (h0 : D / n ≤ (p : ℝ))
    (h1 : (p : ℝ) ≤ 1 - D / n) : template n F p ∈ indepClass D n :=
  ⟨templateProbs F p, Bounds.inRange_templateProbs F h0 h1, rfl⟩

/-- The laws of the class are probability measures. -/
theorem isProbabilityMeasure_of_mem_indepClass {D : ℝ} {ν : Measure (Graph n)}
    (h : ν ∈ indepClass D n) : IsProbabilityMeasure ν := by
  obtain ⟨pe, -, rfl⟩ := h
  infer_instance

end Random

end GraphLinear
