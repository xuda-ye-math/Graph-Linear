import GraphLinear.Trials.Cond
import GraphLinear.Trials.Counts
import GraphLinear.Trials.Hoeffding

/-!
# Bounded differences for independent trials

`model lem::differences` (McDiarmid's inequality) for independent Boolean trials with
individual rates. `Z = g x` is a function of the trials; changing trial `i` changes it by at
most `c i` (`Lipschitz c g`). Then `Pr(Z > E Z + t) ≤ exp (-2 t² / ∑ c_i²)` (`differences_sum`).
The proof exposes the trials one at a time: the averages over some trials keep the bounded
differences (`lipschitz_condExpect`), and the exponential moment of `g` minus its average over
`s`, given the other trials, is at most `exp (z² ∑_{i ∈ s} c_i² / 8)` (`condExpect_exp_le`,
from Hoeffding's lemma for two points). With `c i = h` on the `k` trials on which `g` depends
the bound is `exp (-2 t² / (k h²))` (`differences`, `differences_on`).
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `model lem::differences`, step (a): the averages over some trials have the same bounded
differences. -/
theorem lipschitz_condExpect {θ : ι → ℝ} (hθ : IsRates θ) {c : ι → ℝ} {g : (ι → Bool) → ℝ}
    (hg : Lipschitz c g) (s : Finset ι) : Lipschitz c (condExpect θ s g) := by
  intro x i
  have hc : 0 ≤ c i := (abs_nonneg _).trans (hg x i)
  by_cases hi : i ∈ s
  · have hi' : i ∉ ((↑s : Set ι)ᶜ) := fun h => h (Finset.mem_coe.2 hi)
    rw [(detBy_condExpect θ s g).update hi', (detBy_condExpect θ s g).update hi', sub_self,
      abs_zero]
    exact hc
  · have hsplit : ∀ (b : Bool) (z : {j // j ∈ s} → Bool),
        (Cond.split s).symm (z, fun j => Function.update x i b j) =
          Function.update ((Cond.split s).symm (z, fun j => x j)) i b := by
      intro b z
      funext k
      by_cases hk : k ∈ s
      · have hki : k ≠ i := fun e => hi (e ▸ hk)
        rw [Function.update_of_ne hki]
        exact (Cond.split_symm_mem s z _ ⟨k, hk⟩).trans
          (Cond.split_symm_mem s z _ ⟨k, hk⟩).symm
      · rw [Cond.split_symm_not_mem s z _ ⟨k, hk⟩]
        by_cases hki : k = i
        · subst hki
          simp
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]
          exact (Cond.split_symm_not_mem s z (fun j => x j) ⟨k, hk⟩).symm
    have hθs : IsRates (fun j : {j // j ∈ s} => θ j) := fun j => hθ j
    rw [condExpect_eq, condExpect_eq, ← Finset.sum_sub_distrib]
    simp_rw [hsplit, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z, |weight (fun j : {j // j ∈ s} => θ j) z *
          (g (Function.update ((Cond.split s).symm (z, fun j => x j)) i true) -
            g (Function.update ((Cond.split s).symm (z, fun j => x j)) i false))|
        ≤ ∑ z, weight (fun j : {j // j ∈ s} => θ j) z * c i := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (weight_nonneg hθs z)]
          exact mul_le_mul_of_nonneg_left (hg _ i) (weight_nonneg hθs z)
      _ = c i := by rw [← Finset.sum_mul, sum_weight, one_mul]

/-- `model lem::differences`, steps (b) and (d), by induction on the set of exposed trials: given
the trials outside `s`, the exponential moment of `g` minus its average over `s` is at most
`exp (z² ∑_{i ∈ s} c_i² / 8)`. (Induction step: `condExpect_insert`, `condExpect_singleton`,
`condExpect_mul_of_detBy`, `lipschitz_condExpect`, `two_point_mgf_le`.) -/
theorem condExpect_exp_le {θ : ι → ℝ} (hθ : IsRates θ) (c : ι → ℝ) (g : (ι → Bool) → ℝ)
    (hg : Lipschitz c g) (z : ℝ) (s : Finset ι) (x : ι → Bool) :
    condExpect θ s (fun y => exp (z * (g y - condExpect θ s g y))) x ≤
      exp (z ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [condExpect_empty, sub_self, mul_zero, exp_zero, Finset.sum_empty, zero_div,
      le_refl]
  | insert i s hi ih =>
    have hfdet : DetBy (↑s)ᶜ (condExpect θ s g) := detBy_condExpect θ s g
    have hGdet : DetBy (↑(insert i s))ᶜ (condExpect θ (insert i s) g) :=
      detBy_condExpect θ (insert i s) g
    have hGdet' : DetBy (↑s)ᶜ (condExpect θ (insert i s) g) :=
      hGdet.mono (Set.compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_insert i s)))
    set f := condExpect θ s g with hf
    set G := condExpect θ (insert i s) g with hGdef
    set E := exp (z ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) with hE
    have hprod : DetBy (↑s)ᶜ (fun y => exp (z * (f y - G y))) := by
      intro y y' h
      show exp (z * (f y - G y)) = exp (z * (f y' - G y'))
      rw [hfdet y y' h, hGdet' y y' h]
    have step : ∀ y, condExpect θ s (fun y' => exp (z * (g y' - G y'))) y ≤
        exp (z * (f y - G y)) * E := by
      intro y
      have e : (fun y' => exp (z * (g y' - G y'))) =
          fun y' => exp (z * (f y' - G y')) * exp (z * (g y' - f y')) := by
        funext y'
        rw [← exp_add]
        ring_nf
      rw [e, condExpect_mul_of_detBy θ s hprod]
      exact mul_le_mul_of_nonneg_left (ih y) (exp_pos _).le
    have hG1 : G = condExpect θ {i} f := condExpect_insert θ hi g
    have hGu : ∀ b, G (Function.update x i b) = G x :=
      fun b => hGdet.update (by simp) x b
    have hGx : G x = θ i * f (Function.update x i true) +
        (1 - θ i) * f (Function.update x i false) := by
      rw [hG1, condExpect_singleton]
    have h2 := two_point_mgf_le (hθ i).1 (hθ i).2 (lipschitz_condExpect hθ hg s x i) z
    rw [condExpect_insert θ hi (fun y => exp (z * (g y - G y)))]
    refine (condExpect_mono hθ {i} step x).trans ?_
    rw [condExpect_singleton]
    rw [hGu, hGu, hGx, Finset.sum_insert hi]
    have e2 : exp (z ^ 2 * (c i ^ 2 + ∑ j ∈ s, c j ^ 2) / 8) =
        exp (z ^ 2 * c i ^ 2 / 8) * E := by
      rw [hE, ← exp_add]
      ring_nf
    rw [e2]
    have hE0 : 0 < E := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right h2 hE0.le]

/-- `model lem::differences`, the exponential moment:
`E exp (z (Z - E Z)) ≤ exp (z² ∑ c_i² / 8)`. -/
theorem mgf_le {θ : ι → ℝ} (hθ : IsRates θ) (c : ι → ℝ) (g : (ι → Bool) → ℝ)
    (hg : Lipschitz c g) (z : ℝ) :
    expect θ (fun x => exp (z * (g x - expect θ g))) ≤ exp (z ^ 2 * (∑ i, c i ^ 2) / 8) := by
  have h := condExpect_exp_le hθ c g hg z Finset.univ (fun _ => false)
  simp only [condExpect_univ] at h
  exact h

/-- **`model lem::differences`** (McDiarmid) with individual constants:
`Pr(Z > E Z + t) ≤ exp (-2 t² / ∑ c_i²)`. -/
theorem differences_sum {θ : ι → ℝ} (hθ : IsRates θ) (c : ι → ℝ) (g : (ι → Bool) → ℝ)
    (hg : Lipschitz c g) {t : ℝ} (ht : 0 < t) (hc : 0 < ∑ i, c i ^ 2) :
    prob θ {x | expect θ g + t < g x} ≤ exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  set V := ∑ i, c i ^ 2 with hV
  set z := 4 * t / V with hz
  have hz0 : 0 < z := by positivity
  have hsub : {x | expect θ g + t < g x} ⊆ {x | z * t ≤ z * (g x - expect θ g)} := by
    intro x hx
    have hx' : expect θ g + t < g x := hx
    show z * t ≤ z * (g x - expect θ g)
    exact mul_le_mul_of_nonneg_left (by linarith) hz0.le
  refine (prob_mono hθ hsub).trans ?_
  refine (wprob_le_exp_mul_wexpect_exp (weight_nonneg hθ)
    (fun x => z * (g x - expect θ g)) (z * t)).trans ?_
  have hm : wexpect (weight θ) (fun x => exp (z * (g x - expect θ g))) ≤
      exp (z ^ 2 * V / 8) := mgf_le hθ c g hg z
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  rw [hz]
  field_simp
  ring

/-- **`model lem::differences`** in the form of the outline: `g` is a function of the
`|ι| ≥ 1` trials and one change moves it by at most `h`:
`Pr(Z > E Z + t) ≤ exp (-2 t² / (|ι| h²))`. -/
theorem differences [Nonempty ι] {θ : ι → ℝ} (hθ : IsRates θ) (g : (ι → Bool) → ℝ) {h : ℝ}
    (hh : 0 < h)
    (hg : ∀ (x : ι → Bool) (i : ι),
      |g (Function.update x i true) - g (Function.update x i false)| ≤ h)
    {t : ℝ} (ht : 0 < t) :
    prob θ {x | expect θ g + t < g x} ≤ exp (-2 * t ^ 2 / (Fintype.card ι * h ^ 2)) := by
  have hsum : ∑ _i : ι, h ^ 2 = Fintype.card ι * h ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < ∑ _i : ι, h ^ 2 := by
    rw [hsum]
    positivity
  have := differences_sum hθ (fun _ => h) g hg ht hpos
  rwa [hsum] at this

/-- **`model lem::differences`** with the number `k = |s|` of variables as a parameter: `g`
depends only on the trials of `s` and one change of a trial of `s` moves it by at most `h`:
`Pr(Z > E Z + t) ≤ exp (-2 t² / (k h²))`. -/
theorem differences_on {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (hs : s.Nonempty)
    (g : (ι → Bool) → ℝ) (hdet : DetBy (↑s) g) {h : ℝ} (hh : 0 < h)
    (hg : ∀ (x : ι → Bool), ∀ i ∈ s,
      |g (Function.update x i true) - g (Function.update x i false)| ≤ h)
    {t : ℝ} (ht : 0 < t) :
    prob θ {x | expect θ g + t < g x} ≤ exp (-2 * t ^ 2 / (#s * h ^ 2)) := by
  classical
  have hsq : ∀ i, (if i ∈ s then h else 0) ^ 2 = if i ∈ s then h ^ 2 else 0 := fun i => by
    split_ifs <;> simp
  have hsum : ∑ i, (if i ∈ s then h else 0) ^ 2 = #s * h ^ 2 := by
    simp_rw [hsq]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < #s := by exact_mod_cast Finset.card_pos.2 hs
  have hpos : 0 < ∑ i, (if i ∈ s then h else 0) ^ 2 := by
    rw [hsum]
    positivity
  have hL : Lipschitz (fun i => if i ∈ s then h else 0) g := by
    intro x i
    by_cases hi : i ∈ s
    · simpa [hi] using hg x i hi
    · have hi' : i ∉ (↑s : Set ι) := fun h' => hi (Finset.mem_coe.1 h')
      rw [hdet.update hi', hdet.update hi']
      simp [hi]
  have := differences_sum hθ _ g hL ht hpos
  rwa [hsum] at this

end Trials

end GraphLinear
