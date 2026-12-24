import GraphLinear.Active.Frame
import GraphLinear.Active.Weight
import GraphLinear.Isolation.Growth
import Mathlib.Algebra.Order.Chebyshev

/-!
# The weight of the survivors

Step AC8 of `components lem::active` on the abstract data of `Frame`: from
`∑_x (1 + d_A(x))² ≤ K₁ w`, `∑_{x ∈ U} g(b_x) ≤ K₂ w` and `∑_{C ∈ 𝒞} λ_C g(λ_C) ≤ K₃ w` with
`g = f_{8(a+1)}`, the weight of the set remaining after the parameter `t` is at most
`(K₁ + K₂ + K₃) w / f_a(t)` (`Frame.weight_mul_f_le`). The two applications of the
Cauchy-Schwarz inequality are made in natural numbers with squares (`arith_core`), with
`(1 + 4t) f_a(t)² ≤ f_{2(a+1)}(t)²` (`growth_le`).
-/

namespace GraphLinear

open Finset

namespace Active

open Blocks Components Scales Phases
open scoped Classical

variable {n : ℕ}

/-- Markov's inequality for a monotone weight: the points with `φ x > t` number at most
`∑_x g(φ x) / g(t)`. -/
theorem card_filter_mul_le {α : Type*} {g : ℕ → ℕ} (hg : Monotone g) (s : Finset α)
    (φ : α → ℕ) (t : ℕ) : #(s.filter fun x => t < φ x) * g t ≤ ∑ x ∈ s, g (φ x) := by
  calc #(s.filter fun x => t < φ x) * g t = ∑ _x ∈ s.filter fun x => t < φ x, g t := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ s.filter fun x => t < φ x, g (φ x) :=
        sum_le_sum fun x hx => hg (mem_filter.1 hx).2.le
    _ ≤ ∑ x ∈ s, g (φ x) := sum_le_sum_of_subset (filter_subset _ _)

/-- Step AC3 for the explored sets: `|T_t| ≤ ∑_{λ_C > t} λ_C ≤ ∑_C λ_C g(λ_C) / g(t)`. -/
theorem card_large_mul_le {g : ℕ → ℕ} (hg : Monotone g) {𝒞 : Finset (Finset (Fin n))}
    {lam : Finset (Fin n) → ℕ} (hcard : ∀ C ∈ 𝒞, #C ≤ lam C) (t : ℕ) :
    #(large 𝒞 lam t) * g t ≤ ∑ C ∈ 𝒞, lam C * g (lam C) := by
  calc #(large 𝒞 lam t) * g t ≤ (∑ C ∈ 𝒞.filter fun C => t < lam C, #C) * g t :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ C ∈ 𝒞.filter fun C => t < lam C, #C * g t := sum_mul _ _ _
    _ ≤ ∑ C ∈ 𝒞.filter fun C => t < lam C, lam C * g (lam C) :=
        sum_le_sum fun C hC => Nat.mul_le_mul (hcard C (mem_filter.1 hC).1)
          (hg (mem_filter.1 hC).2.le)
    _ ≤ ∑ C ∈ 𝒞, lam C * g (lam C) := sum_le_sum_of_subset (filter_subset _ _)


/-- **Step AC8, the arithmetic** (the two applications of the Cauchy-Schwarz inequality, in
squared form): with `h = g(t)^{1/4}`, `N₁ = |{x : b_x > t}|`, `N₂ = |T_t|`,
`D = ∑_{x ∈ T_t} d_A(x)`, `S = |V_t|`, `W` the weight of `V_t` and `φ = f_a(t)`: from
`N₁ g(t) ≤ K₂ w`, `N₂ g(t) ≤ K₃ w`, `D² ≤ N₂ K₁ w`, `S ≤ N₁ + N₂ + 4 t D`, `W² ≤ S K₁ w` and
`(1 + 4t) φ² ≤ g(t)^{1/2}` follows `W φ ≤ (K₁ + K₂ + K₃) w`. -/
theorem arith_core {h φ t N₁ N₂ D S W K₁ K₂ K₃ w : ℕ} (hh : 1 ≤ h)
    (hφ : (1 + 4 * t) * φ ^ 2 ≤ h ^ 2)
    (h1 : N₁ * h ^ 4 ≤ K₂ * w) (h2 : N₂ * h ^ 4 ≤ K₃ * w)
    (hD : D ^ 2 ≤ N₂ * (K₁ * w)) (hS : S ≤ N₁ + N₂ + 4 * t * D) (hW : W ^ 2 ≤ S * (K₁ * w)) :
    W * φ ≤ (K₁ + K₂ + K₃) * w := by
  have hh2 : h ^ 2 ≤ h ^ 4 := Nat.pow_le_pow_right hh (by norm_num)
  -- the degrees inside `T_t`
  have hDh : D * h ^ 2 ≤ (K₁ + K₃) * w := by
    refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
    calc (D * h ^ 2) ^ 2 = D ^ 2 * h ^ 4 := by ring
      _ ≤ N₂ * (K₁ * w) * h ^ 4 := Nat.mul_le_mul_right _ hD
      _ = N₂ * h ^ 4 * (K₁ * w) := by ring
      _ ≤ K₃ * w * (K₁ * w) := Nat.mul_le_mul_right _ h2
      _ ≤ ((K₁ + K₃) * w) ^ 2 := by nlinarith [Nat.zero_le (K₁ * w), Nat.zero_le (K₃ * w)]
  -- the survivors
  have hSh : S * h ^ 2 ≤ (1 + 4 * t) * ((K₁ + K₂ + K₃) * w) := by
    calc S * h ^ 2 ≤ (N₁ + N₂ + 4 * t * D) * h ^ 2 := Nat.mul_le_mul_right _ hS
      _ = N₁ * h ^ 2 + N₂ * h ^ 2 + 4 * t * (D * h ^ 2) := by ring
      _ ≤ N₁ * h ^ 4 + N₂ * h ^ 4 + 4 * t * ((K₁ + K₃) * w) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hh2)
            (Nat.mul_le_mul_left _ hh2)) (Nat.mul_le_mul_left _ hDh)
      _ ≤ K₂ * w + K₃ * w + 4 * t * ((K₁ + K₃) * w) :=
          Nat.add_le_add_right (Nat.add_le_add h1 h2) _
      _ ≤ (1 + 4 * t) * ((K₁ + K₂ + K₃) * w) := by
          nlinarith [Nat.zero_le (t * (K₂ * w)), Nat.zero_le (K₁ * w)]
  -- the weight
  have hpos : 0 < 1 + 4 * t := by omega
  refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (1 + 4 * t) * (W * φ) ^ 2 = W ^ 2 * ((1 + 4 * t) * φ ^ 2) := by ring
    _ ≤ W ^ 2 * h ^ 2 := Nat.mul_le_mul_left _ hφ
    _ ≤ S * (K₁ * w) * h ^ 2 := Nat.mul_le_mul_right _ hW
    _ = S * h ^ 2 * (K₁ * w) := by ring
    _ ≤ (1 + 4 * t) * ((K₁ + K₂ + K₃) * w) * (K₁ * w) := Nat.mul_le_mul_right _ hSh
    _ = (1 + 4 * t) * (((K₁ + K₂ + K₃) * w) * (K₁ * w)) := by ring
    _ ≤ (1 + 4 * t) * ((K₁ + K₂ + K₃) * w) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

/-- The growth used in step AC8: `(1 + 4t) f_a(t)² ≤ f_{2(a+1)}(t)²`, that is
`g^{1/4} = f_{2(a+1)} ≥ (1 + 4t)^{1/2} f_a` for `g = f_{8(a+1)}`. -/
theorem growth_le (a : ℕ) {j : ℕ} (hj : 1 ≤ j) (t : ℕ) :
    (1 + 4 * t) * f a j t ^ 2 ≤ f (2 * (a + 1)) j t ^ 2 := by
  have h1 : 1 + 4 * t ≤ (t + 2) ^ 4 := by
    calc 1 + 4 * t ≤ (t + 2) * 2 ^ 3 := by omega
      _ ≤ (t + 2) * (t + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = (t + 2) ^ 4 := by ring
  calc (1 + 4 * t) * f a j t ^ 2 ≤ (t + 2) ^ 4 * f (2 * a) j t := by
        rw [Isolation.f_pow]
        exact Nat.mul_le_mul_right _ h1
    _ ≤ f (2 * a + 4) j t := add_two_pow_mul_f_le (2 * a) 4 t hj
    _ ≤ f (2 * (2 * (a + 1))) j t := f_mono_A j t (by omega)
    _ = f (2 * (a + 1)) j t ^ 2 := (Isolation.f_pow _ _ _ _).symm

namespace Frame

variable {A B : Mat n} {s₀ : State n} {U : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))}
  {lam : Finset (Fin n) → ℕ}

/-- **The deterministic core of `components lem::active`** (steps AC3 and AC8) on the abstract
data: let `g = f_{8(a+1)}` and suppose
`∑_x (1 + d_A(x))² ≤ K₁ w` (step AC2, from `disparity lem::up`),
`∑_{x ∈ U} g(b_x) ≤ K₂ w` (`isolation lem::third`) and
`∑_{C ∈ 𝒞} λ_C g(λ_C) ≤ K₃ w` (`isolation lem::fourth`).
Then for every phase `i` the weight of the set remaining after the parameter `t = 2 ^ i` is at
most `(K₁ + K₂ + K₃) w / f_a(t)`. -/
theorem weight_mul_f_le (F : Frame A B s₀ U 𝒞 lam) {j : ℕ} (hj : 1 ≤ j) (a : ℕ)
    {K₁ K₂ K₃ w : ℕ}
    (h1 : ∑ x ∈ s₀.act, (1 + mdegOn A s₀.act x) ^ 2 ≤ K₁ * w)
    (h2 : ∑ x ∈ U, f (8 * (a + 1)) j #(compAt (offDiag B) U x) ≤ K₂ * w)
    (h3 : ∑ C ∈ 𝒞, lam C * f (8 * (a + 1)) j (lam C) ≤ K₃ * w) (i : ℕ) :
    weight A s₀ (i + 1) * f a j (2 ^ i) ≤ (K₁ + K₂ + K₃) * w := by
  have hg : f (2 * (a + 1)) j (2 ^ i) ^ 4 = f (8 * (a + 1)) j (2 ^ i) := by
    rw [Isolation.f_pow]
    congr 1
    ring
  have hsq : ∀ T : Finset (Fin n), T ⊆ s₀.act →
      ∑ x ∈ T, (1 + mdegOn A s₀.act x) ^ 2 ≤ K₁ * w := fun T hT =>
    (sum_le_sum_of_subset hT).trans h1
  refine arith_core (h := f (2 * (a + 1)) j (2 ^ i)) (t := 2 ^ i)
    (N₁ := #(U.filter fun x => 2 ^ i < #(compAt (offDiag B) U x)))
    (N₂ := #(large 𝒞 lam (2 ^ i)))
    (D := ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y)
    (S := #(actAt A s₀ (i + 1))) (one_le_f _ _ _) (growth_le a hj _) ?_ ?_ ?_
    (F.card_actAt_succ_le i) ?_
  · rw [hg]
    exact (card_filter_mul_le (f_mono _ j) U _ _).trans h2
  · rw [hg]
    exact (card_large_mul_le (f_mono _ j) (fun C hC => F.card_le_lam hC) _).trans h3
  · calc (∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y) ^ 2
        ≤ #(large 𝒞 lam (2 ^ i)) * ∑ y ∈ large 𝒞 lam (2 ^ i), mdegOn A s₀.act y ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ #(large 𝒞 lam (2 ^ i)) * ∑ y ∈ large 𝒞 lam (2 ^ i), (1 + mdegOn A s₀.act y) ^ 2 :=
          Nat.mul_le_mul_left _ (sum_le_sum fun y _ =>
            Nat.pow_le_pow_left (Nat.le_add_left _ 1) 2)
      _ ≤ #(large 𝒞 lam (2 ^ i)) * (K₁ * w) :=
          Nat.mul_le_mul_left _ (hsq _ (F.large_subset _))
  · calc weight A s₀ (i + 1) ^ 2
        ≤ #(actAt A s₀ (i + 1)) * ∑ x ∈ actAt A s₀ (i + 1), (1 + mdegOn A s₀.act x) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ #(actAt A s₀ (i + 1)) * (K₁ * w) :=
          Nat.mul_le_mul_left _ (hsq _ (actAt_subset A s₀ (i + 1)))

end Frame

end Active

end GraphLinear
