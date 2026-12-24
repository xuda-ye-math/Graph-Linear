import GraphLinear.Disparity.Pool
import GraphLinear.Samples.Differences

/-!
# One stage of a pooled comparison

The probabilistic step shared by `disparity lem::down` and `lem::up` (steps D5-D7 and U6-U7).
The pooled count of an index depends on the mark of a point `m` only if the index is affected
by `m` (`affected`, `pooled_update`); a sum of bounded functions of pooled counts therefore has
bounded differences (`trunc_sum_lipschitz`) and concentrates (`trunc_concentration`, by
`model lem::differences`). On the event that all pooled counts are at most `ℓ`, the terms whose
size exceeds a threshold `h ≥ f_a(ℓ)` cost at most their size and the others are truncated at
`ℓ` (`pooled_sum_le`). `pool_stage` puts the maximum, the expectation and the concentration
together.
-/

namespace GraphLinear.Disparity

open Finset Blocks Samples Scales

variable {n : ℕ}

variable {κ : Type*} [Fintype κ]

/-- The indices whose pooled count can depend on the membership of `m` in the sample: `m`
lies in `S_x`, or in `S_y` for a candidate `y` of `x` that meets `S_x`. -/
def affected (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand] (m : Fin n) :
    Finset κ :=
  univ.filter fun x => m ∈ S x ∨ ∃ y, cand x y ∧ m ∈ S y ∧ (S x ∩ S y).Nonempty

/-- Membership in the set of indices affected by `m`. -/
theorem mem_affected {S : κ → Finset (Fin n)} {cand : κ → κ → Prop} [DecidableRel cand]
    {m : Fin n} {x : κ} :
    x ∈ affected S cand m ↔ m ∈ S x ∨ ∃ y, cand x y ∧ m ∈ S y ∧ (S x ∩ S y).Nonempty := by
  unfold affected
  rw [mem_filter]
  exact and_iff_right (mem_univ x)

private theorem hit_update_of_notMem (M : Sample n) {m : Fin n} (b : Bool) {A : Finset (Fin n)}
    (hm : m ∉ A) : hit (Function.update M m b) A = hit M A := by
  unfold hit
  refine filter_congr fun v hv => ?_
  have hne : v ≠ m := fun e => hm (e ▸ hv)
  rw [Function.update_of_ne hne]

/-- **Locality of the pooled count**: the count of an index that is not affected by `m` does
not change when the membership of `m` changes. -/
theorem pooled_update (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand]
    (M : Sample n) (m : Fin n) (b : Bool) {x : κ} (hx : x ∉ affected S cand m) :
    pooled S cand (Function.update M m b) x = pooled S cand M x := by
  have hx' : m ∉ S x ∧ ∀ y, cand x y → m ∈ S y → ¬ (S x ∩ S y).Nonempty := by
    rw [mem_affected] at hx
    simp only [not_or, not_exists, not_and] at hx
    exact hx
  have h1 := hit_update_of_notMem M b hx'.1
  unfold pooled
  rw [h1]
  by_cases h0 : hit M (S x) = ∅
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    congr 1
    refine filter_congr fun y _ => and_congr_right fun hc => ?_
    by_cases hmy : m ∈ S y
    · have hdis := hx'.2 y hc hmy
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 h0
      have hvx : v ∈ S x := (mem_filter.1 hv).1
      have key : ∀ M' : Sample n, hit M' (S y) ≠ hit M (S x) := by
        intro M' he
        rw [← he] at hv
        exact hdis ⟨v, mem_inter.2 ⟨hvx, (mem_filter.1 hv).1⟩⟩
      exact ⟨fun h => absurd h (key _), fun h => absurd h (key _)⟩
    · rw [hit_update_of_notMem M b hmy]

/-- **Bounded differences of a sum of bounded functions of pooled counts**: changing the
membership of `m` changes the sum over `X` by at most `F` times the number of affected
indices of `X`. -/
theorem trunc_sum_lipschitz [DecidableEq κ] (S : κ → Finset (Fin n)) (cand : κ → κ → Prop)
    [DecidableRel cand] (X : Finset κ) (φ : ℕ → ℝ) {F c : ℝ} (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ F)
    (M : Sample n) (m : Fin n) (hc : (#(X.filter (· ∈ affected S cand m)) : ℝ) * F ≤ c) :
    |∑ x ∈ X, φ (pooled S cand (Function.update M m true) x) -
      ∑ x ∈ X, φ (pooled S cand (Function.update M m false) x)| ≤ c := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hc)
  rw [← sum_filter_add_sum_filter_not X (· ∈ affected S cand m)]
  have h1 : ∑ x ∈ X.filter (fun x => ¬ x ∈ affected S cand m),
      |φ (pooled S cand (Function.update M m true) x) -
        φ (pooled S cand (Function.update M m false) x)| = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx' := (mem_filter.1 hx).2
    rw [pooled_update S cand M m true hx', pooled_update S cand M m false hx', sub_self,
      abs_zero]
  rw [h1, add_zero]
  calc ∑ x ∈ X.filter (· ∈ affected S cand m),
        |φ (pooled S cand (Function.update M m true) x) -
          φ (pooled S cand (Function.update M m false) x)|
      ≤ ∑ _x ∈ X.filter (· ∈ affected S cand m), F := sum_le_sum fun x _ => by
        have h2 := hφ (pooled S cand (Function.update M m true) x)
        have h3 := hφ (pooled S cand (Function.update M m false) x)
        rw [abs_le]
        constructor <;> linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Concentration of a sum of bounded functions of pooled counts** (`model
lem::differences`): if at most `c / F` indices of `X` are affected by any one mark, the sum
exceeds its mean by `t` with probability at most `exp (-2 t² / (n c²))`. -/
theorem trunc_concentration [DecidableEq κ] (S : κ → Finset (Fin n)) (cand : κ → κ → Prop)
    [DecidableRel cand] (X : Finset κ) (φ : ℕ → ℝ) {F c : ℝ} (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ F)
    (hc0 : 0 < c)
    (hc : ∀ m : Fin n, (#(X.filter (· ∈ affected S cand m)) : ℝ) * F ≤ c) {t : ℝ}
    (ht : 0 < t) :
    sampleProb {M : Sample n | sampleExpect (fun M => ∑ x ∈ X, φ (pooled S cand M x)) + t <
      ∑ x ∈ X, φ (pooled S cand M x)} ≤ Real.exp (-2 * t ^ 2 / (n * c ^ 2)) :=
  sample_differences _ hc0 (fun M m => trunc_sum_lipschitz S cand X φ hφ M m (hc m)) ht

/-! ### One stage: the maximum, the expectation and the concentration together -/

/-- The expectation of a finite sum over a sample. -/
theorem sampleExpect_sum {ι : Type*} (X : Finset ι) (g : ι → Sample n → ℝ) :
    sampleExpect (fun M => ∑ x ∈ X, g x M) = ∑ x ∈ X, sampleExpect (g x) := by
  unfold sampleExpect Trials.expect Random.wexpect
  simp_rw [mul_sum]
  exact sum_comm

/-- The expectation over a sample is monotone. -/
theorem sampleExpect_mono {g g' : Sample n → ℝ} (h : ∀ M, g M ≤ g' M) :
    sampleExpect g ≤ sampleExpect g' :=
  Random.wexpect_mono (fun M => Trials.weight_nonneg isRates_markRate M) h

/-- **Steps D5 and U6**: on the maximum event, a term whose size `s x` exceeds the threshold
`h ≥ f_a(ℓ)` costs at most its size; the other terms are truncated at `ℓ`. -/
theorem pooled_sum_le (S : κ → Finset (Fin n)) (cand : κ → κ → Prop) [DecidableRel cand]
    (X : Finset κ) (s : κ → ℕ) {A j ℓ h : ℕ} (hF : f A j ℓ ≤ h) (M : Sample n)
    (hmax : ∀ x ∈ X, pooled S cand M x ≤ ℓ) :
    ∑ x ∈ X, (f A j (pooled S cand M x) : ℝ) ≤
      ∑ x ∈ X.filter (fun x => s x ≤ h), (f A j (min (pooled S cand M x) ℓ) : ℝ) +
        ∑ x ∈ X, (s x : ℝ) := by
  rw [← sum_filter_add_sum_filter_not X (fun x => s x ≤ h)]
  refine add_le_add (le_of_eq (sum_congr rfl fun x hx => ?_)) ?_
  · rw [min_eq_left (hmax x (mem_filter.1 hx).1)]
  · calc ∑ x ∈ X.filter (fun x => ¬ s x ≤ h), (f A j (pooled S cand M x) : ℝ)
        ≤ ∑ x ∈ X.filter (fun x => ¬ s x ≤ h), (s x : ℝ) := sum_le_sum fun x hx => by
          rw [mem_filter] at hx
          have h1 : f A j (pooled S cand M x) ≤ s x :=
            ((f_mono A j (hmax x hx.1)).trans hF).trans (not_le.1 hx.2).le
          exact_mod_cast h1
      _ ≤ ∑ x ∈ X, (s x : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

/-- **One stage of `lem::down` / `lem::up`** for a family of sets, a size function `s`, a
threshold `h ≥ f_a(ℓ)` and a bound `c` for the differences of the truncated sum: except with
probability `|X| (1 + |κ|) ρ^{(ℓ+1)/2} + exp (-2 n / c²)`, all pooled counts are at most `ℓ` and
`∑_x f_a(Z_x) ≤ C_a ∑_x (1 + √k_x) + n + ∑_x s_x`. -/
theorem pool_stage [DecidableEq κ] {A j : ℕ} {C : ℝ}
    (hC : ∀ T : ℕ, ∑ t ∈ range T, (f A j t : ℝ) * (1 / 10) ^ t ≤ C)
    {S : κ → Finset (Fin n)} {cand : κ → κ → Prop} [DecidableRel cand]
    (hsize : ∀ x y, cand x y → #(S y) = #(S x)) (X : Finset κ) (s : κ → ℕ) (k : κ → ℕ)
    (hk : ∀ x ∈ X, #(univ.filter fun y => cand x y ∧ (S x ∩ S y).Nonempty) ≤ k x)
    {ℓ h : ℕ} (hF : f A j ℓ ≤ h) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ m : Fin n, (#((X.filter fun x => s x ≤ h).filter
      (· ∈ affected S cand m)) : ℝ) * (f A j ℓ : ℝ) ≤ c) (hn : 0 < n) :
    sampleProb {M : Sample n | ¬ ((∀ x ∈ X, pooled S cand M x ≤ ℓ) ∧
        ∑ x ∈ X, (f A j (pooled S cand M x) : ℝ) ≤
          C * ∑ x ∈ X, (1 + Real.sqrt (k x)) + n + ∑ x ∈ X, (s x : ℝ))} ≤
      (#X : ℝ) * (1 + Fintype.card κ) * (1 / 10 : ℝ) ^ (ℓ + 1) +
        Real.exp (-2 * (n : ℝ) ^ 2 / (n * c ^ 2)) := by
  have hC0 : 0 ≤ C := by simpa using hC 0
  set φ : ℕ → ℝ := fun t => (f A j (min t ℓ) : ℝ) with hφdef
  have hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ (f A j ℓ : ℝ) := fun t =>
    ⟨Nat.cast_nonneg _, by
      show ((f A j (min t ℓ) : ℕ) : ℝ) ≤ (f A j ℓ : ℝ)
      exact_mod_cast f_mono A j (min_le_right t ℓ)⟩
  set X' := X.filter fun x => s x ≤ h with hX'
  have hconc := trunc_concentration S cand X' φ hφ hc0 hc (t := (n : ℝ)) (by exact_mod_cast hn)
  have hmaxp := pool_max S cand X ℓ
  have hE : sampleExpect (fun M => ∑ x ∈ X', φ (pooled S cand M x)) ≤
      C * ∑ x ∈ X, (1 + Real.sqrt (k x)) := by
    rw [sampleExpect_sum, mul_sum]
    calc ∑ x ∈ X', sampleExpect (fun M => φ (pooled S cand M x))
        ≤ ∑ x ∈ X', C * (1 + Real.sqrt (k x)) := sum_le_sum fun x hx => by
          refine (sampleExpect_mono fun M => ?_).trans
            (pool_expect hC hsize x (k x) (hk x (mem_filter.1 hx).1))
          show ((f A j (min (pooled S cand M x) ℓ) : ℕ) : ℝ) ≤ (f A j (pooled S cand M x) : ℝ)
          exact_mod_cast f_mono A j (min_le_left _ ℓ)
      _ ≤ ∑ x ∈ X, C * (1 + Real.sqrt (k x)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun x _ _ => mul_nonneg hC0 (by positivity))
  have hsub : {M : Sample n | ¬ ((∀ x ∈ X, pooled S cand M x ≤ ℓ) ∧
        ∑ x ∈ X, (f A j (pooled S cand M x) : ℝ) ≤
          C * ∑ x ∈ X, (1 + Real.sqrt (k x)) + n + ∑ x ∈ X, (s x : ℝ))} ⊆
      {M | ¬ ∀ x ∈ X, pooled S cand M x ≤ ℓ} ∪
        {M | sampleExpect (fun M => ∑ x ∈ X', φ (pooled S cand M x)) + n <
          ∑ x ∈ X', φ (pooled S cand M x)} := by
    intro M hM
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : ∀ x ∈ X, pooled S cand M x ≤ ℓ := not_not.1 h1
    have h2' : ∑ x ∈ X', φ (pooled S cand M x) ≤
        sampleExpect (fun M => ∑ x ∈ X', φ (pooled S cand M x)) + n := not_lt.1 h2
    refine hM ⟨h1', ?_⟩
    have h3 := pooled_sum_le S cand X s hF M h1'
    linarith
  exact (sampleProb_mono hsub).trans ((sampleProb_union_le _ _).trans (add_le_add hmaxp hconc))

end GraphLinear.Disparity
