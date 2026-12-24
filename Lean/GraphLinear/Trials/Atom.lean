import GraphLinear.Trials.LowerTail

/-!
# The largest point mass of a signed count of independent trials

`model lem::tails`, third bound. For independent trials with individual rates `θ_i` and signs
`ε_i = ±1` on a finite set `s`, every point mass of the signed count `∑_{i ∈ s} ε_i x_i` is at
most `7 / √v`, `v = ∑_{i ∈ s} θ_i (1 - θ_i)` (`atom_le_variance`). The outline proves the bound
by Fourier inversion; the proof here is elementary: reflection of the trials with rates above
`1/2` (`atom_reflect`), thinning `Ber(θ) = Ber(2θ) and Ber(1/2)` on `s` (`prob_and`), the bound
`4 / √(|s'| / 2)` for fair bits on the selected set `s'` (`atom_le_const`, from the library bound
for one rate), and the lower tail for the size of `s'`, whose mean is at least `2 v`.
-/

namespace GraphLinear

open Finset

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `model lem::tails`, third bound, at one rate: if every trial of `s ≠ ∅` has the rate
`0 < τ ≤ 1/2` and the signs on `s` are `±1`, every point mass of the signed count of the trials
of `s` is at most `4 / √(|s| τ)`. This is `Signed.SignedSteps.signedMass_le_sqrt` transported to
the trials of `s`; the rates outside `s` play no role. -/
theorem atom_le_const {θ : ι → ℝ} (_hθ : IsRates θ) (s : Finset ι) (hs : s.Nonempty) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hτ : ∀ i ∈ s, θ i = τ) (ε : ι → ℤ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (k : ℤ) :
    prob θ {x | signedCount ε s x = k} ≤ 4 / √(#s * τ) := by
  set x₀ : ι → Bool := fun _ => false
  have hc : prob θ {x | signedCount ε s x = k} =
      condExpect θ s (Set.indicator {y | signedCount ε s y = (fun _ => k) y} 1) x₀ :=
    (condExpect_indicator_eq θ s (t := fun _ => k) (signedCount_detBy ε s) (fun _ _ _ => rfl)
      x₀).symm
  rw [hc, condExpect_eq]
  set e := s.equivFin
  have hsum : ∀ z : {i // i ∈ s} → Bool,
      signedCount ε s ((Cond.split s).symm (z, fun i => x₀ i)) =
        Signed.signedSum (fun j => ε (e.symm j)) (fun j => z (e.symm j)) := by
    intro z
    unfold signedCount Signed.signedSum
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e _ _ fun i => by simp
  have hw : ∀ z : {i // i ∈ s} → Bool,
      weight (fun i : {i // i ∈ s} => θ i) z = Signed.bernWeight τ (fun j => z (e.symm j)) := by
    intro z
    unfold weight Signed.bernWeight
    exact Fintype.prod_equiv e _ _ fun i => by simp [hτ i i.2]
  have hmass : ∑ z : {i // i ∈ s} → Bool, weight (fun i : {i // i ∈ s} => θ i) z *
      Set.indicator {y | signedCount ε s y = (fun _ => k) y} 1
        ((Cond.split s).symm (z, fun i => x₀ i)) =
      Signed.signedMass #s τ (fun j => ε (e.symm j)) k := by
    unfold Signed.signedMass
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
    have h2 : (e.arrowCongr (Equiv.refl Bool)) z = fun j => z (e.symm j) := rfl
    rw [h2, ← hsum, ← hw]
    by_cases hz : signedCount ε s ((Cond.split s).symm (z, fun i => x₀ i)) = k
    · rw [Set.indicator_of_mem (show _ ∈ {y | signedCount ε s y = (fun _ => k) y} from hz),
        ite_eq_left hz, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (show _ ∉ {y | signedCount ε s y = (fun _ => k) y} from hz),
        ite_eq_right hz, mul_zero]
  rw [hmass]
  have hε' : Signed.IsSigns (fun j => ε (e.symm j)) := fun j => hε _ (e.symm j).2
  have hs1 : 1 ≤ #s := Finset.card_pos.2 hs
  exact Signed.signedSteps.signedMass_le_sqrt hs1 h0 h1 hε' k

open Classical in
/-- Reflection: replacing the trials of `r ⊆ s` by their negations changes their rates to
`1 - θ`, their signs to the opposite ones and translates the target by `-∑_{i ∈ r} ε i`. An
identity for arbitrary real rates. -/
theorem atom_reflect (θ : ι → ℝ) (s r : Finset ι) (hr : r ⊆ s) (ε : ι → ℤ) (k : ℤ) :
    prob θ {x | signedCount ε s x = k} =
      prob (fun i => if i ∈ r then 1 - θ i else θ i)
        {x | signedCount (fun i => if i ∈ r then -ε i else ε i) s x = k - ∑ i ∈ r, ε i} := by
  let σ : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun x i => if i ∈ r then !x i else x i, fun x i => if i ∈ r then !x i else x i,
      fun x => funext fun i => by by_cases h : i ∈ r <;> simp [h],
      fun x => funext fun i => by by_cases h : i ∈ r <;> simp [h]⟩
  unfold prob wprob
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  have hwt : weight (fun i => if i ∈ r then 1 - θ i else θ i) (σ x) = weight θ x := by
    unfold weight
    refine prod_congr rfl fun i _ => ?_
    show (if (if i ∈ r then !x i else x i) then _ else _) = _
    by_cases h : i ∈ r <;> cases hx : x i <;> simp [h]
  have hr' : ∑ i ∈ r, ε i = ∑ i ∈ s, if i ∈ r then ε i else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hr]
  have hcount : signedCount (fun i => if i ∈ r then -ε i else ε i) s (σ x) =
      signedCount ε s x - ∑ i ∈ r, ε i := by
    rw [hr']
    unfold signedCount
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    show (if (if i ∈ r then !x i else x i) then _ else _) = _
    by_cases h : i ∈ r <;> cases hx : x i <;> simp [h]
  rw [hwt]
  congr 1
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hcount, sub_left_inj, Pi.one_apply]

namespace Atom

omit [Fintype ι] [DecidableEq ι] in
/-- Thinning a signed count: the coordinatewise `and` with a mask `m` counts the trials of `s`
selected by the mask. -/
theorem signedCount_and (ε : ι → ℤ) (s : Finset ι) (m φ : ι → Bool) :
    signedCount ε s (fun i => m i && φ i) = signedCount ε (s.filter fun i => m i = true) φ := by
  unfold signedCount
  rw [Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  cases h : m i <;> simp [h]

/-- The arithmetic of the bound at the rate `1/2`: if `0 < v ≤ c`, then
`4 / √(c / 2) ≤ 6 / √v`. -/
theorem four_div_le {v c : ℝ} (hv : 0 < v) (hc : v ≤ c) : 4 / √(c * (1 / 2)) ≤ 6 / √v := by
  have hA := Real.sq_sqrt hv.le
  have hcpos : 0 < c * (1 / 2) := by nlinarith
  have hB := Real.sq_sqrt hcpos.le
  have hA0 := Real.sqrt_pos.2 hv
  have hB0 := Real.sqrt_pos.2 hcpos
  rw [div_le_div_iff₀ hB0 hA0]
  by_contra h
  have := mul_self_lt_mul_self (by positivity) (not_le.1 h)
  nlinarith

/-- The final arithmetic: `exp (-2v/8) + 6 / √v ≤ 7 / √v`, since `√v ≤ 1 + v/4 ≤ e^(v/4)`. -/
theorem exp_add_le {v : ℝ} (hv : 0 < v) : exp (-(2 * v) / 8) + 6 / √v ≤ 7 / √v := by
  have hA := Real.sq_sqrt hv.le
  have hA0 := Real.sqrt_pos.2 hv
  have h1 : 1 + v / 4 ≤ exp (v / 4) := by
    have := add_one_le_exp (v / 4)
    linarith
  have h2 : exp (-(2 * v) / 8) * exp (v / 4) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  have h3 : √v ≤ 1 + v / 4 := by nlinarith [sq_nonneg (√v - 2)]
  have h4 : exp (-(2 * v) / 8) * √v ≤ 1 := by
    have h5 := exp_pos (-(2 * v) / 8)
    nlinarith
  have h6 : exp (-(2 * v) / 8) ≤ 1 / √v := by
    rw [le_div_iff₀ hA0]
    exact h4
  have h7 : 1 / √v + 6 / √v = 7 / √v := by ring
  linarith

/-- `model lem::tails`, third bound, for rates at most `1/2` on `s`: thinning by a mask of
rates `2 θ_i` and fair bits, `atom_le_const` at the rate `1/2` given the mask, and the lower
tail for the size of the mask. -/
theorem le_of_le_half {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (hhalf : ∀ i ∈ s, θ i ≤ 1 / 2)
    (ε : ι → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (k : ℤ)
    (hv : 0 < ∑ i ∈ s, θ i * (1 - θ i)) :
    prob θ {x | signedCount ε s x = k} ≤ 7 / √(∑ i ∈ s, θ i * (1 - θ i)) := by
  set v := ∑ i ∈ s, θ i * (1 - θ i) with hv_def
  set a : ι → ℝ := fun i => if i ∈ s then 2 * θ i else θ i with ha_def
  set b : ι → ℝ := fun i => if i ∈ s then 1 / 2 else 1 with hb_def
  have hab : θ = fun i => a i * b i := by
    funext i
    by_cases h : i ∈ s
    · simp only [ha_def, hb_def, ite_eq_left h]
      ring
    · simp only [ha_def, hb_def, ite_eq_right h, mul_one]
  have ha : IsRates a := fun i => by
    by_cases h : i ∈ s
    · simp only [ha_def, ite_eq_left h]
      constructor <;> linarith [(hθ i).1, hhalf i h]
    · simp only [ha_def, ite_eq_right h]
      exact hθ i
  have hb : IsRates b := fun i => by
    by_cases h : i ∈ s <;> simp [hb_def, h]
    norm_num
  have h1 : prob θ {x | signedCount ε s x = k} =
      prob (fun i => a i * b i) {x | signedCount ε s x = k} := congrArg (prob · _) hab
  rw [h1, prob_and]
  set T : Set (ι → Bool) := {m | (count s m : ℝ) ≤ v} with hT
  have hP : ∀ m : ι → Bool, prob b {φ | (fun i => m i && φ i) ∈ {x | signedCount ε s x = k}} ≤
      T.indicator 1 m + 6 / √v := by
    intro m
    have hset : {φ | (fun i => m i && φ i) ∈ {x | signedCount ε s x = k}} =
        {φ | signedCount ε (s.filter fun i => m i = true) φ = k} := by
      ext φ
      simp only [Set.mem_ofPred_eq]
      rw [signedCount_and]
    rw [hset]
    have h6 : 0 ≤ 6 / √v := by positivity
    by_cases hc : (count s m : ℝ) ≤ v
    · rw [Set.indicator_of_mem (show m ∈ T from hc), Pi.one_apply]
      linarith [prob_le_one hb {φ | signedCount ε (s.filter fun i => m i = true) φ = k}]
    · rw [Set.indicator_of_notMem (show m ∉ T from hc), zero_add]
      replace hc := not_le.1 hc
      have hcard : (0 : ℝ) < #(s.filter fun i => m i = true) := by
        have : (count s m : ℝ) = #(s.filter fun i => m i = true) := rfl
        linarith
      have hne : (s.filter fun i => m i = true).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast hcard)
      refine (atom_le_const hb _ hne (by norm_num) le_rfl ?_ ε ?_ k).trans ?_
      · intro i hi
        simp [hb_def, (Finset.mem_filter.1 hi).1]
      · exact fun i hi => hε i (Finset.mem_filter.1 hi).1
      · exact four_div_le hv hc.le
  have hsum : ∑ m : ι → Bool, weight a m *
      prob b {φ | (fun i => m i && φ i) ∈ {x | signedCount ε s x = k}} ≤
      prob a T + 6 / √v := by
    calc _ ≤ ∑ m : ι → Bool, weight a m * (T.indicator 1 m + 6 / √v) :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hP m) (weight_nonneg ha m)
      _ = prob a T + 6 / √v := by
          simp_rw [mul_add]
          rw [sum_add_distrib, ← sum_mul, sum_weight, one_mul]
          rfl
  have htail : prob a T ≤ exp (-(2 * v) / 8) := by
    have hle : 2 * v ≤ ∑ i ∈ s, a i := by
      rw [hv_def, mul_sum]
      refine sum_le_sum fun i hi => ?_
      simp only [ha_def, ite_eq_left hi]
      nlinarith [(hθ i).1]
    have h := lower_tail ha s (by linarith) hle
    rwa [show 2 * v / 2 = v by ring] at h
  linarith [exp_add_le hv]

end Atom

/-- `model lem::tails`, third bound, for signed sums of independent indicators with
individual rates and variance `v = ∑_{i ∈ s} θ_i (1 - θ_i) > 0`: every point mass is at most
`7 / √v`. Steps: `atom_reflect` (to rates `≤ 1/2`), `prob_and` (thinning by a mask of rates
`2 θ_i` and fair bits), `atom_le_const` at the rate `1/2` given the mask, `lower_tail` for the
size of the mask (mean `≥ 2 v`), and `exp (-v/4) + 8/√(2v) ≤ 7/√v`. -/
theorem atom_le_variance {θ : ι → ℝ} (hθ : IsRates θ) (s : Finset ι) (ε : ι → ℤ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (k : ℤ) (hv : 0 < ∑ i ∈ s, θ i * (1 - θ i)) :
    prob θ {x | signedCount ε s x = k} ≤ 7 / √(∑ i ∈ s, θ i * (1 - θ i)) := by
  set r := s.filter fun i => 1 / 2 < θ i with hr
  rw [atom_reflect θ s r (filter_subset _ _) ε k]
  have hvar : ∑ i ∈ s, θ i * (1 - θ i) =
      ∑ i ∈ s, (if i ∈ r then 1 - θ i else θ i) * (1 - if i ∈ r then 1 - θ i else θ i) :=
    sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hvar] at hv ⊢
  refine Atom.le_of_le_half ?_ s ?_ _ ?_ _ hv
  · intro i
    dsimp only
    split_ifs
    · constructor <;> linarith [hθ i]
    · exact hθ i
  · intro i hi
    by_cases h : i ∈ r
    · rw [ite_eq_left h]
      linarith [(Finset.mem_filter.1 h).2]
    · rw [ite_eq_right h]
      have : ¬ (1 / 2 < θ i) := fun h' => h (Finset.mem_filter.2 ⟨hi, h'⟩)
      linarith
  · intro i hi
    split_ifs
    · rcases hε i hi with h | h <;> simp [h]
    · exact hε i hi

end Trials

end GraphLinear
