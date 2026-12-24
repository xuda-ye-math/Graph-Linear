import GraphLinear.Dense.CompleteBody

/-!
# The loop over the components of the completion

`compLoop_wp`: the counting loop over the `N` listed components runs `compBody` for each of
them, from `LoopInv 0` to `LoopInv N`. Its body calls the local routine, whose assignments are
not known syntactically, so the loop rule `forLoop_wp_sem` takes the loop variables from the
contract of the body. The cost is at most `∑_T compCost Fl |T| + 53 n + 20 m + 3`
(`sum_bodyCost_le`).
-/

namespace GraphLinear.Dense.Complete

open Finset Input Machine Residual Routines Structured Structured.Incidence Pilot
open scoped Classical

variable {w : ℕ}

/-- **The rule of counting loops** for a body that keeps the loop variable, the bound and the
constant `1` by its contract (rather than syntactically). -/
theorem forLoop_wp_sem {i lim f one : ℕ} {body : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (N : ℕ) (P : ℕ → HState → Prop) (b : ℕ → ℕ)
    (hil : i ≠ lim) (hif : i ≠ f) (hio : i ≠ one) (hfl : f ≠ lim) (hfo : f ≠ one)
    (hN : σ.var lim = N) (h1 : σ.var one = 1) (hw : N + 1 < 2 ^ w)
    (hPi : ∀ k ρ v, P k ρ → P k (ρ.setVar i v)) (hPf : ∀ k ρ v, P k ρ → P k (ρ.setVar f v))
    (h0 : P 0 σ)
    (hstep : ∀ k ρ, k < N → P k ρ → ρ.var i = k → ρ.var lim = N → ρ.var one = 1 →
      WP w body (fun c ρ' => c ≤ b k ∧ P (k + 1) ρ' ∧ ρ'.var i = k ∧ ρ'.var lim = N ∧
        ρ'.var one = 1) ρ)
    (hexit : ∀ c ρ, c ≤ ∑ k ∈ Finset.range N, (b k + 3) + 3 → P N ρ → ρ.var i = N →
      ρ.var f = 0 → ρ.var lim = N → ρ.var one = 1 → Q c ρ) :
    WP w (forLoop i lim f one body) Q σ := by
  have hw1 : 1 < 2 ^ w := by omega
  have hli := hil.symm
  have hfi := hif.symm
  have hoi := hio.symm
  have hlf := hfl.symm
  have hof := hfo.symm
  rw [forLoop, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_le (c := f) N (fun k ρ => P k ρ ∧ ρ.var i = k ∧
      ρ.var f = (if k < N then 1 else 0) ∧ ρ.var lim = N ∧ ρ.var one = 1)
    (fun k => b k + 2) ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, -, hf, -, -⟩
    rw [hf]
    by_cases h : k < N <;> simp [h] <;> omega
  · rintro k ρ hk ⟨hP, hi, -, hlim, hone⟩
    rw [wp_seq]
    refine (hstep k ρ hk hP hi hlim hone).mono fun c ρ' ⟨hc, hP', ei, el, eo⟩ => ?_
    rw [wp_seq, wp_alu]
    simp only [AluOp.eval, ei, eo]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [AluOp.eval, HState.setVar_apply, Ne.symm hil, ↓reduceIte, el]
    refine ⟨by split_ifs <;> omega, by omega, hPf _ _ _ (hPi _ _ _ hP'), ?_, ?_, ?_, ?_⟩
    · simp [hif]
    · simp
    · simp [hlf]
    · simp [hof, hoi, eo]
  · rintro c ρ hc ⟨hP, hi, hf, hlim, hone⟩
    refine hexit _ ρ ?_ hP hi (by simpa using hf) hlim hone
    have : ∑ k ∈ Finset.range N, (b k + 2 + 1) = ∑ k ∈ Finset.range N, (b k + 3) :=
      Finset.sum_congr rfl fun _ _ => rfl
    omega
  · refine ⟨hPf _ _ _ (hPi _ _ _ h0), by simp [hif], by simp [hN], ?_, ?_⟩
    · simp [hlf, hli, hN]
    · simp [hof, hoi, h1]

variable {n : ℕ}

/-- The state after `j` components is kept by an assignment of a scratch variable of the loop. -/
theorem LoopInv.setVar {v d : ℕ} {X : Graph n} {I : Input n} {C : Relations.GraphCanonizer}
    {Ts : List (List (Fin n))} {B : ℕ} {σ₀ ρ : HState} {j : ℕ}
    (h : LoopInv v d n X I C Ts B σ₀ ρ j) {x : ℕ} (hx : v + 23 ≤ x) (hx' : x < v + 200)
    (y : ℕ) : LoopInv v d n X I C Ts B σ₀ (ρ.setVar x y) j where
  p := by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact h.p
  recs := h.recs
  roff := h.roff
  lab := h.lab
  labLen := h.labLen
  locLen := h.locLen
  keeps := h.keeps.setVar (by simp only [win]; omega) y
  live := h.live
  used := by rw [HState.used_setVar]; exact h.used
  dead := h.dead

/-- **The loop over the components**: from `LoopInv 0` to `LoopInv N`. -/
theorem compLoop_wp {M t a v d : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {I : Input n}
    {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ} {loc : ℕ → ℕ → Stmt}
    {Ts : List (List (Fin n))} {σ₀ : HState}
    (hL : LocalSpec w n C Fl M loc) (hes : IsEdgeList X es) (hTs : Listing X I Ts)
    (hc : Ctx w M t a v d n X es I Ts σ₀)
    (h0 : LoopInv v d n X I C Ts (3 * n + 2 * es.length) σ₀ σ₀ 0) :
    WP w (forLoop (v + 23) (v + 9) (v + 24) (t + 4) (compBody loc t a v d)) (fun c τ =>
      c ≤ ∑ j ∈ range Ts.length, (bodyCost Fl es Ts j + 3) + 3 ∧
      LoopInv v d n X I C Ts (3 * n + 2 * es.length) σ₀ τ Ts.length) σ₀ := by
  obtain ⟨hs1, hs2⟩ := hc.sep
  have h1 : σ₀.var (t + 4) = 1 := hc.rows.var_one
  have hNn := hTs.length_le
  have hcap := hc.cap
  refine forLoop_wp_sem Ts.length (fun j ρ => LoopInv v d n X I C Ts (3 * n + 2 * es.length)
      σ₀ ρ j) (bodyCost Fl es Ts) (by omega) (by omega) (by omega) (by omega) (by omega) hc.nv
    h1 (by omega) (fun k ρ x h => h.setVar (by omega) (by omega) x)
    (fun k ρ x h => h.setVar (by omega) (by omega) x) h0
    (fun j ρ hj hP hjv _ _ => ?_) (fun c ρ hc' hP _ _ _ _ => ⟨hc', hP⟩)
  refine (compBody_wp hL hes hTs hc hj hP hjv).mono fun c ρ' ⟨hc', hP', hv'⟩ => ?_
  refine ⟨hc', hP', hv', ?_, ?_⟩
  · rw [hP'.keeps.var _ (by simp only [win]; omega)]; exact hc.nv
  · rw [hP'.keeps.var _ (by simp only [win]; omega)]; exact h1

/-- **The cost of the loop**: the local instances and calls of the components, plus
`53 n + 20 m + 3`. -/
theorem sum_bodyCost_le {X : Graph n} {I : Input n} {Ts : List (List (Fin n))}
    (hTs : Listing X I Ts) (Fl : ℕ → ℕ) (es : List (Fin n × Fin n)) :
    ∑ j ∈ range Ts.length, (bodyCost Fl es Ts j + 3) + 3 ≤
      componentCost (compCost Fl) X I + 53 * n + 20 * es.length + 3 := by
  rw [hTs.componentCost_eq]
  have hD := sum_deg_le hTs es
  have hk : ∑ j ∈ range Ts.length, (Ts.getD j []).length = Ts.flatten.length := by
    rw [List.length_flatten, sum_range_getD]
  have hfl := hTs.flatten_le
  have hle : ∀ j ∈ range Ts.length, bodyCost Fl es Ts j + 3 ≤
      compCost Fl (Ts.getD j []).length + 53 * (Ts.getD j []).length +
        10 * (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum := by
    intro j _
    simp only [bodyCost, compCost]
    have := Nat.zero_le ((Ts.getD j []).length * (Ts.getD j []).length)
    omega
  have := sum_le_sum hle
  have hsum : ∑ j ∈ range Ts.length, (compCost Fl (Ts.getD j []).length +
      53 * (Ts.getD j []).length + 10 * (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum) =
      ∑ j ∈ range Ts.length, compCost Fl (Ts.getD j []).length +
        53 * ∑ j ∈ range Ts.length, (Ts.getD j []).length +
        10 * ∑ j ∈ range Ts.length, (((valsOf Ts).getD j []).map (deg (half (vals es)))).sum := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
  omega

end GraphLinear.Dense.Complete
