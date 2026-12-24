import GraphLinear.Dense.Alloc
import GraphLinear.Dense.Contracts

/-!
# The loop of the propagation steps of the dense branch

`propLoop_wp`: from the contract of one step, the loop of the `b` steps against the sizes `R`
of the compared data. Before every step the number of active vertices is stored and checked;
the loop ends with `ok = 1` and the state `b` when all sizes agree, and with `ok = 0` at the
first difference. A step is run only after its size is checked and the batches of the steps are
disjoint, so the loop costs at most `610 (b + ∑_{k < b} R k + 2 m + 1)` operations whatever the
graph is: in comparison mode the steps on the second graph are charged to the sizes of the
first.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

variable {w M t a v d : ℕ}

/-- The invariant of the loop of the steps, for the cost `cost` spent in the loop from the
state `σ`: after `j ≤ b` steps the loop either goes on (the state `j`, the sizes of the earlier
steps agree with `R` and are stored) or has stopped at a difference. -/
def LoopInv (w M t a v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ)
    (R : ℕ → ℕ) (σ : HState) (cost : ℕ) (ρ : HState) : Prop :=
  ∃ j, j ≤ b n ∧ Env w M t a v d n (Incidence.vals es) ρ ∧ Fr 5 True v d σ ρ ∧
    cost + 6 * ρ.var (v + 12) ≤ 606 * j +
      600 * (∑ k ∈ range j, R k + ∑ k ∈ range j, ∑ x ∈ batchSet X c k, deg X x) + 6 ∧
    ((ρ.var (v + 12) = (if j < b n then 1 else 0) ∧ PropAt v d X c j ρ ∧
        (∀ k < j, #(Sset X c k) = R k) ∧
        (∀ k < j, (ρ.arr (d + 7))[k]? = some #(Sset X c k)) ∧ (j = b n → ρ.var (v + 5) = 1)) ∨
      (ρ.var (v + 12) = 0 ∧ ρ.var (v + 5) = 0 ∧ ∃ k < b n, #(Sset X c k) ≠ R k))

/-- **The `b` steps against the sizes `R`.** The loop ends with `ok = 1`, the state `b` and
the sizes of the active sets of the steps stored, when the sizes of the active sets agree with
`R` before every step; otherwise it ends with `ok = 0` at the first difference. In both cases
it costs at most `610 (b + ∑_{k < b} R k + 2 m + 1)` operations: a step is run only after its
size is checked, and the batches are disjoint (`Propagation.sum_batch_deg_le`). -/
theorem propLoop_wp {Pr : Procs} (hS : PropStepSpec Pr.propStep) {dref n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) (c : Fin n → ℕ) (hc : ∀ x, c x < n)
    (R : ℕ → ℕ) {σ : HState}
    (hE : Env w M t a v d n (Incidence.vals es) σ) (hP : PropAt v d X c 0 σ)
    (hR : SizeRef d dref X c R σ) :
    WP w (Pr.propLoop t a v d dref) (fun cost τ =>
      cost ≤ 610 * (b n + ∑ k ∈ range (b n), R k + 2 * es.length + 1) ∧
      Fr 5 True v d σ τ ∧
      ((τ.var (v + 5) = 1 ∧ (∀ k < b n, #(Sset X c k) = R k) ∧ PropAt v d X c (b n) τ ∧
          ∀ k < b n, (τ.arr (d + 7))[k]? = some #(Sset X c k)) ∨
        (τ.var (v + 5) = 0 ∧ ∃ k < b n, #(Sset X c k) ≠ R k))) σ := by
  have h1w : 1 < 2 ^ w := by have := hE.cap; omega
  have hb := one_le_b n
  have hm : es.length = edgeCount X := hes.length_eq
  rw [Procs.propLoop, wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, hP.step, hE.vb]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop (LoopInv w M t a v d n X es c R σ)
    (fun ρ => 2 * (b n - ρ.var (v + 8)) + ρ.var (v + 12)) ?_ ?_ ?_
  · -- one round
    rintro k ρ ⟨j, hj, hEρ, hfρ, hcost, hcase⟩ hgo
    rcases hcase with ⟨h12, hPρ, hag, hlog, -⟩ | ⟨h12, -⟩
    swap
    · exact absurd h12 hgo
    have hjb : j < b n := by
      by_contra h
      simp only [h, ↓reduceIte] at h12
      exact hgo h12
    simp only [hjb, ↓reduceIte] at h12
    rw [h12] at hcost
    have hk8 := hPρ.step
    have hna := hPρ.na
    have hlen7 := hEρ.lenLog
    rw [wp_seq, wp_store]
    refine ⟨by rw [hk8, hlen7]; omega, ?_⟩
    have hread := (hR.of_fr hfρ).read_after_store hjb.le hlen7 hk8 hna
    set ρ₁ := ρ.setArr (d + 7) ((ρ.arr (d + 7)).set (ρ.var (v + 8)) (ρ.var (v + 7))) with hρ₁
    have hlog₁ : ∀ i ≤ j, (ρ₁.arr (d + 7))[i]? = some #(Sset X c i) := by
      intro i hi
      simp only [hρ₁, HState.setArr_arr, ↓reduceIte, hk8, hna]
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · rw [List.getElem?_set_ne (by omega)]
        exact hlog i h
      · rw [List.getElem?_set_self (by rw [hlen7]; omega)]
    rw [wp_seq]
    refine chkSize_wp h1w (by rw [show ρ₁.var (v + 8) = j from hk8]; exact hread) ?_
    set ρ₂ := (ρ₁.setVar (v + 14) (R j)).setVar (v + 5)
      (if R j = ρ₁.var (v + 7) then 1 else 0) with hρ₂
    have he₂ : Ext (fun z => z = v + 14 ∨ z = v + 5) (· = d + 7) [] 0 ρ ρ₂ :=
      ext_log ρ _ _ (by simp) _ _ _ _
    have hf₂ : Fr 5 True v d ρ ρ₂ :=
      Fr.of_ext he₂ (by rintro x (rfl | rfl) <;> simp only [win] <;> omega)
        (by rintro B rfl; exact ⟨by omega, by omega, Or.inl trivial⟩) rfl
        (fun B => by
          simp only [hρ₂, hρ₁, HState.setVar_arr, HState.setArr_arr]
          split_ifs with e
          · rw [e]; simp
          · rfl)
    have hv5 : ρ₂.var (v + 5) = if R j = #(Sset X c j) then 1 else 0 := by
      simp [hρ₂, hρ₁, hna]
    have hv8 : ρ₂.var (v + 8) = j := (he₂.var _ (by frame_tac)).trans hk8
    have hv12 : ρ₂.var (v + 12) = 1 := (he₂.var _ (by frame_tac)).trans h12
    by_cases hsz : R j = #(Sset X c j)
    · have hv5' : ρ₂.var (v + 5) = 1 := by rw [hv5]; simp [hsz]
      refine wp_ite_of_ne (by rw [hv5']; exact one_ne_zero) ?_
      have hE₂ := hEρ.of_fr hf₂ (by omega)
      have hP₂ : PropAt v d X c j ρ₂ :=
        hPρ.of_ext he₂ (fun i h1 h2 => by frame_tac) (fun i h1 h2 => by frame_tac)
      rw [wp_seq]
      refine (hS w M t a v d n X es c j _ hes hc hE₂ hP₂ hjb).mono
        fun c₃ ρ₃ ⟨hc₃, hP₃, hf₃⟩ => ?_
      have hE₃ := hE₂.of_fr hf₃ (by omega)
      rw [wp_alu]
      simp only [Machine.AluOp.eval, hP₃.step, hE₃.vb]
      refine ⟨by split_ifs <;> omega, ?_⟩
      set ρ₄ := ρ₃.setVar (v + 12) (if j + 1 < b n then 1 else 0) with hρ₄
      have he₄ : Ext (· = v + 12) (fun _ => False) [] 0 ρ₃ ρ₄ := ext_setVar _ _ _
      have hf₄ : Fr 5 True v d ρ₃ ρ₄ :=
        Fr.of_ext he₄ (by rintro x rfl; simp only [win]; omega) (fun B hB => hB.elim) rfl
          (fun B => rfl)
      have hf : Fr 5 True v d σ ρ₄ :=
        ((hfρ.trans hf₂).trans (hf₃.mono (by omega) (fun h => h.elim))).trans hf₄
      have h5 : ρ₄.var (v + 5) = 1 := by
        rw [he₄.var _ (by frame_tac), hf₃.ext.var _ (by simp only [win]; omega)]
        exact hv5'
      have h7 : ρ₄.arr (d + 7) = ρ₁.arr (d + 7) := by
        rw [he₄.arr _ not_false, hf₃.ext.arr _ (by simp)]
        rfl
      have hw₃ : stepWork X c j = 1 + R j + ∑ x ∈ batchSet X c j, deg X x := by
        rw [stepWork, hsz]
      rw [hw₃] at hc₃
      have h12' : ρ₄.var (v + 12) ≤ 1 := by
        simp only [hρ₄, HState.setVar_var, Function.update_self]
        split_ifs <;> omega
      refine ⟨⟨j + 1, hjb, hE₃.of_fr hf₄ (by omega), hf, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
      · rw [sum_range_succ, sum_range_succ]
        omega
      · simp [hρ₄]
      · exact hP₃.of_ext he₄ (fun i h1 h2 => by frame_tac) (fun i h1 h2 => not_false)
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
        · exact hag i h
        · exact hsz.symm
      · intro i hi
        rw [h7]
        exact hlog₁ i (Nat.lt_succ_iff.1 hi)
      · exact fun _ => h5
      · have h8 : ρ₄.var (v + 8) = j + 1 := (he₄.var _ (by frame_tac)).trans hP₃.step
        rw [h8, hk8, h12]
        omega
    · have hv5' : ρ₂.var (v + 5) = 0 := by rw [hv5]; simp [hsz]
      refine wp_ite_of_eq hv5' ?_
      rw [wp_const]
      refine ⟨by omega, ?_⟩
      set ρ₃ := ρ₂.setVar (v + 12) 0 with hρ₃
      have he₃ : Ext (· = v + 12) (fun _ => False) [] 0 ρ₂ ρ₃ := ext_setVar _ _ _
      have hf₃ : Fr 5 True v d ρ₂ ρ₃ :=
        Fr.of_ext he₃ (by rintro x rfl; simp only [win]; omega) (fun B hB => hB.elim) rfl
          (fun B => rfl)
      have hf : Fr 5 True v d σ ρ₃ := (hfρ.trans hf₂).trans hf₃
      have h12' : ρ₃.var (v + 12) = 0 := by simp [hρ₃]
      refine ⟨⟨j, hj, (hEρ.of_fr hf₂ (by omega)).of_fr hf₃ (by omega), hf,
        by rw [h12']; omega,
        Or.inr ⟨by simp [hρ₃], ?_, j, hjb, fun h => hsz h.symm⟩⟩, ?_⟩
      · rw [he₃.var _ (by frame_tac)]
        exact hv5'
      · have h8 : ρ₃.var (v + 8) = j := (he₃.var _ (by frame_tac)).trans hv8
        rw [h8, hk8, h12, h12']
        omega
  · -- the exit
    rintro k ρ ⟨j, hj, hEρ, hfρ, hcost, hcase⟩ hgo
    have hD : ∑ i ∈ range j, ∑ x ∈ batchSet X c i, deg X x ≤ 2 * es.length := by
      rw [hm]
      exact sum_batch_deg_le X c j
    have hS : ∑ i ∈ range j, R i ≤ ∑ i ∈ range (b n), R i :=
      sum_le_sum_of_subset (range_subset_range.2 hj)
    refine ⟨by omega, hfρ, ?_⟩
    rcases hcase with ⟨h12, hPρ, hag, hlog, h5⟩ | ⟨-, h5, hne⟩
    · have hjb : j = b n := by
        by_contra h
        have hlt : j < b n := by omega
        simp only [hlt, ↓reduceIte] at h12
        rw [h12] at hgo
        exact absurd hgo one_ne_zero
      subst hjb
      exact Or.inl ⟨h5 rfl, hag, hPρ, hlog⟩
    · exact Or.inr ⟨h5, hne⟩
  · -- the start
    set σ₁ := σ.setVar (v + 12) (if 0 < b n then 1 else 0) with hσ₁
    have he₁ : Ext (· = v + 12) (fun _ => False) [] 0 σ σ₁ := ext_setVar _ _ _
    have hf₁ : Fr 5 True v d σ σ₁ :=
      Fr.of_ext he₁ (by rintro x rfl; simp only [win]; omega) (fun B hB => hB.elim) rfl
        (fun B => rfl)
    have h12 : σ₁.var (v + 12) = 1 := by simp [hσ₁]; omega
    refine ⟨0, Nat.zero_le _, hE.of_fr hf₁ (by omega), hf₁, by rw [h12]; simp,
      Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [hσ₁]
    · exact hP.of_ext he₁ (fun i h1 h2 => by frame_tac) (fun i h1 h2 => not_false)
    · exact fun k hk => absurd hk (Nat.not_lt_zero k)
    · exact fun k hk => absurd hk (Nat.not_lt_zero k)
    · exact fun h => absurd h (by omega)

end GraphLinear.Dense
