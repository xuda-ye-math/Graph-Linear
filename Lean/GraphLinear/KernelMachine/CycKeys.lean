import GraphLinear.KernelMachine.CycDfs
import GraphLinear.Structured.ForLoop

/-!
# The flags and keys of the readings

`keysProg V NC one RES PICK KEY` reads, for every reading `i < C` (`C` in `NC`), the two ranks
`a = RES[2 i]` and `b = RES[2 i + 1]` of its candidate words and writes the flag `PICK[i]`
(`1` when `a ≤ b`) and the key `KEY[i] = min a b` (`keysProg_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines CycDfs

/-- One reading. -/
def keysBody (V one RES PICK KEY : ℕ) : Stmt :=
  .seq (.alu .add (V + 2) V V) <| .seq (.load (V + 3) RES (V + 2)) <|
  .seq (.alu .add (V + 2) (V + 2) one) <| .seq (.load (V + 4) RES (V + 2)) <|
  .seq (.alu .lt (V + 5) (V + 4) (V + 3)) <| .seq (.alu .sub (V + 6) one (V + 5)) <|
  .seq (.store PICK V (V + 6)) <| .seq (.alu .mul (V + 7) (V + 3) (V + 6)) <|
  .seq (.alu .mul (V + 8) (V + 4) (V + 5)) <| .seq (.alu .add (V + 7) (V + 7) (V + 8))
    (.store KEY V (V + 7))

/-- **The flags and keys** (variables `V, …, V + 8`). -/
def keysProg (V NC one RES PICK KEY : ℕ) : Stmt :=
  forLoop V NC (V + 1) one (keysBody V one RES PICK KEY)

variable {w : ℕ}

theorem CycKeys.keys_arith (a b : ℕ) :
    a * (1 - (if b < a then 1 else 0)) + b * (if b < a then 1 else 0) = min a b ∧
      1 - (if b < a then 1 else 0) = if a ≤ b then 1 else 0 := by
  by_cases h : b < a
  · simp [h, min_eq_right h.le, not_le.2 h]
  · simp [h, not_lt.1 h]

set_option maxHeartbeats 1000000 in
/-- **The contract of the flags and keys.** -/
theorem keysProg_wp {V NC one RES PICK KEY C : ℕ} {g : ℕ → ℕ} {σ : HState}
    (hd : [RES, PICK, KEY].Nodup) (hRES : σ.arr RES = tab (2 * C) g)
    (hPl : (σ.arr PICK).length = C) (hKl : (σ.arr KEY).length = C) (hg : ∀ i < 2 * C, g i < 2 ^ w)
    (hNC : σ.var NC = C) (h1 : σ.var one = 1) (hvars : ∀ x ∈ [NC, one], x < V ∨ V + 8 < x)
    (hw : 2 * C + 1 < 2 ^ w) :
    WP w (keysProg V NC one RES PICK KEY) (fun c τ =>
      c ≤ 17 * C + 3 ∧
      τ.arr PICK = tab C (fun i => if g (2 * i) ≤ g (2 * i + 1) then 1 else 0) ∧
      τ.arr KEY = tab C (fun i => min (g (2 * i)) (g (2 * i + 1))) ∧
      Keeps (fun x => V ≤ x ∧ x ≤ V + 8) (fun X => X = PICK ∨ X = KEY) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hRP, hRK⟩, hPK, -⟩ := hd
  have hA : ∀ x, (keysBody V one RES PICK KEY).Assigns x → V + 2 ≤ x ∧ x ≤ V + 8 := by
    intro x hx
    simp only [keysBody, Stmt.Assigns, or_false, false_or] at hx
    omega
  refine forLoop_wp_const C (fun i ρ =>
      (ρ.arr PICK).take i = tab i (fun i => if g (2 * i) ≤ g (2 * i + 1) then 1 else 0) ∧
      (ρ.arr KEY).take i = tab i (fun i => min (g (2 * i)) (g (2 * i + 1))) ∧
      (ρ.arr PICK).length = C ∧ (ρ.arr KEY).length = C ∧
      Keeps (fun x => V ≤ x ∧ x ≤ V + 8) (fun X => X = PICK ∨ X = KEY) σ ρ ∧
      ρ.live = σ.live ∧ ρ.used = σ.used) 14 (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun h => by have := hA V h; omega) (fun h => by have := hA NC h; omega)
    (fun h => by have := hA one h; omega) hNC h1 (by omega)
    (fun i ρ v ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨by simpa using a1, by simpa using a2,
      by simpa using a3, by simpa using a4, a5.setVar ⟨le_rfl, by omega⟩ v, by simpa using a6,
      by simpa using a7⟩)
    (fun i ρ v ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨by simpa using a1, by simpa using a2,
      by simpa using a3, by simpa using a4, a5.setVar ⟨by omega, by omega⟩ v, by simpa using a6,
      by simpa using a7⟩)
    ⟨by simp, by simp, hPl, hKl, Keeps.refl σ, rfl, rfl⟩ ?_ ?_
  · rintro i ρ hi ⟨a1, a2, a3, a4, a5, a6, a7⟩ hV _ h1'
    have hR' : ρ.arr RES = tab (2 * C) g := by
      rw [a5.arr RES (by rintro (h | h) <;> contradiction), hRES]
    have q : (one = V + 2) = False ∧ (one = V + 3) = False ∧ (one = V + 4) = False ∧
        (one = V + 5) = False ∧ (one = V + 6) = False ∧ (one = V + 7) = False ∧
        (one = V + 8) = False := by
      refine ⟨eq_false ?_, eq_false ?_, eq_false ?_, eq_false ?_, eq_false ?_, eq_false ?_,
        eq_false ?_⟩ <;> omega
    obtain ⟨q2, q3, q4, q5, q6, q7, q8⟩ := q
    have hga := hg (2 * i) (by omega)
    have hgb := hg (2 * i + 1) (by omega)
    obtain ⟨k1, k2⟩ := CycKeys.keys_arith (g (2 * i)) (g (2 * i + 1))
    have k3 : (g (2 * i) * if g (2 * i) ≤ g (2 * i + 1) then 1 else 0) +
        (g (2 * i + 1) * if g (2 * i + 1) < g (2 * i) then 1 else 0) =
        min (g (2 * i)) (g (2 * i + 1)) := by rw [← k2]; exact k1
    wp_simp [keysBody, hV, hR', h1', q2, q3, q4, q5, q6, q7, q8, getD_tab g
      (show 2 * i < 2 * C by omega), getD_tab g (show 2 * i + 1 < 2 * C by omega),
      show i + i = 2 * i by ring, hRP, hRK, Ne.symm hRP, Ne.symm hRK, hPK, Ne.symm hPK, a3, a4, k1,
      k2, k3]
    refine ⟨by omega, by simp; omega, by omega, by simp; omega, by split_ifs <;> omega,
      by split_ifs <;> omega, hi, by split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega,
      by split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega, by omega, hi, by omega,
      ?_, ?_, ?_, ?_⟩
    · rw [take_set_succ (by omega), a1, tab_succ]
    · rw [take_set_succ (by omega), a2, tab_succ]
    · have kw : ∀ x, V + 2 ≤ x → x ≤ V + 8 → V ≤ x ∧ x ≤ V + 8 := fun x h h' => ⟨by omega, h'⟩
      exact ((((((((((a5.setVar (kw _ le_rfl (by omega)) _).setVar (kw _ (by omega) (by omega))
        _).setVar (kw _ le_rfl (by omega)) _).setVar (kw _ (by omega) (by omega)) _).setVar
        (kw _ (by omega) (by omega)) _).setVar (kw _ (by omega) (by omega)) _).setArr
        (Or.inl rfl) _).setVar (kw _ (by omega) (by omega)) _).setVar (kw _ (by omega) le_rfl)
        _).setVar (kw _ (by omega) (by omega)) _).setArr (Or.inr rfl) _
    · refine ⟨by simpa using a6, ?_⟩
      rw [HState.used_setArr _ (by simp [Ne.symm hPK])]
      simp only [HState.used_setVar]
      rw [HState.used_setArr _ (by simp)]
      simpa using a7
  · rintro k ρ hk ⟨a1, a2, a3, a4, a5, a6, a7⟩ - - - -
    refine ⟨by omega, ?_, ?_, a5, a6, a7⟩
    · rw [← a1, List.take_of_length_le (by omega)]
    · rw [← a2, List.take_of_length_le (by omega)]

end GraphLinear.KernelMachine
