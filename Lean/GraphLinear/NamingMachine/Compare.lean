import GraphLinear.NamingMachine.Frames
import GraphLinear.Naming.SidesInputs

/-!
# The comparison of the compared data and the output of the naming

The compared data of a run are in the cells `1`, `2` of the log `d + 7` (`DataAt`, after the
cell `0` holding `1`, as in the recorded data of the second procedure); `compare_wp`: `ok = 1`
exactly when the data of the run equal the compared data, in both modes. `NOut` is the output of
the naming in the block.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK
  sidesData_isSome)

open scoped Classical

variable {n : ℕ}

/-- The own data are readable in the log: `1` in the cell `0`, the data in the cells `1`,
`2`. -/
def DataAt (d : ℕ) (X : Graph n) (σ : HState) : Prop :=
  ∀ p : ℕ × ℕ, sidesData X = some p → (σ.arr (d + 7))[0]? = some 1 ∧
    (σ.arr (d + 7))[1]? = some p.1 ∧ (σ.arr (d + 7))[2]? = some p.2

theorem RecIn.of_data {v d : ℕ} {X : Graph n} {σ : HState} (hf : σ.var (v + 4) =
    if (sidesData X).isSome then 1 else 0) (hd : DataAt d X σ) : RecIn v d (sidesData X) σ :=
  ⟨hf, fun p hp => (hd p hp).2⟩

/-- **The comparison** (proved): `ok = 1` exactly when the data of the run equal the compared
data, in both modes. -/
theorem compare_wp {w v d vref dref : ℕ} {X : Graph n} {R : Option (ℕ × ℕ)} {σ : HState}
    (hw : 2 < 2 ^ w) (hM : RefMode v d vref dref X R σ)
    (hfl : σ.var (v + 4) = if (sidesData X).isSome then 1 else 0) (hd : DataAt d X σ) :
    WP w (compare v d vref dref) (fun c τ => c ≤ 12 ∧
      τ.var (v + 5) = (if sidesData X = R then 1 else 0) ∧
      Frm (fun x => x = v + 5 ∨ v + 40 ≤ x ∧ x < v + 46) (fun _ => False) σ τ) σ := by
  -- the compared data in either mode
  have hR : RecIn vref dref R σ ∧ (vref = v ∨ vref + 200 ≤ v ∨ v + 200 ≤ vref) := by
    rcases hM with ⟨rfl, rfl, rfl⟩ | ⟨h1, -, h3⟩
    · exact ⟨RecIn.of_data hfl hd, Or.inl rfl⟩
    · exact ⟨h3, Or.inr h1⟩
  obtain ⟨⟨hRf, hRd⟩, -⟩ := hR
  have hf5 : ∀ (y : ℕ), Frm (fun x => x = v + 5 ∨ v + 40 ≤ x ∧ x < v + 46) (fun _ => False) σ
      (σ.setVar (v + 5) y) := fun y => (Frm.refl σ).setVar (Or.inl rfl) y
  rw [compare, wp_seq, wp_alu]
  simp only [Machine.AluOp.eval]
  refine ⟨by split_ifs <;> omega, ?_⟩
  rcases hs : sidesData X with _ | p <;> rcases hr : R with _ | q
  · have e : σ.var (v + 4) = σ.var (vref + 4) := by rw [hfl, hRf, hs, hr]
    refine wp_ite_of_ne (by simp [e]) ?_
    refine wp_ite_of_eq (by simp [hfl, hs]) ?_
    rw [wp_skip]
    exact ⟨by omega, by simp [e], hf5 _⟩
  · have e : σ.var (v + 4) ≠ σ.var (vref + 4) := by rw [hfl, hRf, hs, hr]; simp
    refine wp_ite_of_eq (by simp [e]) ?_
    rw [wp_skip]
    exact ⟨by omega, by simp [e], hf5 _⟩
  · have e : σ.var (v + 4) ≠ σ.var (vref + 4) := by rw [hfl, hRf, hs, hr]; simp
    refine wp_ite_of_eq (by simp [e]) ?_
    rw [wp_skip]
    exact ⟨by omega, by simp [e], hf5 _⟩
  · have e : σ.var (v + 4) = σ.var (vref + 4) := by rw [hfl, hRf, hs, hr]; simp
    obtain ⟨-, h0, h1⟩ := hd p hs
    obtain ⟨g0, g1⟩ := hRd q hr
    have l1 : 2 < (σ.arr (d + 7)).length := (List.getElem?_eq_some_iff.1 h1).1
    have l2 : 2 < (σ.arr (dref + 7)).length := (List.getElem?_eq_some_iff.1 g1).1
    refine wp_ite_of_ne (by simp [e]) ?_
    refine wp_ite_of_ne (by simp [hfl, hs]) ?_
    simp only [wp_seq, wp_const, wp_load, wp_alu, HState.setVar_apply, HState.setVar_arr,
      Machine.AluOp.eval, add_right_inj, ↓reduceIte, h0, h1, g0, g1, Option.getD_some,
      Nat.reduceEqDiff]
    refine ⟨by omega, by omega, by omega, by omega, by split_ifs <;> omega, by omega, by omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by omega, ?_, ?_⟩
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      by_cases e1 : p1 = q1 <;> by_cases e2 : p2 = q2 <;> simp [e1, e2]
    · have hV : ∀ i, 40 ≤ i → i < 46 → (fun x => x = v + 5 ∨ v + 40 ≤ x ∧ x < v + 46) (v + i) :=
        fun i h1 h2 => Or.inr ⟨by omega, by omega⟩
      exact (((((((((hf5 _).setVar (hV 40 le_rfl (by omega)) _).setVar (hV 41 (by omega)
        (by omega)) _).setVar (hV 42 (by omega) (by omega)) _).setVar (hV 43 (by omega)
        (by omega)) _).setVar (hV 44 (by omega) (by omega)) _).setVar (hV 42 (by omega)
        (by omega)) _).setVar (hV 43 (by omega) (by omega)) _).setVar (hV 45 (by omega)
        (by omega)) _).setVar (Or.inl rfl) _

/-- The result of the naming in the block: the flag, the residual input, the compared data and
`ok`. -/
structure NOut (v d : ℕ) (X : Graph n) (R : Option (ℕ × ℕ)) (σ : HState) : Prop where
  flag : σ.var (v + 4) = if (sides X).isSome then 1 else 0
  named : ∀ I, sides X = some I → Dense.Named v d I σ
  data : DataAt d X σ
  ok : σ.var (v + 5) = if sidesData X = R then 1 else 0

theorem RefMode.of_frm {v d vref dref : ℕ} {X : Graph n} {R : Option (ℕ × ℕ)} {σ τ : HState}
    {V As : ℕ → Prop} (h : RefMode v d vref dref X R σ) (hf : Frm V As σ τ)
    (hV : ∀ x, V x → v ≤ x ∧ x < v + 200) (hA : ∀ B, As B → d ≤ B ∧ B < d + 100) :
    RefMode v d vref dref X R τ := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, ⟨?_, fun p hp => ?_⟩⟩
    · rw [hf.ext.var _ (fun h => by have := hV _ h; omega)]; exact h3.flag
    · rw [hf.ext.arr _ (fun h => by have := hA _ h; omega)]; exact h3.data p hp

theorem Named.of_frm {v d : ℕ} {I : Residual.Input n} {σ τ : HState} {V As : ℕ → Prop}
    (h : Dense.Named v d I σ) (hf : Frm V As σ τ) (hV : ¬ V (v + 6))
    (hA : ¬ As d ∧ ¬ As (d + 3) ∧ ¬ As (d + 4)) : Dense.Named v d I τ where
  nn := (hf.ext.var _ hV).trans h.nn
  names := by rw [hf.ext.arr _ hA.2.1]; exact h.names
  marks := (hf.ext.arr _ hA.2.2).trans h.marks
  cols := fun x hx => by rw [hf.ext.arr _ hA.1]; exact h.cols x hx

theorem NOut.free {v d : ℕ} {X : Graph n} {R : Option (ℕ × ℕ)} {σ : HState} {A : ℕ}
    (h : NOut v d X R σ) (hA : A ≠ d ∧ A ≠ d + 3 ∧ A ≠ d + 4 ∧ A ≠ d + 7) :
    NOut v d X R (σ.free A) where
  flag := by simpa using h.flag
  named := fun I hI =>
    ⟨by simpa using (h.named I hI).nn, by simpa [Ne.symm hA.2.1] using (h.named I hI).names,
      by simpa [Ne.symm hA.2.2.1] using (h.named I hI).marks,
      fun x hx => by simpa [Ne.symm hA.1] using (h.named I hI).cols x hx⟩
  data := fun p hp => by simpa [Ne.symm hA.2.2.2] using h.data p hp
  ok := by simpa using h.ok

end GraphLinear.NamingMachine
