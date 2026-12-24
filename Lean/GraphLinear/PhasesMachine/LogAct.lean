import GraphLinear.PhasesMachine.Code
import GraphLinear.PhasesMachine.Words

/-!
# The log of `(u, h)` and the histogram of an empty phase

The written glue `logAct` stores `u` and `h` into the log at `pos` and `pos + 1` and compares
them with the reference log; `emptyHist` stores the count `0` at `pos` and compares it. Both
multiply the flag `ok` by the results of the comparisons, so they need `ok` to be a word: the
contracts assume `ok ≤ 1` (when `ok` is not a word and a comparison passes, the product is not
a word and the multiplication faults).
-/

namespace GraphLinear.PhasesMachine

open Structured BlocksMachine
open scoped Classical

namespace LogAct

/-- Writing `x` at the end of a prefix extends the prefix by `x`. -/
theorem prefix_set {P L : List ℕ} {x : ℕ} (hP : P <+: L) (hl : P.length < L.length) :
    P ++ [x] <+: L.set P.length x := by
  obtain ⟨r, rfl⟩ := hP
  cases r with
  | nil => simp at hl
  | cons a r => exact ⟨r, by simp⟩

/-- A word at a position of a list. -/
theorem at_cons_iff {L : List ℕ} {p x : ℕ} {W : List ℕ} :
    At L p (x :: W) ↔ L[p]? = some x ∧ At L (p + 1) W := by
  unfold At
  by_cases hp : p < L.length
  · rw [List.drop_eq_getElem_cons hp, List.cons_prefix_cons, List.getElem?_eq_getElem hp]
    simp [eq_comm]
  · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]
    simp

/-- One word at a position. -/
theorem at_one_iff {L : List ℕ} {p x : ℕ} : At L p [x] ↔ L[p]? = some x := by
  rw [at_cons_iff]
  simp [At]

/-- Two words at a position. -/
theorem at_two_iff {L : List ℕ} {p x y : ℕ} :
    At L p [x, y] ↔ L[p]? = some x ∧ L[p + 1]? = some y := by
  rw [at_cons_iff, at_one_iff]

/-- A store into an array of the written set stays inside a frame. -/
theorem fr_set {W B : ℕ → Prop} {σ ρ : HState} (h : Fr W B σ ρ) {A : ℕ} (hA : B A)
    (i x : ℕ) : Fr W B σ (ρ.setArr A ((ρ.arr A).set i x)) :=
  h.trans ⟨fun _ _ => rfl, fun C hC => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · exact absurd (by subst e; exact hA) hC
      · rfl, fun C => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · subst e; simp
      · rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A new content of the same length for an array of the written set stays inside a frame. -/
theorem fr_setArr {W B : ℕ → Prop} {σ ρ : HState} (h : Fr W B σ ρ) {A : ℕ} (hA : B A)
    (L : List ℕ) (hL : L.length = (ρ.arr A).length) : Fr W B σ (ρ.setArr A L) :=
  h.trans ⟨fun _ _ => rfl, fun C hC => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · exact absurd (by subst e; exact hA) hC
      · rfl, fun C => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · subst e; exact hL
      · rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two words written after a prefix. -/
theorem prefix_set_two {P L : List ℕ} {x y : ℕ} (hP : P <+: L) (hl : P.length + 1 < L.length) :
    P ++ [x, y] <+: (L.set P.length x).set (P.length + 1) y := by
  have h₁ := prefix_set (x := x) hP (by omega)
  have h₂ := prefix_set (x := y) h₁ (by simp; omega)
  simpa using h₂

/-- The comparison of a loaded cell. -/
theorem getD_eq_iff {L : List ℕ} {p x : ℕ} (hp : p < L.length) :
    L[p]?.getD 0 = x ↔ L[p]? = some x := by
  rw [List.getElem?_eq_getElem hp]
  simp

end LogAct

open LogAct

/-- **The histogram of an empty phase** (written): the count `0` is written into the log at
`pos` and compared with the reference log at `pos`; `pos := pos + 1`; six operations. -/
theorem emptyHist_wp_of_le_one {w v d dref pos : ℕ} {σ : HState} (hp : σ.var (v + 200) = pos)
    (h1 : σ.var (v + 204) = 1) (hok : σ.var (v + 5) ≤ 1)
    (_hdr : dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref)
    (hl : pos + 1 ≤ (σ.arr (d + 100)).length) (hlr : pos + 1 ≤ (σ.arr (dref + 100)).length)
    (hw : pos + 1 < 2 ^ w) :
    WP w (emptyHist v d dref) (fun c τ => c ≤ 6 ∧ Wrote σ τ d pos [0] ∧
      τ.var (v + 200) = pos + 1 ∧
      τ.var (v + 5) = σ.var (v + 5) * (if At (τ.arr (dref + 100)) pos [0] then 1 else 0) ∧
      Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206 ∨ x = v + 207)
        (· = d + 100) σ τ) σ := by
  unfold emptyHist
  simp only [wp_seq, wp_alu, wp_const, wp_load, wp_store, Machine.AluOp.eval,
    HState.setVar_apply]
  simp [hp, h1]
  generalize hR : (if dref = d then (σ.arr (d + 100)).set pos 0 else σ.arr (dref + 100)) = R
  have hRl : pos < R.length := by
    rw [← hR]
    split_ifs
    · rw [List.length_set]; omega
    · omega
  refine ⟨by omega, hRl, by split_ifs <;> omega, by split_ifs <;> omega, hw, ?_, ?_, ?_⟩
  · intro P hP hpre
    simp only [HState.setVar_arr, HState.setArr_arr]
    rw [← hP]
    exact prefix_set hpre (by omega)
  · rw [at_one_iff, ← getD_eq_iff hRl]
    split_ifs <;> rfl
  · have f₀ := fr_set (Fr.setVar (W := fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨
      x = v + 206 ∨ x = v + 207) (B := (· = d + 100)) σ (x := v + 207) (by simp) 0)
      (A := d + 100) rfl pos 0
    exact (((f₀.trans (Fr.setVar _ (Or.inr (Or.inr (Or.inl rfl))) _)).trans
      (Fr.setVar _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _)).trans
      (Fr.setVar _ (Or.inl rfl) _)).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _)

/-- **The log of `(u, h)`** (written): `u` and `h` are written into the log at `pos` and
`pos + 1` and compared with the reference log there; `pos := pos + 2`; ten operations. -/
theorem logAct_wp_of_le_one {w v d dref pos u h : ℕ} {σ : HState} (hu : σ.var (v + 1000) = u)
    (hh : σ.var (v + 1001) = h) (hp : σ.var (v + 200) = pos) (h1 : σ.var (v + 204) = 1)
    (hok : σ.var (v + 5) ≤ 1) (hdr : dref = d ∨ dref + 2000 ≤ d ∨ d + 2000 ≤ dref)
    (hl : pos + 2 ≤ (σ.arr (d + 100)).length) (hlr : pos + 2 ≤ (σ.arr (dref + 100)).length)
    (hw : pos + 2 < 2 ^ w) :
    WP w (logAct v d dref) (fun c τ => c ≤ 10 ∧ Wrote σ τ d pos [u, h] ∧
      τ.var (v + 200) = pos + 2 ∧
      τ.var (v + 5) = σ.var (v + 5) * (if At (τ.arr (dref + 100)) pos [u, h] then 1 else 0) ∧
      Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206) (· = d + 100) σ τ)
      σ := by
  unfold logAct
  simp only [wp_seq, wp_alu, wp_load, wp_store, Machine.AluOp.eval, HState.setVar_apply]
  have hW : ∀ τ : HState, τ.arr (d + 100) = ((σ.arr (d + 100)).set pos u).set (pos + 1) h →
      Wrote σ τ d pos [u, h] := by
    intro τ hτ P hP hpre
    rw [hτ, ← hP]
    exact prefix_set_two hpre (by omega)
  have hF : ∀ a b c e f g : ℕ, Fr (fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨ x = v + 206)
      (· = d + 100) σ ((((((((((σ.setArr (d + 100) ((σ.arr (d + 100)).set pos u)).setVar
        (v + 205) a).setVar (v + 206) b).setVar (v + 5) c).setVar (v + 200) (pos + 1)).setArr
        (d + 100) (((σ.arr (d + 100)).set pos u).set (pos + 1) h)).setVar (v + 205) e).setVar
        (v + 206) f).setVar (v + 5) g).setVar
        (v + 200) (pos + 1 + 1)) := by
    intro a b c e f g
    have f₀ := fr_setArr (Fr.refl (W := fun x => x = v + 5 ∨ x = v + 200 ∨ x = v + 205 ∨
      x = v + 206) (B := (· = d + 100)) σ) (A := d + 100) rfl ((σ.arr (d + 100)).set pos u)
      (by simp)
    have f₁ := (((f₀.trans (Fr.setVar _ (Or.inr (Or.inr (Or.inl rfl))) a)).trans
      (Fr.setVar _ (Or.inr (Or.inr (Or.inr rfl))) b)).trans
      (Fr.setVar _ (Or.inl rfl) c)).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) (pos + 1))
    have f₂ := fr_setArr f₁ (A := d + 100) rfl (((σ.arr (d + 100)).set pos u).set (pos + 1) h)
      (by simp)
    exact (((f₂.trans (Fr.setVar _ (Or.inr (Or.inr (Or.inl rfl))) e)).trans
      (Fr.setVar _ (Or.inr (Or.inr (Or.inr rfl))) f)).trans
      (Fr.setVar _ (Or.inl rfl) g)).trans (Fr.setVar _ (Or.inr (Or.inl rfl)) _)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hok' : σ.var (v + 5) < 2 ^ w := by omega
  rcases hdr with rfl | hdr
  · have e₁ : ((σ.arr (dref + 100)).set pos u)[pos]? = some u :=
      List.getElem?_set_self (by omega)
    have e₂ : (((σ.arr (dref + 100)).set pos u).set (pos + 1) h)[pos + 1]? = some h :=
      List.getElem?_set_self (by simp; omega)
    have e₃ : (((σ.arr (dref + 100)).set pos u).set (pos + 1) h)[pos]? = some u := by
      rw [List.getElem?_set_ne (by omega), e₁]
    have hA : At (((σ.arr (dref + 100)).set pos u).set (pos + 1) h) pos [u, h] :=
      at_two_iff.2 ⟨e₃, e₂⟩
    simp [hp, h1, hu, hh, e₁, e₂, hA]
    exact ⟨by omega, hw0, hok', by omega, by omega, hw0, hok', by omega, hW _ (by simp),
      hF _ _ _ _ _ _⟩
  · have hne : dref ≠ d := by omega
    simp [hp, h1, hu, hh, hne]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
      by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
      hW _ (by simp), ?_, hF _ _ _ _ _ _⟩
    rw [at_two_iff, ← getD_eq_iff (by omega), ← getD_eq_iff (by omega)]
    by_cases a : (σ.arr (dref + 100))[pos]?.getD 0 = u <;>
      by_cases b : (σ.arr (dref + 100))[pos + 1]?.getD 0 = h <;> simp [a, b]

end GraphLinear.PhasesMachine
