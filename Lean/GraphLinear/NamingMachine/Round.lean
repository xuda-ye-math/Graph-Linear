import GraphLinear.NamingMachine.Frames
import GraphLinear.Naming.Charge
import GraphLinear.Naming.Threshold

/-!
# One round of the naming procedure on the word RAM

Algorithm batches, one round: unless the run has declined, the pair of the round is loaded from
`SCH`, the prefix and the send are run (`round_wp`, from the contracts of the prefix and of the
send). The state of the run after `k` rounds is `RunInv k`.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- The state of the run on the machine after `k` rounds: the flag is `0` after a decline,
otherwise `1`, and the state is on the machine with the invariant of the states. -/
def RunInv (v d : ℕ) (X : Graph n) (N : ℕ) (W : Finset (Fin n)) (P₀ : Naming.Cells n) (k : ℕ)
    (σ : HState) : Prop :=
  match Naming.runTo X N W P₀ k with
  | none => σ.var (v + 4) = 0
  | some st => σ.var (v + 4) = 1 ∧ StAt v d st σ ∧ Naming.Inv W st

/-- The variables written by a round. -/
def RoundVar (v x : ℕ) : Prop :=
  x = v + 4 ∨ x = v + 24 ∨ x = v + 25 ∨ x = v + 28 ∨ x = v + 29 ∨ v + 33 ≤ x ∧ x < v + 200

/-- The arrays written by a round. -/
def RoundArr (d B : ℕ) : Prop := d + 23 ≤ B ∧ B ≤ d + 26 ∨ d + 30 ≤ B ∧ B < d + 100

theorem runInv_succ_none {v d N k : ℕ} {X : Graph n} {W : Finset (Fin n)}
    {P₀ : Naming.Cells n} {σ : HState} (hk : k < (schedule N).length)
    (h : Naming.runTo X N W P₀ k = none) (hf : σ.var (v + 4) = 0) :
    RunInv v d X N W P₀ (k + 1) σ := by
  unfold RunInv
  rw [Naming.runTo_succ X N W P₀ hk, h]
  exact hf

theorem RunInv.of_frm {v d N k : ℕ} {X : Graph n} {W : Finset (Fin n)} {P₀ : Naming.Cells n}
    {σ τ : HState} {V As : ℕ → Prop} (h : RunInv v d X N W P₀ k σ) (hf : Frm V As σ τ)
    (hV : ¬ V (v + 4) ∧ ¬ V (v + 24) ∧ ¬ V (v + 25))
    (hA : ¬ As (d + 23) ∧ ¬ As (d + 25) ∧ ¬ As (d + 26)) : RunInv v d X N W P₀ k τ := by
  unfold RunInv at h ⊢
  rcases hr : Naming.runTo X N W P₀ k with _ | st
  · rw [hr] at h
    exact (hf.ext.var _ hV.1).trans h
  · rw [hr] at h
    exact ⟨(hf.ext.var _ hV.1).trans h.1, h.2.1.of_frm hf hV.2 hA, h.2.2⟩

theorem wp_loadPair {w t v d k h r : ℕ} {Q : ℕ → HState → Prop} {σ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hkv : σ.var (v + 31) = k) (hone : σ.var (t + 4) = 1)
    (hw : 2 * k + 1 < 2 ^ w) (hl : 2 * k + 1 < (σ.arr (d + 28)).length)
    (h1 : (σ.arr (d + 28))[2 * k]? = some h) (h2 : (σ.arr (d + 28))[2 * k + 1]? = some r)
    (hQ : Q 4 ((((σ.setVar (v + 33) (2 * k)).setVar (v + 28) h).setVar (v + 34)
      (2 * k + 1)).setVar (v + 29) r)) :
    WP w (loadPair t v d) Q σ := by
  have e1 : t + 4 ≠ v + 33 := by omega
  have e2 : t + 4 ≠ v + 28 := by omega
  have ek : k + k = 2 * k := by ring
  rw [loadPair, wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, hkv, ek]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_load]
  simp only [HState.setVar_arr, HState.setVar_apply, ↓reduceIte, h1, Option.getD_some]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_apply, e1, e2, ↓reduceIte, hone,
    show v + 33 ≠ v + 28 by omega]
  refine ⟨by omega, ?_⟩
  rw [wp_load]
  simp only [HState.setVar_arr, HState.setVar_apply, ↓reduceIte, h2, Option.getD_some]
  refine ⟨by omega, ?_⟩
  exact hQ

/-- **One round** (proved from the contracts of the prefix and of the send): unless the run
has declined, the pair of round `k` is loaded, the prefix and the send are run; the state of the
run after `k + 1` rounds results, at the charge `600 · roundCost k + 1`. -/
theorem round_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d n r N k : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {W : Finset (Fin n)} {P₀ : Naming.Cells n} {σ : HState}
    (hI : Ins w t a v d n X es r σ) (hB : BCtx v d N σ) (hN : N ≤ n) (hW : #W ≤ N)
    (hk : k < (schedule N).length) (hkv : σ.var (v + 31) = k)
    (hseen : σ.arr (d + 24) = List.replicate n 0) (hum : UmIn d W σ)
    (hR : RunInv v d X N W P₀ k σ) :
    WP w (P.round t a v d) (fun c τ => c ≤ 600 * roundCost X N W P₀ k + 1 ∧
      RunInv v d X N W P₀ (k + 1) τ ∧ τ.arr (d + 24) = List.replicate n 0 ∧ UmIn d W τ ∧
      Frm (RoundVar v) (RoundArr d) σ τ) σ := by
  have hsep := hI.sep
  have hone : σ.var (t + 4) = 1 := hI.rows.var_one
  have hw := hI.words
  unfold RunInv at hR
  rcases hrun : Naming.runTo X N W P₀ k with _ | st
  · rw [hrun] at hR
    rw [Procs.round]
    refine wp_ite_of_eq hR ?_
    rw [wp_skip]
    refine ⟨by omega, runInv_succ_none hk hrun hR, hseen, hum, Frm.refl σ⟩
  · rw [hrun] at hR
    obtain ⟨hfl, ⟨ls, hst⟩, hinv⟩ := hR
    have hlen := Naming.schedule_length hB.large
    have hL : Nat.log 2 N ≤ N := (Nat.log_lt_self 2 (by
      have := large_N hB.large; omega)).le
    have hn2 : 4 * n + 4 < 2 ^ w := by have := hw.2.1; nlinarith
    -- the pair of round `k`
    set p := (schedule N)[k] with hp
    have hsch := hB.sch
    have hget : ∀ i, i < 2 * (schedule N).length →
        (σ.arr (d + 28))[i]? = (schedVals N)[i]? := fun i hi => by
      rw [← hsch, List.getElem?_take_of_lt hi]
    have hp1 : (schedVals N)[2 * k]? = some p.1 := by
      rw [schedVals, (getElem?_pairs _ k).1, List.getElem?_eq_getElem hk]; rfl
    have hp2 : (schedVals N)[2 * k + 1]? = some p.2 := by
      rw [schedVals, (getElem?_pairs _ k).2, List.getElem?_eq_getElem hk]; rfl
    rw [Procs.round]
    refine wp_ite_of_ne (by rw [hfl]; exact one_ne_zero) ?_
    rw [wp_seq]
    refine wp_loadPair hsep.1 hkv hone (by omega) (by rw [hB.lenSch]; omega)
      ((hget _ (by omega)).trans hp1) ((hget _ (by omega)).trans hp2) ?_
    set σ₁ := (((σ.setVar (v + 33) (2 * k)).setVar (v + 28) p.1).setVar (v + 34)
      (2 * k + 1)).setVar (v + 29) p.2 with hσ₁
    have hf₁ : Frm (fun x => x = v + 33 ∨ x = v + 28 ∨ x = v + 34 ∨ x = v + 29)
        (fun _ => False) σ σ₁ :=
      ((((Frm.refl σ).setVar (Or.inl rfl) _).setVar (Or.inr (Or.inl rfl)) _).setVar
        (Or.inr (Or.inr (Or.inl rfl))) _).setVar (Or.inr (Or.inr (Or.inr rfl))) _
    have nV₁ : ∀ i, i < 28 ∨ (29 < i ∧ i < 33) ∨ 34 < i →
        ¬ (v + i = v + 33 ∨ v + i = v + 28 ∨ v + i = v + 34 ∨ v + i = v + 29) := by
      intro i hi h; omega
    have hI₁ := hI.of_frm hf₁ (fun x hx => by simp only [RoutVar]; omega) (fun B hB => hB.elim)
    have hB₁ := hB.of_frm hf₁ ⟨nV₁ 20 (by omega), nV₁ 23 (by omega), nV₁ 26 (by omega),
      nV₁ 27 (by omega)⟩ ⟨not_false, not_false⟩
    have hst₁ := hst.of_frm hf₁ ⟨nV₁ 24 (by omega), nV₁ 25 (by omega)⟩
      ⟨not_false, not_false, not_false⟩
    have hv28 : σ₁.var (v + 28) = p.1 := by simp [hσ₁]
    have hv29 : σ₁.var (v + 29) = p.2 := by simp [hσ₁]
    have hlq : ls.length = st.Q.length := by rw [← hst.cells, length_toCells]
    have hcost : roundCost X N W P₀ k = stepCost X N st p := by
      simp [roundCost, hrun, hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hsucc : Naming.runTo X N W P₀ (k + 1) = Naming.round X N st p := by
      rw [Naming.runTo_succ X N W P₀ hk, hrun]; rfl
    rw [wp_seq]
    refine (hC.prefixStep w t a v d n r N p.1 p.2 X es st ls σ₁ hI₁ hB₁ hst₁ hN hv28
      hv29).mono fun c₂ σ₂ ⟨hc₂, hfl₂, hpre₂, hf₂⟩ => ?_
    have hf₁₂ := hf₁.trans hf₂
    have hseen₂ : σ₂.arr (d + 24) = List.replicate n 0 := by
      rw [hf₁₂.ext.arr _ (by simp)]; exact hseen
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · rw [hS] at hfl₂
      refine wp_ite_of_eq (by simpa using hfl₂) ?_
      rw [wp_skip]
      have hc : stepCost X N st p = st.Q.length + 1 := by simp [stepCost, hS]
      have hum₂ : UmIn d W σ₂ := fun x hx => by
        rw [hf₁₂.ext.arr _ (by simp)]; exact hum x hx
      refine ⟨by rw [hcost, hc]; omega, ?_, hseen₂, hum₂, hf₁₂.mono (fun x hx => by
        simp only [RoundVar]; omega) (fun B hB => by simp at hB)⟩
      unfold RunInv
      rw [hsucc, Naming.round, hS]
      simpa using hfl₂
    · rw [hS] at hfl₂
      have hI₂ := hI₁.of_frm hf₂ (fun x hx => by simp only [RoutVar]; omega) (fun B hB => hB.elim)
      have hB₂ := hB₁.of_frm hf₂ ⟨by omega, by omega, by omega, by omega⟩ ⟨not_false, not_false⟩
      have hst₂ := hst₁.of_frm hf₂ ⟨by omega, by omega⟩ ⟨not_false, not_false, not_false⟩
      refine wp_ite_of_ne (by simp at hfl₂; rw [hfl₂]; exact one_ne_zero) ?_
      refine (hSend w t a v d n r N p.1 p.2 X es W st ls S σ₂ hI₂ hB₂ hst₂ hinv hW hN
        hseen₂ hS (hpre₂ S hS)).mono fun c₃ σ₃ ⟨hc₃, hfl₃, hst₃, hseen₃, hum₃, hf₃⟩ => ?_
      have hc : stepCost X N st p = st.Q.length + 1 + sendWork X S := by simp [stepCost, hS]
      refine ⟨by rw [hcost, hc]; omega, ?_, hseen₃,
        fun x hx => hum₃ x fun h => hx (hinv.subset h), (hf₁₂.trans hf₃).mono (fun x hx => by
        simp only [RoundVar]; omega) (fun B hB => by simp only [RoundArr]; simp at hB; omega)⟩
      unfold RunInv
      rw [hsucc, Naming.round, hS, Option.bind_some]
      rcases hs : Naming.send X N st.U S with _ | st'
      · rw [hs] at hfl₃
        simpa using hfl₃
      · rw [hs] at hfl₃
        refine ⟨by simpa using hfl₃, hst₃ st' hs,
          Naming.round_inv (G := X) (N := N) (p := p) hinv ?_⟩
        rw [Naming.round, hS]
        exact hs

end GraphLinear.NamingMachine
