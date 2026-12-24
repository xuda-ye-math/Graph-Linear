import GraphLinear.NamingMachine.Round

/-!
# The loop over the schedule and the names

Algorithm batches: all rounds of the schedule (`roundLoop_wp`, proved from `round_wp` with
the charge of the rounds `Naming.sum_roundCost_le`), then the final test and the names
(`batchesRun_wp`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- The variables written by the loop over the schedule. -/
def LoopVar (v x : ℕ) : Prop := RoundVar v x ∨ x = v + 31 ∨ x = v + 32

/-- **The loop over the schedule** (proved from `round_wp`): all rounds of the schedule run;
the state of the run after all rounds results; the cost is `600` times the charges of the
rounds plus `6` per round. -/
theorem roundLoop_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d n r N : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {W : Finset (Fin n)} {P₀ : Naming.Cells n} {σ : HState}
    (hI : Ins w t a v d n X es r σ) (hB : BCtx v d N σ) (hN : N ≤ n) (hW : #W ≤ N)
    (hseen : σ.arr (d + 24) = List.replicate n 0) (hum : UmIn d W σ)
    (hR : RunInv v d X N W P₀ 0 σ) :
    WP w (P.roundLoop t a v d) (fun c τ =>
      c ≤ 600 * ∑ k ∈ range (schedule N).length, roundCost X N W P₀ k +
        6 * (schedule N).length + 3 ∧
      RunInv v d X N W P₀ (schedule N).length τ ∧ τ.arr (d + 24) = List.replicate n 0 ∧
      UmIn d W τ ∧ Frm (LoopVar v) (RoundArr d) σ τ) σ := by
  have hs1 := hI.sep.1
  have hone : σ.var (t + 4) = 1 := hI.rows.var_one
  have hw := hI.words
  have hlen := Naming.schedule_length hB.large
  have hpos := Naming.schedule_length_pos N
  have hL : Nat.log 2 N ≤ N := (Nat.log_lt_self 2 (by have := large_N hB.large; omega)).le
  have hn2 : 4 * n + 4 < 2 ^ w := by have := hw.2.1; nlinarith
  set len := (schedule N).length with hlen_def
  have hlv : σ.var (v + 27) = len := hB.len
  rw [Procs.roundLoop, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  set σ₀ := σ.setVar (v + 31) 0 with hσ₀
  have hlv0 : σ₀.var (v + 27) = len := by simp [hσ₀, hlv]
  simp only [Machine.AluOp.eval, hlv0, show σ₀.var (v + 31) = 0 by simp [hσ₀], hpos,
    ↓reduceIte]
  refine ⟨by omega, ?_⟩
  set σ₁ := σ₀.setVar (v + 32) 1 with hσ₁
  have hf₁ : Frm (LoopVar v) (RoundArr d) σ σ₁ :=
    ((Frm.refl σ).setVar (Or.inr (Or.inl rfl)) _).setVar (Or.inr (Or.inr rfl)) _
  refine wp_loop (fun c ρ => ∃ j, j ≤ len ∧ ρ.var (v + 31) = j ∧
      ρ.var (v + 32) = (if j < len then 1 else 0) ∧ RunInv v d X N W P₀ j ρ ∧
      ρ.arr (d + 24) = List.replicate n 0 ∧ UmIn d W ρ ∧ Frm (LoopVar v) (RoundArr d) σ ρ ∧
      c ≤ 600 * ∑ k ∈ range j, roundCost X N W P₀ k + 6 * j)
    (fun ρ => (len - ρ.var (v + 31)) + ρ.var (v + 32)) ?_ ?_ ?_
  · rintro c ρ ⟨j, hj, hjv, hfv, hRj, hsj, humj, hfj, hcj⟩ hne
    have hjl : j < len := by
      by_contra hc
      simp only [hc, ↓reduceIte] at hfv
      exact hne hfv
    have hIj := hI.of_frm hfj (fun x hx => by
      simp only [LoopVar, RoundVar, RoutVar] at hx ⊢; omega)
      (fun B hB => by simp only [RoundArr, RoutArr] at hB ⊢; omega)
    have hBj := hB.of_frm hfj (by simp only [LoopVar, RoundVar]; omega)
      (by simp only [RoundArr]; omega)
    rw [wp_seq]
    refine (round_wp P hC hSend hIj hBj hN hW hjl hjv hsj humj hRj).mono
      fun c₁ ρ₁ ⟨hc₁, hR₁, hs₁, hum₁, hf₁'⟩ => ?_
    have hfj₁ := (hfj.trans hf₁').mono (fun x hx => hx.elim id (fun h => Or.inl h))
      (fun B hB => hB.elim id id)
    have hj₁ : ρ₁.var (v + 31) = j := by
      rw [hf₁'.ext.var _ (by simp only [RoundVar]; omega)]; exact hjv
    have hone₁ : ρ₁.var (t + 4) = 1 := by
      rw [hfj₁.ext.var _ (by simp only [LoopVar, RoundVar]; omega)]; exact hone
    have hlv₁ : ρ₁.var (v + 27) = len := by
      rw [hfj₁.ext.var _ (by simp only [LoopVar, RoundVar]; omega)]; exact hlv
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, hj₁, hone₁]
    refine ⟨by omega, ?_⟩
    rw [wp_alu]
    simp only [Machine.AluOp.eval, HState.setVar_apply, ↓reduceIte,
      show v + 27 ≠ v + 31 by omega, hlv₁]
    have hfs := (frm_setVar ρ₁ (v + 31) (j + 1)).trans (frm_setVar _ (v + 32)
      (if j + 1 < len then 1 else 0))
    refine ⟨by split_ifs <;> omega, ⟨j + 1, hjl, by simp, by simp,
      hR₁.of_frm hfs (by omega) (by simp), by simpa using hs₁, fun x hx => by simpa using hum₁ x hx,
      ((hfj₁.setVar (Or.inr (Or.inl rfl)) _).setVar (Or.inr (Or.inr rfl)) _), ?_⟩, ?_⟩
    · rw [sum_range_succ]
      omega
    · simp only [↓reduceIte, show v + 31 ≠ v + 32 by omega, hjv]
      split_ifs <;> omega
  · rintro c ρ ⟨j, hj, hjv, hfv, hRj, hsj, humj, hfj, hcj⟩ h0
    have hjl : j = len := by
      by_contra hc
      simp only [show j < len by omega, ↓reduceIte] at hfv
      rw [hfv] at h0
      exact one_ne_zero h0
    subst hjl
    exact ⟨by omega, hRj, hsj, humj, hfj⟩
  · refine ⟨0, Nat.zero_le _, by simp [hσ₁, hσ₀], by simp [hσ₁, hpos], ?_, by simpa [hσ₁, hσ₀]
      using hseen, fun x hx => by simpa [hσ₁, hσ₀] using hum x hx, hf₁, by simp⟩
    unfold RunInv at hR ⊢
    rcases h0 : Naming.runTo X N W P₀ 0 with _ | st
    · rw [h0] at hR
      simpa [hσ₁, hσ₀] using hR
    · rw [h0] at hR
      obtain ⟨hfl, hst, hinv⟩ := hR
      have hf₀ := (frm_setVar σ (v + 31) 0).trans (frm_setVar _ (v + 32) 1)
      exact ⟨by simpa [hσ₁, hσ₀] using hfl, hst.of_frm hf₀ (by omega) (by simp), hinv⟩

/-- The variables written by `Batches`. -/
def BatchVar (v x : ℕ) : Prop := x = v + 4 ∨ x = v + 6 ∨ v + 24 ≤ x ∧ x < v + 200

/-- The arrays written by `Batches`. -/
def BatchArr (d B : ℕ) : Prop :=
  B = d + 3 ∨ B = d + 4 ∨ d + 23 ≤ B ∧ B ≤ d + 28 ∨ d + 30 ≤ B ∧ B < d + 100

/-- **The rounds and the names** (proved from `roundLoop_wp` and the contract of the names):
after the tables, the run of all rounds and the final test; the names are appended. -/
theorem batchesRun_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d n r N : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {W : Finset (Fin n)} {P₀ : Naming.Cells n} {K : List (Fin n)}
    {σ : HState} (hI : Ins w t a v d n X es r σ) (hB : BCtx v d N σ) (hN : N ≤ n)
    (hWN : #W ≤ N) (hR : RunInv v d X N W P₀ 0 σ)
    (hseen : σ.arr (d + 24) = List.replicate n 0) (hum : UmIn d W σ) (hK : NamesAt v d K σ)
    (hKW : ∀ x ∈ K, x ∉ W) (hKn : K.length + #W ≤ n) :
    WP w (P.batchesRun t a v d) (fun c τ =>
      c ≤ 640 * (schedule N).length + 640 * P₀.length +
        1240 * ((sent X N ⟨W, P₀⟩ (schedule N)).map (sendWork X)).sum + 40 ∧
      τ.var (v + 4) = (if (Naming.batches X W P₀ N).isSome then 1 else 0) ∧
      (∀ K', Naming.batches X W P₀ N = some K' → NamesAt v d (K ++ K') τ) ∧
      UmIn d W τ ∧ τ.arr (d + 24) = List.replicate n 0 ∧
      Frm (BatchVar v) (BatchArr d) σ τ) σ := by
  have hlarge := hB.large
  have hsum := sum_roundCost_le X (N := N) (W := W) (P := P₀)
  have hbat := batches_eq_of_large (X := X) (W := W) (P₀ := P₀) hlarge
  rw [Procs.batchesRun, wp_seq]
  refine (roundLoop_wp P hC hSend hI hB hN hWN hseen hum hR).mono
    fun c₁ σ₁ ⟨hc₁, hR₁, hs₁, hum₁, hf₁⟩ => ?_
  have hf₁' : Frm (BatchVar v) (BatchArr d) σ σ₁ := hf₁.mono
    (fun x hx => by simp only [LoopVar, RoundVar, BatchVar] at hx ⊢; omega)
    (fun B hB => by simp only [RoundArr, BatchArr] at hB ⊢; omega)
  unfold RunInv at hR₁
  rcases hrun : Naming.runTo X N W P₀ (schedule N).length with _ | st
  · rw [hrun] at hR₁
    refine wp_ite_of_eq hR₁ ?_
    rw [wp_skip]
    refine ⟨by omega, by rw [hbat, hrun]; simpa using hR₁, fun K' h => ?_, hum₁, hs₁, hf₁'⟩
    rw [hbat, hrun] at h
    simp at h
  · rw [hrun] at hR₁
    obtain ⟨hfl, ⟨ls, hst⟩, hinv'⟩ := hR₁
    have hI₁ := hI.of_frm hf₁ (fun x hx => by
      simp only [LoopVar, RoundVar, RoutVar] at hx ⊢; omega)
      (fun B hB => by simp only [RoundArr, RoutArr] at hB ⊢; omega)
    have hB₁ := hB.of_frm hf₁ (by simp only [LoopVar, RoundVar]; omega)
      (by simp only [RoundArr]; omega)
    have hK₁ := hK.of_frm hf₁ (by simp only [LoopVar, RoundVar]; omega)
      (by simp only [RoundArr]; omega)
    refine wp_ite_of_ne (by rw [hfl]; exact one_ne_zero) ?_
    have hnodup := Naming.names_nodup hinv'.disjoint
    have hsub : ∀ x ∈ Naming.names st.Q, x ∈ W := fun x hx =>
      hinv'.subset (hinv'.cells _ (Naming.mem_names.1 hx) (mem_singleton_self x))
    have hlen : (Naming.names st.Q).length ≤ #W := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact card_le_card fun x hx => hsub x (List.mem_toFinset.1 hx)
    have hlq : ls.length = st.Q.length := by rw [← hst.cells, length_toCells]
    have hlast := length_last_le X hrun
    refine (hC.namesPass w t a v d n r N X es st ls K σ₁ hI₁ hB₁ hst hK₁ hN
      (fun x hx hxK => hKW x hxK (hsub x hx)) (by omega)).mono
      fun c₂ σ₂ ⟨hc₂, hfl₂, hK₂, hf₂⟩ => ?_
    refine ⟨by omega, ?_, fun K' h => ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [hbat, hrun, hfl₂]
      simp only [Option.bind_some]
      split_ifs <;> simp_all
    · rw [hbat, hrun] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hc
      · obtain rfl := Option.some.inj h.symm
        exact hK₂ hc
    · rw [hf₂.ext.arr _ (by simp)]; exact hum₁ x hx
    · rw [hf₂.ext.arr _ (by simp)]; exact hs₁
    · exact hf₁'.trans' (hf₂.mono (fun x hx => by simp only [BatchVar]; omega)
        (fun B hB => by simp only [BatchArr]; omega))

end GraphLinear.NamingMachine
