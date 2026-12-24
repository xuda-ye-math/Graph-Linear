import GraphLinear.NamingMachine.Loop

/-!
# `Batches` on the word RAM

Algorithm batches: `⌊log₂ N⌋`, the threshold test with the constants `16` and `r₀ = 2^14`
only (`wp_thresh`), and above the threshold the table of powers, the schedule, the rounds and
the names (`batches_wp`, from the contracts and `batchesRun_wp`); below it the run declines at
the cost `1` of the counted work.
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- The threshold test. -/
theorem wp_thresh {w v L : ℕ} {Q : ℕ → HState → Prop} {σ : HState} (hL : σ.var (v + 26) = L)
    (hw : 10 ^ 10 < 2 ^ w) (hLw : L < 2 ^ w)
    (hQ : Q 4 ((((σ.setVar (v + 30) 16).setVar (v + 30) (L / 16)).setVar (v + 33) r₀).setVar
      (v + 34) (if r₀ < L / 16 then 1 else 0))) : WP w (thresh v) Q σ := by
  have hr : r₀ = 16384 := Naming.r₀_eq
  rw [thresh, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_apply, ↓reduceIte,
    show v + 26 ≠ v + 30 by omega, hL]
  refine ⟨lt_of_le_of_lt (Nat.div_le_self _ _) hLw, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_apply, ↓reduceIte,
    show v + 30 ≠ v + 33 by omega]
  refine ⟨by split_ifs <;> omega, hQ⟩

theorem log_le_self' (N : ℕ) : Nat.log 2 N ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · simp [h0]
  · exact (Nat.log_lt_self 2 h0.ne').le

/-- **`Batches(G, W, P, N)` on the machine** (proved from the contracts of `⌊log₂ N⌋`, the table
of powers, the schedule and `batchesRun_wp`): the flag says whether `Batches` returns names; on
success the names are appended; the cost is at most `2000 (N + batchesWork X W P N)`, also on a
decline. -/
theorem batches_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w t a v d n r N : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {W : Finset (Fin n)} {P₀ : Naming.Cells n} {K : List (Fin n)}
    {σ : HState} (hI : Ins w t a v d n X es r σ) (hr : 3 * N + 1 ≤ r) (hN : N ≤ n)
    (hWN : #W ≤ N) (hv20 : σ.var (v + 20) = N) (hv23 : σ.var (v + 23) = N + 1)
    (hfl : σ.var (v + 4) = 1)
    (hQV : (σ.arr (d + 25)).length = N) (hQO : (σ.arr (d + 26)).length = N + 1)
    (hd27 : d + 27 ∉ σ.live) (he27 : σ.arr (d + 27) = [])
    (hd28 : d + 28 ∉ σ.live) (he28 : σ.arr (d + 28) = [])
    (hst : StAt v d ⟨W, P₀⟩ σ) (hinv : Naming.Inv W ⟨W, P₀⟩)
    (hseen : σ.arr (d + 24) = List.replicate n 0) (hum : UmIn d W σ) (hK : NamesAt v d K σ)
    (hKW : ∀ x ∈ K, x ∉ W) (hKn : K.length + #W ≤ n) :
    WP w (P.batches t a v d) (fun c τ =>
      c ≤ 2000 * (N + batchesWork X W P₀ N) ∧
      τ.var (v + 4) = (if (Naming.batches X W P₀ N).isSome then 1 else 0) ∧
      (∀ K', Naming.batches X W P₀ N = some K' → NamesAt v d (K ++ K') τ) ∧
      UmIn d W τ ∧ τ.arr (d + 24) = List.replicate n 0 ∧
      Frm (BatchVar v) (BatchArr d) σ τ) σ := by
  have hs1 := hI.sep.1
  have hone : σ.var (t + 4) = 1 := hI.rows.var_one
  have hw := hI.words
  have hn2 : 4 * n + 4 < 2 ^ w := by have := hw.2.1; nlinarith
  have h10 := hw.1
  have hcap := hI.cap
  have hLN := log_le_self' N
  rw [Procs.batches, wp_seq]
  refine (hC.logPass w t v N σ hv20 hone hs1 (by omega) (by omega)).mono
    fun c₁ σ₁ ⟨hc₁, hl₁, hf₁⟩ => ?_
  rw [wp_seq]
  refine wp_thresh hl₁ h10 (by omega) ?_
  set L := Nat.log 2 N with hLdef
  set σ₂ := (((σ₁.setVar (v + 30) 16).setVar (v + 30) (L / 16)).setVar (v + 33) r₀).setVar
    (v + 34) (if r₀ < L / 16 then 1 else 0) with hσ₂
  have hf₂ : Frm (fun x => x = v + 26 ∨ v + 30 ≤ x ∧ x < v + 60) (fun _ => False) σ σ₂ :=
    ((((hf₁.mono (fun x hx => by omega) (fun _ h => h)).setVar (by omega) _).setVar
      (by omega) _).setVar (by omega) _).setVar (by omega) _
  have v2 : ∀ x, x < v + 26 ∨ (v + 26 < x ∧ x < v + 30) ∨ v + 60 ≤ x → σ₂.var x = σ.var x :=
    fun x hx => hf₂.ext.var x (by omega)
  have a2 : ∀ B, σ₂.arr B = σ.arr B := fun B => hf₂.ext.arr B not_false
  have hl₂ : σ₂.var (v + 26) = L := by simp [hσ₂, hl₁]
  by_cases hth : r₀ < L / 16
  · have h34 : σ₂.var (v + 34) = 1 := by simp [hσ₂, hth]
    refine wp_ite_of_ne (by rw [h34]; exact one_ne_zero) ?_
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, hl₂, v2 (t + 4) (by omega), hone]
    refine ⟨by omega, ?_⟩
    set σ₃ := σ₂.setVar (v + 30) (L + 1) with hσ₃
    rw [wp_scope]
    have hv30 : σ₃.var (v + 30) = L + 1 := by simp [hσ₃]
    refine ⟨by rw [hσ₃, HState.setVar_live, hf₂.ext.live]; exact hd27, by
      rw [hv30, hσ₃, HState.used_setVar, hf₂.ext.used]; omega, ?_⟩
    rw [hv30]
    have hN0 : 0 < N := lt_of_lt_of_le (show 0 < Naming.Nmin from pow_pos (by norm_num) _)
      ((Naming.large_iff N).1 hth)
    have hlen := Naming.schedule_length hth
    set σ₄ := σ₃.alloc (d + 27) (L + 1) with hσ₄
    have hf₀₃ : Frm (fun x => x = v + 26 ∨ v + 30 ≤ x ∧ x < v + 60) (fun _ => False) σ σ₃ :=
      hf₂.setVar (x := v + 30) (by omega) _
    have hd27₃ : d + 27 ∉ σ₃.live := by rw [hf₀₃.ext.live]; exact hd27
    have he27₃ : σ₃.arr (d + 27) = [] := by rw [hf₀₃.ext.arr _ not_false]; exact he27
    have hl₃ : σ₃.var (v + 26) = L := by simp [hσ₃, hl₂]
    have hI₄ : Ins w t a v d n X es (r - (L + 1)) σ₄ :=
      (hI.of_frm hf₀₃ (fun x hx => by simp only [RoutVar]; omega)
        (fun B hB => hB.elim)).alloc hd27₃ (Or.inl rfl) (by omega)
    have hl₄ : σ₄.var (v + 26) = L := by rw [hσ₄, HState.alloc_var]; exact hl₃
    have hone₄ : σ₄.var (t + 4) = 1 := by
      rw [hσ₄, HState.alloc_var, hf₀₃.ext.var _ (by omega)]; exact hone
    have hlen₄ : (σ₄.arr (d + 27)).length = L + 1 := by simp [hσ₄]
    rw [wp_seq]
    refine (hC.powTab w t v d N σ₄ hl₄ hone₄ hs1 hN0 (by omega) hlen₄).mono
      fun c₅ σ₅ ⟨hc₅, hpow₅, hf₅⟩ => ?_
    rw [wp_seq, wp_alu]
    have hl₅ : σ₅.var (v + 26) = L := by rw [hf₅.ext.var _ (by omega)]; simp [hσ₄, hl₃]
    simp only [Machine.AluOp.eval, hl₅]
    refine ⟨by omega, ?_⟩
    set σ₆ := σ₅.setVar (v + 30) (L + L) with hσ₆
    have hf₄₆ : Frm (fun x => v + 30 ≤ x ∧ x < v + 60) (· = d + 27) σ₄ σ₆ :=
      (hf₅.mono (fun x hx => by omega) (fun B hB => hB)).setVar (x := v + 30) (by omega) _
    have hlive₆ : σ₆.live = (d + 27) :: σ.live := by
      rw [hf₄₆.ext.live, hσ₄, HState.alloc_live, hf₀₃.ext.live]; rfl
    have hused₆ : σ₆.used = σ.used + (L + 1) := by
      rw [hf₄₆.ext.used, hσ₄, HState.used_alloc _ hd27₃, hf₀₃.ext.used]; rfl
    have hd28₆ : d + 28 ∉ σ₆.live := by
      rw [hlive₆, List.mem_cons, not_or]; exact ⟨by omega, hd28⟩
    have he28₆ : σ₆.arr (d + 28) = [] := by
      rw [hf₄₆.ext.arr _ (by omega)]; simp [hσ₄]
      rw [hf₀₃.ext.arr _ not_false]; exact he28
    rw [wp_scope]
    refine ⟨hd28₆, by rw [hused₆]; simp [hσ₆]; omega, ?_⟩
    rw [show σ₆.var (v + 30) = L + L by simp [hσ₆]]
    set σ₇ := σ₆.alloc (d + 28) (L + L) with hσ₇
    have hI₇ : Ins w t a v d n X es (r - (L + 1) - (L + L)) σ₇ :=
      (hI₄.of_frm hf₄₆ (fun x hx => by simp only [RoutVar]; omega)
        (fun B hB => by simp only [RoutArr]; omega)).alloc hd28₆ (Or.inr (Or.inl rfl))
        (by omega)
    have hv₇ : ∀ x, x < v + 30 ∨ v + 60 ≤ x → σ₇.var x = σ₃.var x := fun x hx => by
      rw [hσ₇, HState.alloc_var, hf₄₆.ext.var _ (by omega)]; rfl
    have hv₀₇ : ∀ x, x < v + 26 ∨ (v + 26 < x ∧ x < v + 30) ∨ v + 60 ≤ x →
        σ₇.var x = σ.var x := fun x hx => by
      rw [hv₇ _ (by omega)]; exact hf₀₃.ext.var _ (by omega)
    have hv20₇ : σ₇.var (v + 20) = N := by rw [hv₀₇ _ (by omega)]; exact hv20
    have hl₇ : σ₇.var (v + 26) = L := by rw [hv₇ _ (by omega)]; exact hl₃
    have hone₇ : σ₇.var (t + 4) = 1 := by rw [hv₀₇ _ (by omega)]; exact hone
    have hlen₇ : (σ₇.arr (d + 28)).length = 2 * L := by simp [hσ₇]; omega
    rw [wp_seq]
    refine (hC.schedGen w t v d N σ₇ hv20₇ hl₇ hth hone₇ hs1 h10 (by omega) hlen₇).mono
      fun c₈ σ₈ ⟨hc₈, hlen₈, hsch₈, hf₈⟩ => ?_
    have E := (((hf₀₃.ext.trans (ext_alloc σ₃ hd27₃ (L + 1))).trans hf₄₆.ext).trans
      (ext_alloc σ₆ hd28₆ (L + L))).trans hf₈.ext
    have Ev : ∀ x, x < v + 26 ∨ (v + 27 < x ∧ x < v + 30) ∨ v + 60 ≤ x → σ₈.var x = σ.var x :=
      fun x hx => E.var x (by intro h; simp only [or_false] at h; omega)
    have Ea : ∀ B, B ≠ d + 27 → B ≠ d + 28 → σ₈.arr B = σ.arr B :=
      fun B h1 h2 => E.arr B (by intro h; simp only [false_or] at h; omega)
    have hI₈ := hI₇.of_frm hf₈ (fun x hx => by simp only [RoutVar]; omega)
      (fun B hB => by simp only [RoutArr]; omega)
    have hpow₈ : σ₈.arr (d + 27) = tab (L + 1) (2 ^ ·) := by
      rw [hf₈.ext.arr _ (by omega), hσ₇]
      simp only [HState.alloc_arr, show d + 27 ≠ d + 28 by omega, ↓reduceIte]
      rw [hσ₆, HState.setVar_arr]; exact hpow₅
    have hB₈ : BCtx v d N σ₈ :=
      { vn := (Ev _ (by omega)).trans hv20
        vn1 := (Ev _ (by omega)).trans hv23
        vl := by rw [hf₈.ext.var _ (by omega)]; exact hl₇
        large := hth
        pow := hpow₈
        len := hlen₈
        sch := hsch₈
        lenSch := by rw [hf₈.len]; exact hlen₇
        lenQV := by rw [Ea _ (by omega) (by omega)]; exact hQV
        lenQO := by rw [Ea _ (by omega) (by omega)]; exact hQO }
    have hR₈ : RunInv v d X N W P₀ 0 σ₈ := by
      unfold RunInv
      rw [Naming.runTo_zero]
      obtain ⟨ls, hls⟩ := hst
      exact ⟨(Ev _ (by omega)).trans hfl,
        ⟨ls, hls.of_ext E (by frame_tac) (by frame_tac)⟩, hinv⟩
    have hs₈ : σ₈.arr (d + 24) = List.replicate n 0 := by
      rw [Ea _ (by omega) (by omega)]; exact hseen
    have hum₈ : UmIn d W σ₈ := fun x hx => by rw [Ea _ (by omega) (by omega)]; exact hum x hx
    have hK₈ := hK.of_ext E (by frame_tac) (by frame_tac)
    refine (batchesRun_wp P hC hSend hI₈ hB₈ hN hWN hR₈ hs₈ hum₈ hK₈ hKW hKn).mono
      fun c₉ σ₉ ⟨hc₉, hfl₉, hK₉, hum₉, hs₉, hf₉⟩ => ?_
    have hbw : batchesWork X W P₀ N = 1 + #W + P₀.length +
        ((sent X N ⟨W, P₀⟩ (schedule N)).map (sendWork X)).sum := by
      simp [batchesWork, show ¬ Nat.log 2 N / 16 ≤ r₀ by rw [← hLdef]; omega]
    have hfr₇₉ := hf₈.trans hf₉
    have hfr₆ := Frm.scope hd28₆ he28₆ hfr₇₉
    have hfr₃ := Frm.scope hd27₃ he27₃ (hf₄₆.trans hfr₆)
    have hfr := hf₀₃.trans hfr₃
    set τ := (σ₉.free (d + 28)).free (d + 27) with hτ
    have hτa : ∀ B, B ≠ d + 27 → B ≠ d + 28 → τ.arr B = σ₉.arr B := fun B h1 h2 => by
      simp [hτ, h1, h2]
    have hτv : ∀ x, τ.var x = σ₉.var x := fun x => by simp [hτ]
    refine ⟨by omega, by rw [hτv]; exact hfl₉, fun K' h => ?_, fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hK₉ K' h
      exact ⟨by rw [hτv]; exact h1, by rw [hτa _ (by omega) (by omega)]; exact h2,
        by rw [hτa _ (by omega) (by omega)]; exact h3⟩
    · rw [hτa _ (by omega) (by omega)]; exact hum₉ x hx
    · rw [hτa _ (by omega) (by omega)]; exact hs₉
    · refine hfr.mono (fun x hx => ?_) (fun B hB => ?_)
      · simp only [BatchVar] at hx ⊢
        omega
      · simp only [BatchArr, false_or] at hB ⊢
        omega
  · have h34 : σ₂.var (v + 34) = 0 := by simp [hσ₂, hth]
    refine wp_ite_of_eq h34 ?_
    rw [wp_const]
    refine ⟨by omega, ?_⟩
    have hle : Nat.log 2 N / 16 ≤ r₀ := by rw [← hLdef]; omega
    have hbw : batchesWork X W P₀ N = 1 := by simp [batchesWork, hle]
    have hbn : Naming.batches X W P₀ N = none := by simp [Naming.batches, hle]
    have hfr : Frm (BatchVar v) (BatchArr d) σ σ₂ :=
      hf₂.mono (fun x hx => by simp only [BatchVar] at hx ⊢; omega) (fun B hB => hB.elim)
    refine ⟨by rw [hbw]; omega, by simp [hbn], fun K' h => by simp [hbn] at h,
      fun x hx => by simpa [a2] using hum x hx, by simpa [a2] using hseen,
      hfr.setVar (x := v + 4) (Or.inl rfl) 0⟩

end GraphLinear.NamingMachine
