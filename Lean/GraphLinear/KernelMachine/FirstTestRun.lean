import GraphLinear.KernelMachine.FirstTest

/-!
# The kernel procedure on the machine: the contract of the first test

The program `firstTestP` of the stage `firstTest` and its contract `firstTest_spec`: the
threshold `s = ℓ⁵`, the first pass (the number `N*` of candidates and the maximum degree `Δ` of
the kernel), the array `1011` of `N*` cells with the second pass (the candidates in increasing
order), the capped product `capProd (n + 1) N* (1 + Δ) (3 ℓ² + 2)` and its comparison with `n`,
which is the bit of the first test (`firstTest_iff_capProd`). The stage spends at most
`23 n + N* + 21 ℓ² + 40` operations.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Decomp HEGraph Kernel Routines FirstTest

/-- **The program of the stage `firstTest`** (variables `t + 1220, …, t + 1234`). -/
def firstTestP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 1226) (t + 999) (t + 999)) <|
  .seq (.alu .mul (t + 1228) (t + 1226) (t + 1226)) <|
  .seq (.alu .mul (t + 1228) (t + 1228) (t + 999)) <|
  .seq (.const (t + 1220) 0) <| .seq (.const (t + 1221) 0) <|
  .seq (pass1 t a) <|
  .scope (a + 1011) (t + 1220) <|
  .seq (.const (t + 1229) 0) <|
  .seq (pass2 t a) <|
  .seq (.alu .add (t + 1231) (t + 1221) (t + 4)) <|
  .seq (.alu .mul (t + 1230) (t + 1220) (t + 4)) <|
  .seq (.alu .mul (t + 1226) (t + 999) (t + 999)) <|
  .seq (.alu .add (t + 1232) (t + 1226) (t + 1226)) <|
  .seq (.alu .add (t + 1232) (t + 1232) (t + 1226)) <|
  .seq (.alu .add (t + 1232) (t + 1232) (t + 4)) <|
  .seq (.alu .add (t + 1232) (t + 1232) (t + 4)) <|
  .seq (pass3 t) <|
  .seq (.alu .add (t + 1234) t (t + 4)) <|
  .seq (.alu .lt (t + 1222) (t + 1230) (t + 1234)) k

namespace FirstTest

theorem pow_lt_of_le {ℓ w k : ℕ} (hk : k ≤ 10) (hℓ : ℓ ^ 10 < 2 ^ w) (hw : 1 < 2 ^ w) :
    ℓ ^ k < 2 ^ w := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hw
    · rw [zero_pow (by omega)]
      omega
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right hpos hk) hℓ

theorem three_sq_lt {ℓ w : ℕ} (hℓ : ℓ ^ 10 < 2 ^ w) (hw : 4096 < 2 ^ w) :
    3 * ℓ ^ 2 + 3 < 2 ^ w := by
  rcases Nat.lt_or_ge ℓ 2 with h | h
  · have : ℓ ^ 2 ≤ 1 := by
      obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
      all_goals simp
    omega
  · have h4 : 4 * ℓ ^ 2 ≤ ℓ ^ 10 := by
      rw [show ℓ ^ 10 = ℓ ^ 8 * ℓ ^ 2 by rw [← pow_add]]
      exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h 8))
    have : 4 ≤ ℓ ^ 2 := by simpa using Nat.pow_le_pow_left h 2
    omega

theorem VL_fst {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n))
    (ℓ U : ℕ) : (VL G es ℓ U).map Prod.fst =
      [0, 1, 4, 998, 999, 1000, 1001, 1002, 1220, 1221, 1222, 1400, 1800, 1801, 1802, 2900,
        3200] := rfl

/-- The offsets of the table of the variables are distinct. -/
theorem VL_nodup {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (es : List (Fin n × Fin n))
    (ℓ U : ℕ) : ((VL G es ℓ U).map Prod.fst).Nodup := by
  rw [VL_fst]
  decide

end FirstTest

/-- **The contract of the stage `firstTest`.** -/
theorem firstTest_spec (R : Procs) (hR : R.firstTest = firstTestP) :
    StageSpec (fun G _ es ℓ _ t a => firstTest G es ℓ R t a) fun _ _ _ => True := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hcd : σ.arr (a + 1000) = List.ofFn fun v => coreDeg G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [firstTest, firstTestShape])
  have hfl : σ.arr (a + 1001) = List.ofFn fun v => bit (v ∈ branchSet G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [firstTest, firstTestShape])
  have hlc : σ.arr (a + 1010) = List.ofFn fun v => leafCount G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [firstTest, firstTestShape])
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [firstTest, firstTestShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (by simp [firstTest, firstTestShape])
  have hl : σ.var (t + 999) = ℓ :=
    hH.var_eq (x := 999) (by unfold VL; mem_tac) (by simp [firstTest, firstTestShape])
  have hres : a + 1011 ∉ σ.live :=
    hdead _ ⟨1011, Or.inr (by simp [firstTest, firstTestShape]), rfl⟩
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hw1 : 1 < 2 ^ w := by omega
  have hl2 := pow_lt_of_le (show 2 ≤ 10 by norm_num) hℓ hw1
  have hl4 := pow_lt_of_le (show 4 ≤ 10 by norm_num) hℓ hw1
  have hl5 := pow_lt_of_le (show 5 ≤ 10 by norm_num) hℓ hw1
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right 4096 (Nat.succ_pos _)) hw
  have he := three_sq_lt hℓ h4096
  have hNn := numCandidates_le G ℓ
  change WP w (R.firstTest t a k) _ σ
  rw [hR]
  have e2 : ℓ * ℓ = ℓ ^ 2 := by ring
  have e4 : ℓ * ℓ * (ℓ * ℓ) = ℓ ^ 4 := by ring
  have e5 : ℓ * ℓ * (ℓ * ℓ) * ℓ = ℓ ^ 5 := by ring
  wp_simp [firstTestP, hl, hn, h1]
  refine ⟨by rw [e2]; exact hl2, by rw [e4]; exact hl4, by rw [e5]; exact hl5, ?_⟩
  set σ₀ := ((((σ.setVar (t + 1226) (ℓ * ℓ)).setVar (t + 1228) (ℓ * ℓ * (ℓ * ℓ))).setVar
    (t + 1228) (ℓ * ℓ * (ℓ * ℓ) * ℓ)).setVar (t + 1220) 0).setVar (t + 1221) 0 with hσ₀
  have A₀ : ∀ X, σ₀.arr X = σ.arr X := fun X => by simp [hσ₀]
  refine ((pass1_wp (fl := flOf G) (lc := ext0 (leafCount G)) (cd := ext0 (coreDeg G)) (n := n)
    (s := ℓ ^ 5) (fun v hv => by simp [A₀, hfl, hlc, hcd, hv])
    (fun v _ => by rw [A₀, hfl, getD_ofFn]; rfl) (fun v _ => by rw [A₀, hlc, getD_ofFn])
    (fun v _ => by rw [A₀, hcd, getD_ofFn])
    (fun v hv => by simp only [ext0, hv, ↓reduceDIte]; exact lt_trans (coreDeg_lt G _) (by omega))
    (by simp [hσ₀, hn]) (by simp [hσ₀, h1]) (by simp [hσ₀, e5]) (by simp [hσ₀]) (by simp [hσ₀])
    (by omega)).frame'.used_frame
    (by simp [pass1, forLoop, round1, Stmt.Pushes])).mono
    fun c₁ σ₁ ⟨⟨⟨hc₁, hN₁, hD₁⟩, F₁⟩, hu₁⟩ => ?_
  rw [← numCandidates_eq_length] at hN₁
  rw [dmax_eq_kernelMaxDegree] at hD₁
  have V₁ : ∀ x, ¬ (pass1 t a).Assigns x → σ₁.var x = σ₀.var x := F₁.var
  have A₁ : ∀ X, σ₁.arr X = σ.arr X := fun X =>
    (F₁.arr X (by simp [pass1, forLoop, round1, Stmt.Writes])).trans (A₀ X)
  have L₁ : σ₁.live = σ.live := by rw [F₁.live]; simp [hσ₀]
  have U₁ : σ₁.used = σ.used := by rw [hu₁]; simp [hσ₀]
  refine ⟨by rw [L₁]; exact hres, by rw [U₁, hN₁]; omega, ?_⟩
  set σ₂ := (σ₁.alloc (a + 1011) (σ₁.var (t + 1220))).setVar (t + 1229) 0 with hσ₂
  have A₂ : ∀ X, X ≠ a + 1011 → σ₂.arr X = σ.arr X := fun X hX => by simp [hσ₂, hX, A₁]
  have hv₁ : ∀ x, ¬ (pass1 t a).Assigns x → x ≠ t + 1229 → σ₂.var x = σ₀.var x :=
    fun x hx hx' => by simp [hσ₂, hx', V₁ x hx]
  refine ((pass2_wp (fl := flOf G) (lc := ext0 (leafCount G)) (n := n) (s := ℓ ^ 5)
    (fun v hv => by simp [A₂, hfl, hlc, hv])
    (fun v _ => by rw [A₂ _ (by omega), hfl, getD_ofFn]; rfl)
    (fun v _ => by rw [A₂ _ (by omega), hlc, getD_ofFn])
    (by simp [hσ₂, hN₁, numCandidates_eq_length])
    (by rw [hv₁ t (by simp [pass1, forLoop, round1, Stmt.Assigns]) (by omega)]; simp [hσ₀, hn])
    (by rw [hv₁ (t + 4) (by simp [pass1, forLoop, round1, Stmt.Assigns]) (by omega)]
        simp [hσ₀, h1])
    (by rw [hv₁ (t + 1228) (by simp [pass1, forLoop, round1, Stmt.Assigns]) (by omega)]
        simp [hσ₀, e5])
    (by simp [hσ₂]) (by omega)).frame'.used_frame
    (by simp [pass2, forLoop, round2, Stmt.Pushes])).mono
    fun c₂ σ₃ ⟨⟨⟨hc₂, hT₂⟩, F₂⟩, hu₂⟩ => ?_
  rw [filter_isCand_eq_klist] at hT₂
  have W₂ : ∀ x, ¬ (pass1 t a).Assigns x → ¬ (pass2 t a).Assigns x → x ≠ t + 1229 →
      σ₃.var x = σ₀.var x := fun x h h' h'' => by rw [F₂.var x h', hv₁ x h h'']
  have h3n : σ₃.var t = n := by
    rw [W₂ t (by simp [pass1, forLoop, round1, Stmt.Assigns])
      (by simp [pass2, forLoop, round2, Stmt.Assigns]) (by omega)]
    simp [hσ₀, hn]
  have h31 : σ₃.var (t + 4) = 1 := by
    rw [W₂ (t + 4) (by simp [pass1, forLoop, round1, Stmt.Assigns])
      (by simp [pass2, forLoop, round2, Stmt.Assigns]) (by omega)]
    simp [hσ₀, h1]
  have h3l : σ₃.var (t + 999) = ℓ := by
    rw [W₂ (t + 999) (by simp [pass1, forLoop, round1, Stmt.Assigns])
      (by simp [pass2, forLoop, round2, Stmt.Assigns]) (by omega)]
    simp [hσ₀, hl]
  have h3N : σ₃.var (t + 1220) = numCandidates G ℓ := by
    rw [F₂.var _ (by simp [pass2, forLoop, round2, Stmt.Assigns])]
    simp [hσ₂, hN₁]
  have h3D : σ₃.var (t + 1221) = kernelMaxDegree G := by
    rw [F₂.var _ (by simp [pass2, forLoop, round2, Stmt.Assigns])]
    simp [hσ₂, hD₁]
  have hΔ : kernelMaxDegree G ≤ n := (kernelMaxDegree_le_card_core G).trans (by
    have := Finset.card_le_univ (core G)
    rw [Fintype.card_fin] at this
    omega)
  simp only [h31, h3l, h3N, h3D, e2]
  refine ⟨by omega, by omega, hl2, by omega, by omega, by omega, by omega, ?_⟩
  set σ₄ := ((((((σ₃.setVar (t + 1231) (kernelMaxDegree G + 1)).setVar (t + 1230)
    (numCandidates G ℓ * 1)).setVar (t + 1226) (ℓ ^ 2)).setVar (t + 1232) (ℓ ^ 2 + ℓ ^ 2)).setVar
    (t + 1232) (ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 2)).setVar (t + 1232) (ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 2 + 1)).setVar
    (t + 1232) (ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 2 + 1 + 1) with hσ₄
  refine ((pass3_wp (n := n) (N := numCandidates G ℓ) (b := 1 + kernelMaxDegree G)
    (e := 3 * ℓ ^ 2 + 2) (by omega) hNn (by simp [hσ₄, h3n]) (by simp [hσ₄, h31])
    (by simp [hσ₄]; omega) (by simp [hσ₄]) (by simp [hσ₄]; omega) (by omega)
    (by omega)).frame'.used_frame (by simp [pass3, forLoop, round3, Stmt.Pushes])).mono
    fun c₃ σ₅ ⟨⟨⟨hc₃, hP₃⟩, F₃⟩, hu₃⟩ => ?_
  have h5n : σ₅.var t = n := by
    rw [F₃.var _ (by simp [pass3, forLoop, round3, Stmt.Assigns])]
    simp [hσ₄, h3n]
  have h51 : σ₅.var (t + 4) = 1 := by
    rw [F₃.var _ (by simp [pass3, forLoop, round3, Stmt.Assigns])]
    simp [hσ₄, h31]
  rw [h5n, h51]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  -- the frame of the stage
  have hW : ∀ i, 1220 ≤ i ∧ i < 1300 → win t 1220 1300 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  set A : ℕ → Prop := fun B => B = a + 1011 with hA
  set τ := (σ₅.setVar (t + 1234) (n + 1)).setVar (t + 1222)
    (if σ₅.var (t + 1230) < n + 1 then 1 else 0) with hτ
  have K₀ : Keeps (win t 1220 1300) A σ σ₀ := by
    rw [hσ₀]
    exact (((((Keeps.refl σ).setVar (hW 1226 (by decide)) _).setVar
      (hW 1228 (by decide)) _).setVar (hW 1228 (by decide)) _).setVar
      (hW 1220 (by decide)) _).setVar (hW 1221 (by decide)) _
  have K₁ : Keeps (win t 1220 1300) A σ₀ σ₁ :=
    F₁.keeps (fun x h => by
        simp [pass1, forLoop, round1, Stmt.Assigns] at h
        simp only [win]
        omega)
      (fun B h => by simp [pass1, forLoop, round1, Stmt.Writes] at h)
      (by simp [pass1, forLoop, round1, Stmt.Reads])
      (by simp [pass1, forLoop, round1, Stmt.Prints])
      (by simp [pass1, forLoop, round1, Stmt.Moves])
  have K₁₂ : Keeps (win t 1220 1300) A σ₁ σ₂ := by
    rw [hσ₂]
    exact ((Keeps.refl (V := win t 1220 1300) (A := A) σ₁).alloc (B := a + 1011) rfl _).setVar
      (hW 1229 (by decide)) _
  have K₂ : Keeps (win t 1220 1300) A σ₂ σ₃ :=
    F₂.keeps (fun x h => by
        simp [pass2, forLoop, round2, Stmt.Assigns] at h
        simp only [win]
        omega)
      (fun B h => by simpa [pass2, forLoop, round2, Stmt.Writes] using h)
      (by simp [pass2, forLoop, round2, Stmt.Reads])
      (by simp [pass2, forLoop, round2, Stmt.Prints])
      (by simp [pass2, forLoop, round2, Stmt.Moves])
  have K₃₄ : Keeps (win t 1220 1300) A σ₃ σ₄ := by
    rw [hσ₄]
    exact ((((((Keeps.refl σ₃).setVar (hW 1231 (by decide)) _).setVar
      (hW 1230 (by decide)) _).setVar (hW 1226 (by decide)) _).setVar
      (hW 1232 (by decide)) _).setVar (hW 1232 (by decide)) _).setVar
      (hW 1232 (by decide)) _ |>.setVar (hW 1232 (by decide)) _
  have K₃ : Keeps (win t 1220 1300) A σ₄ σ₅ :=
    F₃.keeps (fun x h => by
        simp [pass3, forLoop, round3, Stmt.Assigns] at h
        simp only [win]
        omega)
      (fun B h => by simp [pass3, forLoop, round3, Stmt.Writes] at h)
      (by simp [pass3, forLoop, round3, Stmt.Reads])
      (by simp [pass3, forLoop, round3, Stmt.Prints])
      (by simp [pass3, forLoop, round3, Stmt.Moves])
  have K₅ : Keeps (win t 1220 1300) A σ₅ τ := by
    rw [hτ]
    exact ((Keeps.refl σ₅).setVar (hW 1234 (by decide)) _).setVar
      (hW 1222 (by decide)) _
  have K := K₀.trans (K₁.trans (K₁₂.trans (K₂.trans (K₃₄.trans (K₃.trans K₅)))))
  have hτL : τ.live = (a + 1011) :: σ.live := by
    simp [hτ, F₃.live, hσ₄, F₂.live, hσ₂, L₁]
  have hτU : τ.used = σ.used + numCandidates G ℓ := by
    have hU₂ : σ₂.used = σ.used + numCandidates G ℓ := by
      rw [hσ₂, HState.used_setVar, HState.used_alloc _ (by rw [L₁]; exact hres), U₁, hN₁]
    simp only [hτ, HState.used_setVar, hu₃, hσ₄, hu₂, hU₂]
  have hτA : τ.arr (a + 1011) = klist G (candidates G ℓ) := by
    rw [hτ, HState.setVar_arr, HState.setVar_arr,
      F₃.arr _ (by simp [pass3, forLoop, round3, Stmt.Writes]), hσ₄]
    simpa using hT₂
  have h5N : τ.var (t + 1220) = numCandidates G ℓ := by
    rw [hτ, HState.setVar_apply, HState.setVar_apply]
    simp only [show t + 1220 ≠ t + 1222 by omega, show t + 1220 ≠ t + 1234 by omega, ↓reduceIte]
    rw [F₃.var _ (by simp [pass3, forLoop, round3, Stmt.Assigns])]
    simp [hσ₄, h3N]
  have h5D : τ.var (t + 1221) = kernelMaxDegree G := by
    rw [hτ, HState.setVar_apply, HState.setVar_apply]
    simp only [show t + 1221 ≠ t + 1222 by omega, show t + 1221 ≠ t + 1234 by omega, ↓reduceIte]
    rw [F₃.var _ (by simp [pass3, forLoop, round3, Stmt.Assigns])]
    simp [hσ₄, h3D]
  have hbit : (if σ₅.var (t + 1230) ≤ n then 1 else 0) = bit (FirstTest G ℓ) := by
    rw [hP₃, bit]
    simp only [firstTest_iff_capProd, seedRadius]
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, K.inp,
    ⟨K.var, fun B hB => K.arr B fun h => hB ⟨1011, Or.inr (by simp [firstTest, firstTestShape]), h⟩,
      by simpa [firstTest, firstTestShape, Shape.new] using hτL, by simpa [firstTest] using hτU,
      K.out, K.tape, K.head⟩⟩).mono fun c τ' hq => hQ _ _ _ ?_ hq
  · have hq : is 1011 (klist G (candidates G ℓ)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    have hi' : p.1 = 1011 := by simpa [firstTest, firstTestShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
    exact hτA
  · have hx' : p.1 = 1220 ∨ p.1 = 1221 ∨ p.1 = 1222 := by
      simpa [firstTest, firstTestShape] using hx
    rcases hx' with hx' | hx' | hx'
    · obtain rfl := eq_of_fst_eq (VL_nodup G es ℓ U) hp
        (show ((1220, numCandidates G ℓ) : ℕ × ℕ) ∈ VL G es ℓ U by unfold VL; mem_tac) hx'
      exact h5N
    · obtain rfl := eq_of_fst_eq (VL_nodup G es ℓ U) hp
        (show ((1221, kernelMaxDegree G) : ℕ × ℕ) ∈ VL G es ℓ U by unfold VL; mem_tac) hx'
      exact h5D
    · obtain rfl := eq_of_fst_eq (VL_nodup G es ℓ U) hp
        (show ((1222, bit (FirstTest G ℓ)) : ℕ × ℕ) ∈ VL G es ℓ U by unfold VL; mem_tac) hx'
      simp only [hτ, HState.setVar_apply, ↓reduceIte, Nat.lt_succ_iff]
      exact hbit
  · rw [hN₁]
    change _ ≤ 100 * (n + es.length + 1) + 100 * (ℓ ^ 2 + 1) + c
    omega

end GraphLinear.KernelMachine
