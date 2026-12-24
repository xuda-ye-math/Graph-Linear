import GraphLinear.KernelMachine.FreePasses

/-!
# The block of the free trees: the row scans and the parents

A row scan runs over the positions `s, …, e - 1` of the rows of the graph; at the entry `u` it
loads a table value `g u`, tests it and records `u + 1` when the test holds
(`FreePasses.scanBody`). Its result is the fold `FreePasses.lastBy` that keeps the last entry
passing the test, plus one (`FreePasses.scan_wp`, at most `8` operations per entry). With it,
`freePar_wp` is the contract of the phase of the parents towards the centres.
-/

namespace GraphLinear.KernelMachine

open Structured Structured.Incidence Routines

variable {w : ℕ}

namespace FreePasses

/-- The body of a row scan: load the entry `u` at the position `POS` of `A2` into `U`, load
`TB[u]` into `X`, run the test `tst` with its flag in `C`, record `P := u + 1` when the flag is
set, advance the position and set the loop flag `F`. -/
def scanBody (U X C P POS F E ONE A2 TB : ℕ) (tst : Stmt) : Stmt :=
  .seq (.load U A2 POS) <| .seq (.load X TB U) <| .seq tst <|
  .seq (.ite C (.alu .add P U ONE) .skip) <| .seq (.alu .add POS POS ONE) (.alu .lt F POS E)

/-- The variables assigned by a row scan. -/
def ScanV (U X C P POS F y : ℕ) : Prop := y = U ∨ y = X ∨ y = C ∨ y = P ∨ y = POS ∨ y = F

/-- The last entry of `r` whose table value passes the test `Q`, plus one; `p0` if none. -/
def lastBy (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → ℕ) (r : List ℕ) (p0 : ℕ) : ℕ :=
  r.foldl (fun p u => if Q (g u) then u + 1 else p) p0

theorem lastBy_take_succ (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → ℕ) {r : List ℕ} {j : ℕ}
    (hj : j < r.length) (p0 : ℕ) :
    lastBy Q g (r.take (j + 1)) p0 =
      if Q (g r[j]) then r[j] + 1 else lastBy Q g (r.take j) p0 := by
  rw [lastBy, lastBy, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append]
  rfl

theorem lastBy_le (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → ℕ) {r : List ℕ} {m p0 : ℕ}
    (hr : ∀ u ∈ r, u < m) (hp : p0 ≤ m) : lastBy Q g r p0 ≤ m := by
  unfold lastBy
  rcases FreeData.foldl_last (R := r) (P := fun u => Q (g u)) p0 with h | ⟨u, hu, -, h⟩
  · rw [h]; exact hp
  · rw [h]; exact hr u hu

/-- **A row scan.** -/
theorem scan_wp {U X C P POS F E ONE A2 TB m s p0 : ℕ} {tst : Stmt} {r : List ℕ} {g : ℕ → ℕ}
    {Q : ℕ → Prop} [DecidablePred Q] {ρ0 : HState}
    (hd : [U, X, P, POS, F].Nodup) (hC : C ∉ [U, P, POS, F]) (hE : E ∉ [U, X, C, P, POS, F])
    (hO : ONE ∉ [U, X, C, P, POS, F])
    (hA2 : ∀ k < r.length, (ρ0.arr A2)[s + k]? = r[k]?) (hTB : ρ0.arr TB = tab m g)
    (hr : ∀ u ∈ r, u < m) (hpos : ρ0.var POS = s) (hend : ρ0.var E = s + r.length)
    (hf : ρ0.var F = if s < s + r.length then 1 else 0) (hp : ρ0.var P = p0)
    (h1 : ρ0.var ONE = 1) (hw : s + r.length + m + 1 < 2 ^ w)
    (htst : ∀ ρ x, ρ.arr = ρ0.arr → (∀ y, ¬ ScanV U X C P POS F y → ρ.var y = ρ0.var y) →
      ρ.var X = x → WP w tst (fun c ρ' => c ≤ 1 ∧ ρ' = ρ.setVar C (if Q x then 1 else 0)) ρ) :
    WP w (.loop F (scanBody U X C P POS F E ONE A2 TB tst)) (fun c τ =>
      c ≤ 8 * r.length + 1 ∧ τ.var P = lastBy Q g r p0 ∧ τ.arr = ρ0.arr ∧
      τ.live = ρ0.live ∧ ∀ y, ¬ ScanV U X C P POS F y → τ.var y = ρ0.var y) ρ0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd hC hE hO
  obtain ⟨⟨dUX, dUP, dUPOS, dUF⟩, ⟨dXP, dXPOS, dXF⟩, ⟨dPPOS, dPF⟩, dPOSF, -⟩ := hd
  obtain ⟨dCU, dCP, dCPOS, dCF⟩ := hC
  obtain ⟨dEU, dEX, dEC, dEP, dEPOS, dEF⟩ := hE
  obtain ⟨dOU, dOX, dOC, dOP, dOPOS, dOF⟩ := hO
  have nE : ¬ ScanV U X C P POS F E := by unfold ScanV; tauto
  have nO : ¬ ScanV U X C P POS F ONE := by unfold ScanV; tauto
  refine wp_loop_count_le (c := F) r.length (fun j ρ => ρ.arr = ρ0.arr ∧ ρ.live = ρ0.live ∧
      ρ.var POS = s + j ∧ ρ.var F = (if s + j < s + r.length then 1 else 0) ∧
      ρ.var P = lastBy Q g (r.take j) p0 ∧
      ∀ y, ¬ ScanV U X C P POS F y → ρ.var y = ρ0.var y) (fun _ => 7) ?_ ?_ ?_
    ⟨rfl, rfl, by simp [hpos], by simp [hf], by simp [hp, lastBy], fun _ _ => rfl⟩
  · rintro j ρ hj ⟨-, -, -, hF, -, -⟩
    rw [hF]
    by_cases h : j < r.length
    · simp [h, show j ≠ r.length by omega]
    · simp [show j = r.length by omega]
  · rintro j ρ hj ⟨ha, hl, hP, -, hp', hy⟩
    have hj' : (ρ.arr A2)[ρ.var POS]? = some r[j] := by
      rw [ha, hP, hA2 j hj, List.getElem?_eq_getElem hj]
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hj'
    have hu : (ρ0.arr A2)[ρ.var POS]?.getD 0 = r[j] := by rw [← ha, hj']; rfl
    have hum := hr _ (List.getElem_mem hj)
    have hO1 : ρ.var ONE = 1 := by rw [hy _ nO, h1]
    have hE1 : ρ.var E = s + r.length := by rw [hy _ nE, hend]
    rw [scanBody, wp_seq, wp_load]
    refine ⟨hlt, ?_⟩
    rw [wp_seq, wp_load]
    simp only [HState.setVar_apply, HState.setVar_arr, ↓reduceIte, hu, ha, hTB, length_tab,
      getD_tab g hum]
    refine ⟨hum, ?_⟩
    rw [wp_seq]
    refine (htst _ (g r[j]) (by simp [ha]) (fun y hy' => ?_) (by simp)).mono ?_
    · have e1 : y ≠ X := fun e => hy' (by unfold ScanV; tauto)
      have e2 : y ≠ U := fun e => hy' (by unfold ScanV; tauto)
      simp only [HState.setVar_apply, e1, e2, ↓reduceIte]
      exact hy y hy'
    rintro c ρ' ⟨hc, rfl⟩
    have hyv : ∀ y, ¬ ScanV U X C P POS F y → y ≠ U ∧ y ≠ X ∧ y ≠ C ∧ y ≠ P ∧ y ≠ POS ∧ y ≠ F :=
      fun y h => by unfold ScanV at h; tauto
    wp_simp [Ne.symm dCU, Ne.symm dCP, Ne.symm dCPOS, Ne.symm dCF, Ne.symm dXP, Ne.symm dUP,
      Ne.symm dUPOS, Ne.symm dUF, Ne.symm dXPOS, Ne.symm dXF, Ne.symm dPPOS, Ne.symm dPF,
      Ne.symm dPOSF, Ne.symm dOU, Ne.symm dOX, Ne.symm dOC, Ne.symm dOP, Ne.symm dOPOS,
      Ne.symm dOF, Ne.symm dEU, Ne.symm dEX, Ne.symm dEC, Ne.symm dEP, Ne.symm dEPOS,
      Ne.symm dEF, dUX, dOC, dOX, dOU, dOP, dOPOS, dOF, dCU, dCP, dCPOS, dCF, dEU, dEX, dEC, dEP,
      dEPOS, dEF, dPOSF, dPF, dPPOS, dXP, dXPOS, dXF, dUP, dUPOS, dUF, hO1, hE1, hP, ha, hp']
    by_cases hq : Q (g r[j])
    · simp only [hq, ↓reduceIte, one_ne_zero]
      refine ⟨by omega, by omega, by split_ifs <;> omega, by omega, hl, by omega,
        by rw [Nat.add_assoc], by rw [lastBy_take_succ Q g hj]; simp [hq], fun y hy' => ?_⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hyv y hy'
      simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
      exact hy y hy'
    · simp only [hq, ↓reduceIte]
      refine ⟨by omega, by split_ifs <;> omega, by omega, hl, by omega,
        by rw [Nat.add_assoc], by rw [lastBy_take_succ Q g hj]; simp [hq], fun y hy' => ?_⟩
      obtain ⟨e1, e2, e3, -, e5, e6⟩ := hyv y hy'
      simp only [e1, e2, e3, e5, e6, ↓reduceIte]
      exact hy y hy'
  · rintro c ρ hc ⟨ha, hl, -, -, hp', hy⟩
    refine ⟨?_, by rw [hp', List.take_length], ha, hl, hy⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    omega

theorem scanBody_par (t a : ℕ) :
    freeParScan t a = scanBody (t + 3247) (t + 3248) (t + 3249) (t + 3242) (t + 3244) (t + 3246)
      (t + 3245) (t + 4) (a + 2) (a + 1101) (.alu .lt (t + 3249) (t + 3243) (t + 3248)) := rfl

/-- The sum of the degrees of the vertices below `n` is the number of incidences. -/
theorem sum_deg {H : List (ℕ × ℕ)} {n : ℕ} (hHn : ∀ p ∈ H, p.1 < n) :
    ∑ k ∈ Finset.range n, deg H k = H.length := off_eq_length hHn

/-- The update of a partial table at the next index. -/
theorem set_tab_step {m k v : ℕ} {f g : ℕ → ℕ} (hv : v = f k) :
    (tab m fun i => if i < k then f i else g i).set k v =
      tab m fun i => if i < k + 1 then f i else g i := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp [hv]
  · by_cases hik : i < k
    · simp [h, hik, show i < k + 1 by omega]
    · simp [h, hik, show ¬ i < k + 1 by omega]

/-- The invariant of the phase of the parents after the vertices below `k`. -/
def ParInv (t a n : ℕ) (H : List (ℕ × ℕ)) (rd : ℕ → ℕ) (σ : HState) (k : ℕ) (ρ : HState) :
    Prop :=
  ρ.arr (a + 1103) = tab n (fun i => if i < k then freePar (row H) rd i
    else (σ.arr (a + 1103))[i]?.getD 0) ∧
  ρ.arr (a + 1104) = tab n (fun i => if i < k then 1 else (σ.arr (a + 1104))[i]?.getD 0) ∧
  (∀ B, B ≠ a + 1103 → B ≠ a + 1104 → ρ.arr B = σ.arr B) ∧ ρ.live = σ.live ∧
  ∀ y, y < t + 3240 ∨ t + 3250 ≤ y → ρ.var y = σ.var y

end FreePasses

open FreePasses

variable {n t a : ℕ} {σ : HState}

theorem FreePasses.freeParBody_wp {H : List (ℕ × ℕ)} {rd : ℕ → ℕ}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n) (hHn : ∀ p ∈ H, p.1 < n)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hRD : σ.arr (a + 1101) = tab n rd)
    (hw : 2 * n + H.length + 4 < 2 ^ w) {k : ℕ} {ρ : HState} (hk : k < n)
    (hI : ParInv t a n H rd σ k ρ) (hi : ρ.var (t + 3240) = k) (h1 : ρ.var (t + 4) = 1) :
    WP w (freeParBody t a) (fun c ρ' => c ≤ 8 * deg H k + 9 ∧ ParInv t a n H rd σ (k + 1) ρ')
      ρ := by
  obtain ⟨hP, hM, ha, hl, hv⟩ := hI
  have hRD' : ρ.arr (a + 1101) = tab n rd := by rw [ha _ (by omega) (by omega), hRD]
  have hA3 : ρ.arr (a + 3) = tab (n + 1) (off H) := by rw [ha _ (by omega) (by omega), a3]
  have hle : off H (k + 1) ≤ H.length := off_le_length hHn (by omega)
  have hos := off_succ H k
  simp only [freeParBody, scanBody_par]
  wp_simp [hi, hRD', hA3, getD_tab rd hk, getD_tab (off H) (show k < n + 1 by omega),
    getD_tab (off H) (show k + 1 < n + 1 by omega), h1]
  refine ⟨by simp; omega, by simp; omega, by omega, by simp; omega, by split_ifs <;> omega, ?_⟩
  have nS : ∀ y, y < t + 3240 ∨ t + 3250 ≤ y → ¬ ScanV (t + 3247) (t + 3248) (t + 3249)
      (t + 3242) (t + 3244) (t + 3246) y := fun y hy h => by unfold ScanV at h; omega
  refine (scan_wp (r := row H k) (g := rd) (Q := fun x => rd k < x) (m := n) (s := off H k)
    (p0 := 0) (by simp) (by simp) (by simp) (by simp) (fun j hj => ?_) (by simp [hRD'])
    (hlt k hk) (by simp) (by simp [hos, deg]) (by simp [hos, deg]) (by simp) (by simp [h1])
    (by have : (row H k).length = deg H k := rfl; omega) ?_).mono ?_
  · simp only [HState.setVar_arr]
    rw [ha _ (by omega) (by omega)]
    exact a2 k hk j hj
  · intro ρ' x _ hy hx
    have e : ρ'.var (t + 3243) = rd k := by
      rw [hy _ (by unfold ScanV; omega)]; simp
    rw [wp_alu]
    simp only [Machine.AluOp.eval, e, hx]
    refine ⟨by split_ifs <;> omega, ?_⟩
    simp
  rintro c ρ' ⟨hc, hpv, ha', hl', hy'⟩
  have e40 : ρ'.var (t + 3240) = k := by rw [hy' _ (by unfold ScanV; omega)]; simp [hi]
  have e4 : ρ'.var (t + 4) = 1 := by rw [hy' _ (nS _ (by omega))]; simp [h1]
  have eP : ρ'.var (t + 3242) = freePar (row H) rd k := hpv
  have hdeg : (row H k).length = deg H k := rfl
  simp only [e40, e4, eP, ha', HState.setVar_arr]
  refine ⟨by simp [hP]; omega, by simp [hM]; omega, by omega, ?_, ?_, fun B h1 h2 => ?_, ?_,
    fun y hy => ?_⟩
  · simp only [HState.setArr_arr, show a + 1103 ≠ a + 1104 by omega, ↓reduceIte, hP]
    exact set_tab_step rfl
  · simp only [HState.setArr_arr, ↓reduceIte, hM]
    exact set_tab_step rfl
  · simp only [HState.setArr_arr, h1, h2, ↓reduceIte, ha', HState.setVar_arr]
    exact ha B h1 h2
  · simp [hl', hl]
  · simp only [HState.setArr_var]
    rw [hy' _ (nS y hy)]
    simp only [HState.setVar_apply, show y ≠ t + 3246 by omega, show y ≠ t + 3245 by omega,
      show y ≠ t + 3244 by omega, show y ≠ t + 3243 by omega, show y ≠ t + 3242 by omega,
      ↓reduceIte]
    exact hv y hy

theorem FreePasses.ParInv.setVar {H : List (ℕ × ℕ)} {rd : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (h : ParInv t a n H rd σ k ρ) {x : ℕ} (hx : t + 3240 ≤ x ∧ x < t + 3250) (v : ℕ) :
    ParInv t a n H rd σ k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
    fun y hy => ?_⟩
  simp only [HState.setVar_apply, show y ≠ x by omega, ↓reduceIte]
  exact h5 y hy

/-- The phase of the parents: its cost and its result. -/
theorem FreePasses.freePar_core {H : List (ℕ × ℕ)} {rd : ℕ → ℕ}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n)
    (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hRD : σ.arr (a + 1101) = tab n rd)
    (hPAR : (σ.arr (a + 1103)).length = n) (hMK : (σ.arr (a + 1104)).length = n)
    (hw : 2 * n + H.length + 4 < 2 ^ w) :
    WP w (freeParPhase t a) (fun c τ => c ≤ 15 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1103) = tab n (freePar (row H) rd) ∧ τ.arr (a + 1104) = tab n (fun _ => 1))
      σ := by
  have hA : ∀ x, (freeParBody t a).Assigns x → t + 3242 ≤ x ∧ x < t + 3250 := fun x h => by
    simp only [freeParBody, freeParScan, Stmt.Assigns, or_false] at h
    omega
  unfold freeParPhase
  refine forLoop_wp n (ParInv t a n H rd σ) (fun k => 8 * deg H k + 9) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun h => by have := hA _ h; omega)
    (fun h => by have := hA _ h; omega) (fun h => by have := hA _ h; omega) hn h1 (by omega)
    (fun k ρ v h => h.setVar ⟨le_refl _, by omega⟩ v)
    (fun k ρ v h => h.setVar ⟨by omega, by omega⟩ v)
    ⟨(eq_tab hPAR).trans (tab_congr fun i _ => by simp),
      (eq_tab hMK).trans (tab_congr fun i _ => by simp), fun _ _ _ => rfl, rfl,
      fun _ _ => rfl⟩
    (fun k ρ hk hI hi _ h1' => freeParBody_wp hlt hHn a2 a3 hRD hw hk hI hi h1') ?_
  rintro c τ hc ⟨hP, hM, -⟩ - - - -
  have hs : ∑ k ∈ Finset.range n, (8 * deg H k + 9 + 3) = 8 * H.length + 12 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg hHn]
    simp
    ring
  refine ⟨by omega, hP.trans (tab_congr fun i hi => by simp [hi]),
    hM.trans (tab_congr fun i hi => by simp [hi])⟩

/-- **[machine] The parents towards the centres and the marks.** -/
theorem freePar_wp {H : List (ℕ × ℕ)} {rd : ℕ → ℕ} (hlt : ∀ v < n, ∀ u ∈ row H v, u < n)
    (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hRD : σ.arr (a + 1101) = tab n rd)
    (hPAR : (σ.arr (a + 1103)).length = n) (hMK : (σ.arr (a + 1104)).length = n)
    (hw : 2 * n + H.length + 4 < 2 ^ w) :
    WP w (freeParPhase t a) (fun c τ => c ≤ 15 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1103) = tab n (freePar (row H) rd) ∧ τ.arr (a + 1104) = tab n (fun _ => 1) ∧
      Keeps (freeParV t) (fun B => B = a + 1103 ∨ B = a + 1104) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨-, -, ⟨r, p, m, u⟩, -⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (FreePasses.freePar_core hlt hHn hn h1 a2 a3 hRD hPAR hMK hw)
    (fun x hx => freeParPhase_assigns hx) (fun B hB => freeParPhase_writes hB) r p m u).mono ?_
  rintro c τ ⟨⟨hc, hv1, hv2⟩, hk, hl, hu⟩
  exact ⟨hc, hv1, hv2, hk, hl, hu⟩

end GraphLinear.KernelMachine
