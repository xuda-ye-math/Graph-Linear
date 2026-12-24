import GraphLinear.KernelMachine.FreeScan

/-!
# The block of the free trees: the partners and the keys of the trees

The contract of the phase `freeKeyPhase` (`freeKey_wp`): for every vertex `v`, the partner
`PT[v]` of a centre (`freePt`, by a row scan, `FreePasses.keyPt_wp`), the lead flag
(`freeLead`), the keys `KY1[v]`, `KY2[v]` (`freeKey1`, `freeKey2`) and the count of the lead
centres (`freeNT`), in at most `8` operations per entry of the row of a centre and `43` per
vertex.
-/

namespace GraphLinear.KernelMachine

open Structured Structured.Incidence Routines

variable {w : ℕ}

namespace FreePasses

theorem scanBody_key (t a : ℕ) :
    freeKeyScan t a = scanBody (t + 3270) (t + 3271) (t + 3271) (t + 3266) (t + 3267) (t + 3269)
      (t + 3268) (t + 4) (a + 2) (a + 1103) (.alu .eq (t + 3271) (t + 3271) (t + 3201)) := rfl

variable {n t a : ℕ}

/-- **The partner of a centre**: the scan of its row for the last neighbour without parent. -/
theorem keyPt_wp {H : List (ℕ × ℕ)} {par : ℕ → ℕ} {k : ℕ} {ρ : HState}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n) (hHn : ∀ p ∈ H, p.1 < n) (hk : k < n)
    (a2 : ∀ k' < deg H k, (ρ.arr (a + 2))[off H k + k']? = (row H k)[k']?)
    (a3 : ρ.arr (a + 3) = tab (n + 1) (off H)) (hP : ρ.arr (a + 1103) = tab n par)
    (hi : ρ.var (t + 3260) = k) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 3201) = 0)
    (hp : ρ.var (t + 3266) = 0) (hw : 2 * n + H.length + 4 < 2 ^ w) :
    WP w (freeKeyPt t a) (fun c ρ' => c ≤ 8 * deg H k + 5 ∧
      ρ'.var (t + 3266) = lastBy (fun x => x = 0) par (row H k) 0 ∧ ρ'.arr = ρ.arr ∧
      ρ'.live = ρ.live ∧ ∀ y, y < t + 3266 ∨ t + 3272 ≤ y → ρ'.var y = ρ.var y) ρ := by
  have hle : off H (k + 1) ≤ H.length := off_le_length hHn (by omega)
  have hos := off_succ H k
  have hdeg : (row H k).length = deg H k := rfl
  simp only [freeKeyPt, scanBody_key]
  wp_simp [hi, a3, getD_tab (off H) (show k < n + 1 by omega),
    getD_tab (off H) (show k + 1 < n + 1 by omega), h1]
  refine ⟨by simp; omega, by omega, by simp; omega, by split_ifs <;> omega, ?_⟩
  refine (scan_wp (r := row H k) (g := par) (Q := fun x => x = 0) (m := n) (s := off H k)
    (p0 := 0) (by simp) (by simp) (by simp) (by simp) (fun j hj => by simpa using a2 j hj)
    (by simp [hP]) (hlt k hk) (by simp) (by simp [hos, deg]) (by simp [hos, deg])
    (by simp [hp]) (by simp [h1]) (by omega) ?_).mono ?_
  · intro ρ' x _ hy hx
    have e : ρ'.var (t + 3201) = 0 := by
      rw [hy _ (by unfold ScanV; omega)]; simp [h0]
    rw [wp_alu]
    simp only [Machine.AluOp.eval, e, hx]
    refine ⟨by split_ifs <;> omega, ?_⟩
    simp
  rintro c ρ' ⟨hc, hpv, ha', hl', hy'⟩
  refine ⟨by omega, hpv, by simp [ha'], by simp [hl'], fun y hy => ?_⟩
  rw [hy' _ (by unfold ScanV; omega)]
  simp only [HState.setVar_apply, show y ≠ t + 3269 by omega, show y ≠ t + 3268 by omega,
    show y ≠ t + 3267 by omega, ↓reduceIte]

/-- The lead centres below `k`. -/
def leadsBelow (R : ℕ → List ℕ) (kd par rk : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range k).filter (freeLead R kd par rk)).length

theorem leadsBelow_succ (R : ℕ → List ℕ) (kd par rk : ℕ → ℕ) (k : ℕ) :
    leadsBelow R kd par rk (k + 1) =
      leadsBelow R kd par rk k + if freeLead R kd par rk k then 1 else 0 := by
  unfold leadsBelow
  rw [List.range_succ, List.filter_append]
  by_cases h : freeLead R kd par rk k <;> simp [h]

theorem leadsBelow_le (R : ℕ → List ℕ) (kd par rk : ℕ → ℕ) (k : ℕ) :
    leadsBelow R kd par rk k ≤ k :=
  (List.length_filter_le _ _).trans (by simp)

/-- The invariant of the phase of the keys after the vertices below `k`. -/
def KeyInv (t a n : ℕ) (H : List (ℕ × ℕ)) (kd par rk : ℕ → ℕ) (σ : HState) (k : ℕ)
    (ρ : HState) : Prop :=
  ρ.arr (a + 1106) = tab n (fun i => if i < k then freePt (row H) kd par i
    else (σ.arr (a + 1106))[i]?.getD 0) ∧
  ρ.arr (a + 1107) = tab n (fun i => if i < k then freeKey1 n (row H) kd par rk i
    else (σ.arr (a + 1107))[i]?.getD 0) ∧
  ρ.arr (a + 1108) = tab n (fun i => if i < k then freeKey2 (row H) kd par rk i
    else (σ.arr (a + 1108))[i]?.getD 0) ∧
  (∀ B, B ≠ a + 1106 → B ≠ a + 1107 → B ≠ a + 1108 → ρ.arr B = σ.arr B) ∧ ρ.live = σ.live ∧
  ρ.var (t + 3204) = leadsBelow (row H) kd par rk k ∧
  ∀ y, y < t + 3260 ∨ t + 3290 ≤ y → y ≠ t + 3204 → ρ.var y = σ.var y

theorem KeyInv.setVar {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} {σ : HState} {k : ℕ}
    {ρ : HState} (h : KeyInv t a n H kd par rk σ k ρ) {x : ℕ}
    (hx : t + 3260 ≤ x ∧ x < t + 3290) (v : ℕ) : KeyInv t a n H kd par rk σ k (ρ.setVar x v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
    by simpa using h5, ?_, fun y hy hy' => ?_⟩
  · simp only [HState.setVar_apply, show t + 3204 ≠ x by omega, ↓reduceIte]
    exact h6
  · simp only [HState.setVar_apply, show y ≠ x by omega, ↓reduceIte]
    exact h7 y hy hy'

theorem var_setVar_ne {ρ : HState} {x y v : ℕ} (h : y ≠ x) : (ρ.setVar x v).var y = ρ.var y := by
  simp [h]

theorem KeyInv.of_agree {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} {σ : HState} {k : ℕ}
    {ρ ρ' : HState} (h : KeyInv t a n H kd par rk σ k ρ) (ha : ρ'.arr = ρ.arr)
    (hl : ρ'.live = ρ.live) (hv : ∀ y, y < t + 3260 ∨ t + 3290 ≤ y → ρ'.var y = ρ.var y) :
    KeyInv t a n H kd par rk σ k ρ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [ha, h1], by rw [ha, h2], by rw [ha, h3],
    fun B b1 b2 b3 => by rw [ha, h4 B b1 b2 b3],
    by rw [hl, h5], by rw [hv _ (by omega), h6], fun y hy hy' => by rw [hv y hy, h7 y hy hy']⟩

theorem KeyInv.step {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} {σ : HState} {k : ℕ}
    {ρ ρ' : HState} (h : KeyInv t a n H kd par rk σ k ρ)
    (h6 : ρ'.arr (a + 1106) = (ρ.arr (a + 1106)).set k (freePt (row H) kd par k))
    (h7 : ρ'.arr (a + 1107) = (ρ.arr (a + 1107)).set k (freeKey1 n (row H) kd par rk k))
    (h8 : ρ'.arr (a + 1108) = (ρ.arr (a + 1108)).set k (freeKey2 (row H) kd par rk k))
    (ha : ∀ B, B ≠ a + 1106 → B ≠ a + 1107 → B ≠ a + 1108 → ρ'.arr B = ρ.arr B)
    (hl : ρ'.live = ρ.live)
    (hc : ρ'.var (t + 3204) = ρ.var (t + 3204) + if freeLead (row H) kd par rk k then 1 else 0)
    (hv : ∀ y, y < t + 3260 ∨ t + 3290 ≤ y → y ≠ t + 3204 → ρ'.var y = ρ.var y) :
    KeyInv t a n H kd par rk σ (k + 1) ρ' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  refine ⟨by rw [h6, g1]; exact set_tab_step rfl, by rw [h7, g2]; exact set_tab_step rfl,
    by rw [h8, g3]; exact set_tab_step rfl, fun B b1 b2 b3 => by rw [ha B b1 b2 b3, g4 B b1 b2 b3],
    by rw [hl, g5], by rw [hc, g6, leadsBelow_succ],
    fun y hy hy' => by rw [hv y hy hy', g7 y hy hy']⟩

/-- The tail of the step at a vertex, after the partner: the lead flag, the keys and the
count. -/
def keyTail (t a : ℕ) : Stmt :=
  .seq (.store (a + 1106) (t + 3260) (t + 3266)) <|
  .seq (.load (t + 3272) (a + 1105) (t + 3260)) <|
  .seq (.alu .eq (t + 3273) (t + 3266) (t + 3201)) <|
  .seq (.ite (t + 3265) (.ite (t + 3273) (.const (t + 3274) 1) (freeKeyLead t a))
    (.const (t + 3274) 0)) <|
  .seq (.ite (t + 3274)
    (.seq (.ite (t + 3273) (.alu .add (t + 3280) (t + 3272) (t + 3201))
        (.alu .add (t + 3280) (t + 3272) t)) <|
      .seq (.ite (t + 3273) (.const (t + 3281) 0) (.alu .add (t + 3281) (t + 3276) (t + 4))) <|
      .alu .add (t + 3204) (t + 3204) (t + 4))
    (.seq (.alu .add (t + 3280) t t) (.const (t + 3281) 0))) <|
  .seq (.store (a + 1107) (t + 3260) (t + 3280)) <|
  .store (a + 1108) (t + 3260) (t + 3281)

theorem keyBody_eq (t a : ℕ) :
    freeKeyBody t a =
      (.seq (.load (t + 3262) (a + 1003) (t + 3260)) <|
      .seq (.alu .eq (t + 3262) (t + 3262) (t + 4)) <|
      .seq (.load (t + 3263) (a + 1103) (t + 3260)) <|
      .seq (.alu .eq (t + 3264) (t + 3263) (t + 3201)) <|
      .seq (.alu .mul (t + 3265) (t + 3262) (t + 3264)) <|
      .seq (.const (t + 3266) 0) <|
      .seq (.ite (t + 3265) (freeKeyPt t a) .skip) (keyTail t a)) := rfl

set_option maxHeartbeats 1600000 in
/-- The tail of the step at a vertex. -/
theorem keyTail_wp {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} {σ : HState}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n) (h0 : σ.var (t + 3201) = 0)
    (hR : σ.arr (a + 1105) = tab n rk) (hrk : ∀ v < n, rk v < n)
    (hw : 4 * n + H.length + 4 < 2 ^ w) {k : ℕ} {ρ : HState}
    (hk : k < n) (hI : KeyInv t a n H kd par rk σ k ρ) (hi : ρ.var (t + 3260) = k)
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1)
    (hcf : ρ.var (t + 3265) = if kd k = 1 ∧ par k = 0 then 1 else 0)
    (hpt : ρ.var (t + 3266) = freePt (row H) kd par k) :
    WP w (keyTail t a) (fun c ρ' => c ≤ 21 ∧ KeyInv t a n H kd par rk σ (k + 1) ρ') ρ := by
  have hI' := hI
  obtain ⟨hPT, hK1, hK2, ha, hl, hc, hv⟩ := hI'
  have eR : ρ.arr (a + 1105) = tab n rk := by rw [ha _ (by omega) (by omega) (by omega), hR]
  have e0 : ρ.var (t + 3201) = 0 := by rw [hv _ (by omega) (by omega), h0]
  have hptn := freePt_lt (kd := kd) hlt par hk
  have hcb := leadsBelow_le (row H) kd par rk k
  have hrkk := hrk k hk
  have l6 : (ρ.arr (a + 1106)).length = n := by rw [hPT, length_tab]
  have l7 : (ρ.arr (a + 1107)).length = n := by rw [hK1, length_tab]
  have l8 : (ρ.arr (a + 1108)).length = n := by rw [hK2, length_tab]
  simp only [keyTail, freeKeyLead]
  by_cases hC : kd k = 1 ∧ par k = 0
  · simp only [hC, and_self, ↓reduceIte] at hcf
    by_cases hp0 : freePt (row H) kd par k = 0
    · have hL : freeLead (row H) kd par rk k = true := by simp [freeLead, hC, hp0]
      wp_simp [hi, eR, getD_tab rk hk, e0, h1, hn, hcf, hpt, hp0, l6, l7, l8, length_tab]
      constructorm* _ ∧ _
      all_goals first
        | omega
        | (apply KeyInv.step hI
           · simp [hp0]
           · simp [freeKey1, hL, hp0]
           · simp [freeKey2, hL, hp0]
           · intro B b1 b2 b3; simp [b1, b2, b3]
           · simp
           · simp [hL]
           · intro y hy hy'
             simp (disch := omega) only [var_setVar_ne, HState.setArr_var])
    · have hq : freePt (row H) kd par k - 1 < n := by omega
      have hrq := hrk _ hq
      rcases lt_trichotomy (rk k) (rk (freePt (row H) kd par k - 1)) with h | h | h
      · have hL : freeLead (row H) kd par rk k = true := by simp [freeLead, hC, hp0, h]
        wp_simp [hi, eR, getD_tab rk hk, getD_tab rk hq, e0, h1, hn, hcf, hpt, hp0, l6, l7, l8,
          length_tab,
          zero_mul, mul_zero, one_mul, mul_one, one_ne_zero,
          h, Nat.ne_of_lt h]
        constructorm* _ ∧ _
        all_goals first
          | omega
          | (split_ifs <;> omega)
          | (apply KeyInv.step hI
             · simp
             · simp [freeKey1, hL, hp0]; congr 1; omega
             · simp [freeKey2, hL, hp0]
             · intro B b1 b2 b3; simp [b1, b2, b3]
             · simp
             · simp [hL]
             · intro y hy hy'
               simp (disch := omega) only [var_setVar_ne, HState.setArr_var])
      · by_cases hkq : k < freePt (row H) kd par k - 1
        · have hL : freeLead (row H) kd par rk k = true := by simp [freeLead, hC, hp0, h, hkq]
          wp_simp [hi, eR, getD_tab rk hk, getD_tab rk hq, e0, h1, hn, hcf, hpt, hp0, l6, l7, l8,
          length_tab,
          zero_mul, mul_zero, one_mul, mul_one, one_ne_zero,
            h, hkq, lt_self_iff_false]
          constructorm* _ ∧ _
          all_goals first
            | omega
            | (apply KeyInv.step hI
               · simp
               · simp [freeKey1, hL, hp0]; congr 1; omega
               · simp [freeKey2, hL, hp0]
               · intro B b1 b2 b3; simp [b1, b2, b3]
               · simp
               · simp [hL]
               · intro y hy hy'
                 simp (disch := omega) only [var_setVar_ne, HState.setArr_var])
        · have hL : freeLead (row H) kd par rk k = false := by
            simp [freeLead, hC, hp0, h, hkq]
          wp_simp [hi, eR, getD_tab rk hk, getD_tab rk hq, e0, h1, hn, hcf, hpt, hp0, l6, l7, l8,
          length_tab,
          zero_mul, mul_zero, one_mul, mul_one, one_ne_zero,
            h, hkq, lt_self_iff_false]
          constructorm* _ ∧ _
          all_goals first
            | omega
            | (apply KeyInv.step hI
               · simp
               · simp [freeKey1, hL]; congr 1; omega
               · simp [freeKey2, hL, hp0]
               · intro B b1 b2 b3; simp [b1, b2, b3]
               · simp
               · simp [hL]
               · intro y hy hy'
                 simp (disch := omega) only [var_setVar_ne, HState.setArr_var])
      · have hL : freeLead (row H) kd par rk k = false := by
          simp [freeLead, hC, hp0, Nat.not_lt.2 h.le, Nat.ne_of_gt h]
        wp_simp [hi, eR, getD_tab rk hk, getD_tab rk hq, e0, h1, hn, hcf, hpt, hp0, l6, l7, l8,
          length_tab,
          zero_mul, mul_zero, one_mul, mul_one, one_ne_zero,
          Nat.not_lt.2 h.le, Nat.ne_of_gt h]
        constructorm* _ ∧ _
        all_goals first
          | omega
          | (split_ifs <;> omega)
          | (apply KeyInv.step hI
             · simp
             · simp [freeKey1, hL]; congr 1; omega
             · simp [freeKey2, hL, hp0]
             · intro B b1 b2 b3; simp [b1, b2, b3]
             · simp
             · simp [hL]
             · intro y hy hy'
               simp (disch := omega) only [var_setVar_ne, HState.setArr_var])
  · have hp0 : freePt (row H) kd par k = 0 := by simp [freePt, hC]
    have hcf0 : ρ.var (t + 3265) = 0 := by rw [hcf]; simp [hC]
    have hL : freeLead (row H) kd par rk k = false := by
      simp only [freeLead, decide_eq_false_iff_not]
      tauto
    wp_simp [hi, eR, getD_tab rk hk, e0, h1, hn, hcf0, hpt, hp0, l6, l7, l8, length_tab]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (apply KeyInv.step hI
         · simp [hp0]
         · simp [freeKey1, hL]; congr 1; omega
         · simp [freeKey2, hL, hp0]
         · intro B b1 b2 b3; simp [b1, b2, b3]
         · simp
         · simp [hL]
         · intro y hy hy'
           simp (disch := omega) only [var_setVar_ne, HState.setArr_var])

set_option maxHeartbeats 800000 in
/-- One vertex of the phase of the keys. -/
theorem keyBody_wp {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} {σ : HState}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n) (hHn : ∀ p ∈ H, p.1 < n)
    (h0 : σ.var (t + 3201) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hK : σ.arr (a + 1003) = tab n kd)
    (hP : σ.arr (a + 1103) = tab n par) (hR : σ.arr (a + 1105) = tab n rk)
    (hrk : ∀ v < n, rk v < n) (hw : 4 * n + H.length + 4 < 2 ^ w) {k : ℕ} {ρ : HState}
    (hk : k < n) (hI : KeyInv t a n H kd par rk σ k ρ) (hi : ρ.var (t + 3260) = k)
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) :
    WP w (freeKeyBody t a) (fun c ρ' => c ≤ 8 * deg H k + 40 ∧
      KeyInv t a n H kd par rk σ (k + 1) ρ') ρ := by
  have hI0 := hI
  obtain ⟨hPT, hK1, hK2, ha, hl, hc, hv⟩ := hI0
  have eK : ρ.arr (a + 1003) = tab n kd := by rw [ha _ (by omega) (by omega) (by omega), hK]
  have eP : ρ.arr (a + 1103) = tab n par := by rw [ha _ (by omega) (by omega) (by omega), hP]
  have eR : ρ.arr (a + 1105) = tab n rk := by rw [ha _ (by omega) (by omega) (by omega), hR]
  have e0 : ρ.var (t + 3201) = 0 := by rw [hv _ (by omega) (by omega), h0]
  have e2 : ρ.arr (a + 2) = σ.arr (a + 2) := ha _ (by omega) (by omega) (by omega)
  have e3 : ρ.arr (a + 3) = tab (n + 1) (off H) := by
    rw [ha _ (by omega) (by omega) (by omega), a3]
  simp only [keyBody_eq]
  by_cases hC : kd k = 1 ∧ par k = 0
  · have hpr : (if kd k = 1 then 1 else 0) * (if par k = 0 then 1 else 0) = 1 := by simp [hC]
    wp_simp [hi, eK, eP, getD_tab kd hk, getD_tab par hk, e0, h1, length_tab, hpr]
    refine ⟨hk, by split_ifs <;> omega, hk, by split_ifs <;> omega, by omega, ?_⟩
    refine (keyPt_wp (w := w) (n := n) (t := t) (a := a) (H := H) (par := par) (k := k)
      (ρ := ((((((ρ.setVar (t + 3262) (kd k)).setVar (t + 3262)
        (if kd k = 1 then 1 else 0)).setVar (t + 3263) (par k)).setVar (t + 3264)
        (if par k = 0 then 1 else 0)).setVar (t + 3265) 1).setVar (t + 3266) 0)) hlt hHn hk
      (fun j hj => by simpa [e2] using a2 k hk j hj)
      (by simp [e3]) (by simp [eP]) (by simp [hi])
      (by simp [h1]) (by simp [e0]) (by simp) (by omega)).mono ?_
    rintro c ρ' ⟨hc', hpv, ha', hl', hy'⟩
    refine (keyTail_wp (t := t) (a := a) (ρ := ρ') hlt h0 hR hrk hw hk (hI.of_agree (by simp [ha'])
      (by simp [hl']) fun y hy => ?_) (by rw [hy' _ (by omega)]; simp [hi])
      (by rw [hy' _ (by omega)]; simp [hn]) (by rw [hy' _ (by omega)]; simp [h1])
      (by rw [hy' _ (by omega)]; simp [hC]) (by rw [hpv]; simp [freePt, hC]; rfl)).mono ?_
    · rw [hy' _ (by omega)]
      simp (disch := omega) only [var_setVar_ne]
    rintro c' ρ'' ⟨hc'', hI''⟩
    exact ⟨by omega, hI''⟩
  · have hpr : (if kd k = 1 then 1 else 0) * (if par k = 0 then 1 else 0) = 0 := by
      by_cases h : kd k = 1
      · have : par k ≠ 0 := fun h' => hC ⟨h, h'⟩
        simp [h, this]
      · simp [h]
    wp_simp [hi, eK, eP, getD_tab kd hk, getD_tab par hk, e0, h1, length_tab, hpr]
    refine ⟨hk, by split_ifs <;> omega, hk, by split_ifs <;> omega, ?_⟩
    refine (keyTail_wp (t := t) (a := a) (ρ := ((((((ρ.setVar (t + 3262) (kd k)).setVar
        (t + 3262) (if kd k = 1 then 1 else 0)).setVar (t + 3263) (par k)).setVar (t + 3264)
        (if par k = 0 then 1 else 0)).setVar (t + 3265) 0).setVar (t + 3266) 0)) hlt h0 hR hrk hw
      hk (hI.of_agree (by simp) (by simp) fun y hy => ?_) (by simp [hi]) (by simp [hn])
      (by simp [h1]) (by simp [hC]) (by simp [freePt, hC])).mono ?_
    · simp (disch := omega) only [var_setVar_ne]
    rintro c' ρ'' ⟨hc'', hI''⟩
    exact ⟨by omega, hI''⟩

end FreePasses

open FreePasses

variable {n t a : ℕ} {σ : HState}

/-- The phase of the keys: its cost and its results. -/
theorem FreePasses.freeKey_core {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ}
    (hlt : ∀ v < n, ∀ u ∈ row H v, u < n)
    (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (h0 : σ.var (t + 3201) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hK : σ.arr (a + 1003) = tab n kd)
    (hP : σ.arr (a + 1103) = tab n par) (hR : σ.arr (a + 1105) = tab n rk)
    (hrk : ∀ v < n, rk v < n) (hPT : (σ.arr (a + 1106)).length = n)
    (hK1 : (σ.arr (a + 1107)).length = n) (hK2 : (σ.arr (a + 1108)).length = n)
    (hw : 4 * n + H.length + 4 < 2 ^ w) :
    WP w (freeKeyPhase t a) (fun c τ => c ≤ 50 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1106) = tab n (freePt (row H) kd par) ∧
      τ.arr (a + 1107) = tab n (freeKey1 n (row H) kd par rk) ∧
      τ.arr (a + 1108) = tab n (freeKey2 (row H) kd par rk) ∧
      τ.var (t + 3204) = freeNT n (row H) kd par rk) σ := by
  unfold freeKeyPhase
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp n (KeyInv t a n H kd par rk σ) (fun k => 8 * deg H k + 40) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by simp [freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead, Stmt.Assigns])
    (by simp [freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead, Stmt.Assigns])
    (by simp [freeKeyBody, freeKeyPt, freeKeyScan, freeKeyLead, Stmt.Assigns])
    (by simp [hn]) (by simp [h1]) (by omega)
    (fun k ρ v h => h.setVar ⟨le_refl _, by omega⟩ v)
    (fun k ρ v h => h.setVar ⟨by omega, by omega⟩ v)
    ⟨by simpa using eq_tab hPT, by simpa using eq_tab hK1, by simpa using eq_tab hK2,
      fun _ _ _ _ => rfl, rfl, by simp [leadsBelow], fun y _ hy => by simp [hy]⟩
    (fun k ρ hk hI hi hn' h1' => keyBody_wp hlt hHn h0 a2 a3 hK hP hR hrk hw hk hI hi hn' h1')
    ?_
  rintro c τ hc ⟨hPT', hK1', hK2', -, -, hc', -⟩ - - - -
  have hs : ∑ k ∈ Finset.range n, (8 * deg H k + 40 + 3) = 8 * H.length + 43 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg hHn]
    simp
    ring
  refine ⟨by omega, hPT'.trans (tab_congr fun i hi => by simp [hi]),
    hK1'.trans (tab_congr fun i hi => by simp [hi]),
    hK2'.trans (tab_congr fun i hi => by simp [hi]),
    hc'⟩

/-- **[machine] The partners and the keys of the trees.** -/
theorem freeKey_wp {H : List (ℕ × ℕ)} {kd par rk : ℕ → ℕ} (hlt : ∀ v < n, ∀ u ∈ row H v, u < n)
    (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (h0 : σ.var (t + 3201) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hK : σ.arr (a + 1003) = tab n kd)
    (hP : σ.arr (a + 1103) = tab n par) (hR : σ.arr (a + 1105) = tab n rk)
    (hrk : ∀ v < n, rk v < n) (hPT : (σ.arr (a + 1106)).length = n)
    (hK1 : (σ.arr (a + 1107)).length = n) (hK2 : (σ.arr (a + 1108)).length = n)
    (hw : 4 * n + H.length + 4 < 2 ^ w) :
    WP w (freeKeyPhase t a) (fun c τ => c ≤ 50 * n + 10 * H.length + 10 ∧
      τ.arr (a + 1106) = tab n (freePt (row H) kd par) ∧
      τ.arr (a + 1107) = tab n (freeKey1 n (row H) kd par rk) ∧
      τ.arr (a + 1108) = tab n (freeKey2 (row H) kd par rk) ∧
      τ.var (t + 3204) = freeNT n (row H) kd par rk ∧
      Keeps (freeKeyV t) (fun B => B = a + 1106 ∨ B = a + 1107 ∨ B = a + 1108) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨-, -, -, ⟨r, p, m, u⟩, -⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (FreePasses.freeKey_core hlt hHn hn h1 h0 a2 a3 hK hP hR hrk hPT hK1 hK2
    hw) (fun x hx => freeKeyPhase_assigns hx) (fun B hB => freeKeyPhase_writes hB) r p m
    u).mono ?_
  rintro c τ ⟨⟨hc, v1, v2, v3, v4⟩, hk, hl, hu⟩
  exact ⟨hc, v1, v2, v3, v4, hk, hl, hu⟩

end GraphLinear.KernelMachine
