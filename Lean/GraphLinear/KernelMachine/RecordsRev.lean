import GraphLinear.KernelMachine.RecordsPass

/-!
# The kernel procedure on the machine: the backward pass of the stage `records`

`revPass` reads the sorted list `S` of items from the last position to the first. The value of
a run is read at its last position `p` from `LR[p]` (the first position of the run met by the
backward pass, recognized by a change of the tail or of the head), and written at every item of
the run (`revPass_wp`): when the value at the last position of every run is the value `rk` of
its item and `rk` is constant on runs, every item `j` of the list receives `rk j`.
-/

namespace GraphLinear.KernelMachine

open Structured Routines Groups

variable {w : ℕ}

/-! ### The pass backwards over the positions -/

/-- One round of the backward pass, for the round `k` in the variable `t`: the position
`p = A - k - 1` in `t + 2`, its item in `t + 3`, its tail and head in `t + 4`, `t + 5`; the
value of the run in `t + 9` is read from `LR[p]` when the tail or the head changes; then
`RK[item] := t + 9`. -/
def revBody (t nv one zv S T H LR RK : ℕ) : Stmt :=
  .seq (.alu .sub (t + 2) nv t) <| .seq (.alu .sub (t + 2) (t + 2) one) <|
  .seq (.load (t + 3) S (t + 2)) <| .seq (.load (t + 4) T (t + 3)) <|
  .seq (.load (t + 5) H (t + 3)) <|
  .seq (.alu .eq (t + 6) (t + 4) (t + 10)) <| .seq (.alu .eq (t + 7) (t + 5) (t + 11)) <|
  .seq (.alu .mul (t + 8) (t + 6) (t + 7)) <|
  .seq (.ite (t + 8) .skip (.load (t + 9) LR (t + 2))) <|
  .seq (.store RK (t + 3) (t + 9)) <|
  .seq (.alu .add (t + 10) (t + 4) zv) (.alu .add (t + 11) (t + 5) zv)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- One round of the backward pass. -/
theorem revBody_wp {t nv one zv S T H LR RK A k : ℕ} {tl hd lr : ℕ → ℕ} {srt : List ℕ}
    {ρ : HState} {PT PH CUR : ℕ} (hi : ρ.var t = k) (hk : k < A) (hn : ρ.var nv = A)
    (hA : srt.length = A) (hS : ρ.arr S = srt) (hjA : sj srt (A - k - 1) < A)
    (hT : ρ.arr T = tab A tl) (hH : ρ.arr H = tab A hd) (hLR : ρ.arr LR = tab (A + 1) lr)
    (hRK : (ρ.arr RK).length = A) (h1 : ρ.var one = 1) (hz : ρ.var zv = 0)
    (h9 : ρ.var (t + 9) = CUR) (h10 : ρ.var (t + 10) = PT) (h11 : ρ.var (t + 11) = PH)
    (hw : A + 1 < 2 ^ w) (htl : tl (sj srt (A - k - 1)) < 2 ^ w)
    (hhd : hd (sj srt (A - k - 1)) < 2 ^ w) (hND : [RK, S, T, H, LR].Nodup)
    (hnv : nv < t ∨ t + 11 < nv)
    (hone : one < t ∨ t + 11 < one) (hzero : zv < t ∨ t + 11 < zv) :
    WP w (revBody t nv one zv S T H LR RK) (fun c ρ' => c ≤ 13 ∧
      ρ'.var (t + 9) = (if tl (sj srt (A - k - 1)) = PT ∧ hd (sj srt (A - k - 1)) = PH then CUR
        else lr (A - k - 1)) ∧
      ρ'.var (t + 10) = tl (sj srt (A - k - 1)) ∧ ρ'.var (t + 11) = hd (sj srt (A - k - 1)) ∧
      ρ'.arr RK = (ρ.arr RK).set (sj srt (A - k - 1))
        (if tl (sj srt (A - k - 1)) = PT ∧ hd (sj srt (A - k - 1)) = PH then CUR
          else lr (A - k - 1)) ∧
      ρ'.arr S = ρ.arr S ∧ ρ'.arr T = ρ.arr T ∧ ρ'.arr H = ρ.arr H ∧ ρ'.arr LR = ρ.arr LR) ρ := by
  have hw1 : 1 < 2 ^ w := by omega
  have hw' : 0 < 2 ^ w := Nat.two_pow_pos w
  have hite : ∀ (c : Prop) [Decidable c], (if c then 1 else 0) < 2 ^ w := fun c _ => by
    split <;> omega
  have n1 : ∀ i, 2 ≤ i → i ≤ 11 → one ≠ t + i := fun i h₁ h₂ => by omega
  have z1 : ∀ i, 2 ≤ i → i ≤ 11 → zv ≠ t + i := fun i h₁ h₂ => by omega
  have v1 : ∀ i, 2 ≤ i → i ≤ 11 → nv ≠ t + i := fun i h₁ h₂ => by omega
  have hsj : srt[A - k - 1]?.getD 0 = sj srt (A - k - 1) := rfl
  have g1 := getD_tab tl hjA
  have g2 := getD_tab hd hjA
  have g3 := getD_tab lr (show A - k - 1 < A + 1 by omega)
  have hjT : sj srt (A - k - 1) < (tab A tl).length := by simpa using hjA
  have hjR : sj srt (A - k - 1) < (ρ.arr RK).length := by rw [hRK]; exact hjA
  have hpS : A - k - 1 < (ρ.arr S).length := by rw [hS, hA]; omega
  have hpL : A - k - 1 < (ρ.arr LR).length := by rw [hLR, length_tab]; omega
  have hsub : A - k - 1 < 2 ^ w := by omega
  have hpA : A - k - 1 < srt.length := by omega
  have hsub' : A - k < 2 ^ w := by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hND
  obtain ⟨⟨rS, rT, rH, rL⟩, ⟨sT, sH, sL⟩, ⟨tH, tL⟩, hL, -⟩ := hND
  have q1 := Ne.symm rS
  have q2 := Ne.symm rT
  have q3 := Ne.symm rH
  have q4 := Ne.symm rL
  have q5 := Ne.symm sT
  have q6 := Ne.symm sH
  have q7 := Ne.symm sL
  have q8 := Ne.symm tH
  have q9 := Ne.symm tL
  have q10 := Ne.symm hL
  have o2 := n1 2 (by norm_num) (by norm_num)
  have o3 := n1 3 (by norm_num) (by norm_num)
  have o4 := n1 4 (by norm_num) (by norm_num)
  have o5 := n1 5 (by norm_num) (by norm_num)
  have o6 := n1 6 (by norm_num) (by norm_num)
  have o7 := n1 7 (by norm_num) (by norm_num)
  have o8 := n1 8 (by norm_num) (by norm_num)
  have o9 := n1 9 (by norm_num) (by norm_num)
  have o10 := n1 10 (by norm_num) (by norm_num)
  have o11 := n1 11 (by norm_num) (by norm_num)
  have z2 := z1 2 (by norm_num) (by norm_num)
  have z3 := z1 3 (by norm_num) (by norm_num)
  have z4 := z1 4 (by norm_num) (by norm_num)
  have z5 := z1 5 (by norm_num) (by norm_num)
  have z6 := z1 6 (by norm_num) (by norm_num)
  have z7 := z1 7 (by norm_num) (by norm_num)
  have z8 := z1 8 (by norm_num) (by norm_num)
  have z9 := z1 9 (by norm_num) (by norm_num)
  have z10 := z1 10 (by norm_num) (by norm_num)
  have z11 := z1 11 (by norm_num) (by norm_num)
  have w2 := v1 2 (by norm_num) (by norm_num)
  have nt : nv ≠ t := by omega
  clear n1 z1 v1
  by_cases ha : tl (sj srt (A - k - 1)) = PT <;> by_cases hb : hd (sj srt (A - k - 1)) = PH
  all_goals
    wp_simp [revBody, hi, hn, hS, hT, hH, hLR, h1, hz, h9, h10, h11, hsj, g1, g2, g3, hjT, hjR,
      hpS, hpL, ha, hb, hw1, hw', hite, htl, hhd, hsub, hsub', rS, rT, rH, rL, sT, sH, sL,
      tH, tL, hL, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, o2, o3, o4, o5, o6, o7, o8, o9, o10,
      o11, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, w2, nt]
  all_goals
    try rw [← ha]
    try rw [← hb]
    simp only [length_tab, hpA, hjA, htl, hhd, true_and]
    norm_num
  all_goals omega

/-- The backward pass: the previous tail starts at the value of `bad`, then the rounds of
`revBody` for `k = 0, …, A - 1`. -/
def revPass (t nv one zv bad S T H LR RK : ℕ) : Stmt :=
  .seq (.alu .add (t + 10) bad zv) <|
    forLoop t nv (t + 1) one (revBody t nv one zv S T H LR RK)

private theorem getD_set_eq {l : List ℕ} {i j v : ℕ} :
    (l.set i v)[j]?.getD 0 = if i = j ∧ i < l.length then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · simp [h]

set_option maxRecDepth 8192 in
/-- **The backward pass**: when the value `lr p` at the last position `p` of every run is the
value `rk` of its item, and `rk` is constant on runs, every item receives its value. -/
theorem revPass_wp {t nv one zv bad S T H LR RK A : ℕ} {tl hd lr rk : ℕ → ℕ}
    {srt : List ℕ} {σ : HState} (hn : σ.var nv = A) (h1 : σ.var one = 1) (hz : σ.var zv = 0)
    (hbad : ∀ j < A, tl j ≠ σ.var bad) (hA : srt.length = A) (hS : σ.arr S = srt)
    (hjA : ∀ p < A, sj srt p < A) (hT : σ.arr T = tab A tl) (hH : σ.arr H = tab A hd)
    (hLR : σ.arr LR = tab (A + 1) lr) (hRK : (σ.arr RK).length = A)
    (hend : ∀ p < A, IsEnd srt (pairKey tl hd) A p → lr p = rk (sj srt p))
    (hcg : ∀ p, p + 1 < A → kq srt (pairKey tl hd) (p + 1) = kq srt (pairKey tl hd) p →
      rk (sj srt p) = rk (sj srt (p + 1)))
    (hw : A + 1 < 2 ^ w) (htl : ∀ j < A, tl j < 2 ^ w) (hhd : ∀ j < A, hd j < 2 ^ w)
    (hND : [RK, S, T, H, LR].Nodup) (hnv : nv < t ∨ t + 11 < nv)
    (hone : one < t ∨ t + 11 < one) (hzero : zv < t ∨ t + 11 < zv)
    (hbv : bad < t ∨ t + 11 < bad) (hbw : σ.var bad < 2 ^ w) :
    WP w (revPass t nv one zv bad S T H LR RK) (fun c τ => c ≤ 16 * A + 4 ∧
      (∀ p < A, (τ.arr RK)[sj srt p]?.getD 0 = rk (sj srt p)) ∧ (τ.arr RK).length = A ∧
      Keeps (win t 0 12) (fun B => B = RK) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine (((?_ : WP w (revPass t nv one zv bad S T H LR RK) (fun c τ => c ≤ 16 * A + 4 ∧
    (∀ p < A, (τ.arr RK)[sj srt p]?.getD 0 = rk (sj srt p)) ∧ (τ.arr RK).length = A) σ).frame'
    ).used_frame fun B _ => by simp [revPass, revBody, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hO, hE'⟩, hf⟩, hu⟩ => ⟨hk, hO, hE', hf.keeps (fun x h => by
        simp [revPass, revBody, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by
        simp [revPass, revBody, forLoop, Stmt.Writes] at h
        exact h)
      (by simp [revPass, revBody, forLoop, Stmt.Reads])
      (by simp [revPass, revBody, forLoop, Stmt.Prints])
      (by simp [revPass, revBody, forLoop, Stmt.Moves]), hf.live, hu⟩
  set B0 := σ.var bad with hB0
  rw [revPass, wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, hz, add_zero]
  refine ⟨hbw, ?_⟩
  refine forLoop_wp_const A (fun k ρ => ρ.arr S = srt ∧ ρ.arr T = tab A tl ∧
      ρ.arr H = tab A hd ∧ ρ.arr LR = tab (A + 1) lr ∧ ρ.var zv = 0 ∧
      (ρ.arr RK).length = A ∧
      (∀ p, A - k ≤ p → p < A → (ρ.arr RK)[sj srt p]?.getD 0 = rk (sj srt p)) ∧
      (k = 0 → ρ.var (t + 10) = B0) ∧
      (0 < k → ρ.var (t + 9) = rk (sj srt (A - k)) ∧ ρ.var (t + 10) = tl (sj srt (A - k)) ∧
        ρ.var (t + 11) = hd (sj srt (A - k)))) 13
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [revBody, Stmt.Assigns]) (by simp [revBody, Stmt.Assigns]; omega)
    (by simp [revBody, Stmt.Assigns]; omega)
    (by simp [show nv ≠ t + 10 by omega, hn])
    (by simp [show one ≠ t + 10 by omega, h1]) hw
    (fun k ρ v h => by simpa [show t + 9 ≠ t by omega, show t + 10 ≠ t by omega,
      show t + 11 ≠ t by omega, show zv ≠ t by omega] using h)
    (fun k ρ v h => by simpa [show t + 9 ≠ t + 1 by omega, show t + 10 ≠ t + 1 by omega,
      show t + 11 ≠ t + 1 by omega, show zv ≠ t + 1 by omega] using h)
    ⟨by simpa using hS, by simpa using hT, by simpa using hH, by simpa using hLR,
      by simp [show zv ≠ t + 10 by omega, hz], by simpa using hRK,
      fun p hp hp' => by omega, fun _ => by simp [hB0], fun h => absurd h (lt_irrefl 0)⟩
    (fun k ρ hk ⟨hS', hT', hH', hLR', hz', hRK', hinv, hk0, hprev⟩ hi hn' h1' => ?_)
    (fun c ρ hc ⟨_, _, _, _, _, hRK', hinv, _, _⟩ _ _ _ _ => ⟨by omega,
      fun p hp => hinv p (by omega) hp, hRK'⟩)
  have hjp := hjA (A - k - 1) (by omega)
  refine (revBody_wp (k := k) (tl := tl) (hd := hd) (lr := lr) (srt := srt)
    (PT := ρ.var (t + 10)) (PH := ρ.var (t + 11)) (CUR := ρ.var (t + 9)) hi hk hn' hA hS' hjp
    hT' hH' hLR' hRK' h1' hz' rfl rfl rfl hw (htl _ hjp) (hhd _ hjp) hND hnv hone
    hzero).frame'.mono fun c ρ' ⟨⟨hc, r9, r10, r11, rRK, rS, rT, rH, rL⟩, hfr⟩ => ?_
  have hz'' : ρ'.var zv = 0 := by
    rw [hfr.var zv (by simp [revBody, Stmt.Assigns]; omega), hz']
  have hv : (if tl (sj srt (A - k - 1)) = ρ.var (t + 10) ∧
      hd (sj srt (A - k - 1)) = ρ.var (t + 11) then ρ.var (t + 9) else lr (A - k - 1)) =
      rk (sj srt (A - k - 1)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hk0 rfl, ite_eq_right (fun h => hbad _ hjp h.1)]
      exact hend _ (by omega) (Or.inl (by omega))
    · obtain ⟨p9, p10, p11⟩ := hprev hk0
      have e : A - k = A - k - 1 + 1 := by omega
      rw [e] at p9 p10 p11
      rw [p9, p10, p11]
      split_ifs with h
      · exact (hcg _ (by omega) (by simp [kq, pairKey, h.1, h.2])).symm
      · refine hend _ (by omega) (Or.inr fun h' => h ?_)
        simp only [kq, pairKey, toLex_inj, Prod.mk.injEq] at h'
        exact ⟨h'.1.symm, h'.2.symm⟩
  refine ⟨hc, rS.trans hS', rT.trans hT', rH.trans hH', rL.trans hLR', hz'',
    by rw [rRK, List.length_set, hRK'], fun p hp hpA => ?_, fun h => absurd h (by omega),
    fun _ => ?_⟩
  · rw [rRK, hv, getD_set_eq]
    by_cases hpe : p = A - k - 1
    · subst hpe
      simp [hRK', hjp]
    · split_ifs with h
      · rw [h.1]
      · exact hinv p (by omega) hpA
  · rw [show A - (k + 1) = A - k - 1 by omega]
    exact ⟨by rw [r9, hv], r10, r11⟩

end GraphLinear.KernelMachine
