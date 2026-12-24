import GraphLinear.KernelMachine.FPass
import GraphLinear.KernelMachine.Groups

/-!
# The kernel procedure on the machine: the pass over the runs of the stage `records`

`grpPass` reads the sorted list `S` of items position by position, compares the tail and the
head of every item with those of the item before, and writes the offset `OFF[p] = gsAt p` of
the run of the position (the number of carrying positions before its run), the carried values
`E` in their order and the two last offsets `OFF[A] = OFF[A + 1]`, the number of carried values
(`grpPass_wp`): the offsets and the concatenation of the family `fam` of the runs. The keys are
the pairs (tail, head) in the lexicographic order. `flagCount` counts the carrying items, which
gives the size of `E`.
-/

namespace GraphLinear.KernelMachine

open Structured Routines Groups

variable {w : ℕ}

/-- The pair key of the tails `tl` and the heads `hd`. -/
def pairKey (tl hd : ℕ → ℕ) (j : ℕ) : ℕ ×ₗ ℕ := toLex (tl j, hd j)

/-! ### Counting the carrying items -/

/-- `c := ∑_{j < N} F[j]`. -/
def flagCount (t nv one F c : ℕ) : Stmt :=
  .seq (.const c 0) <| forLoop t nv (t + 1) one <|
    .seq (.load (t + 2) F t) (.alu .add c c (t + 2))

theorem flagCount_wp {t nv one F c N : ℕ} {s : ℕ → ℕ} {σ : HState} (hn : σ.var nv = N)
    (h1 : σ.var one = 1) (hF : σ.arr F = tab N s) (hs : ∀ j < N, s j ≤ 1)
    (hw : N + 1 < 2 ^ w) (hc : c = t + 3) (hnv : nv < t ∨ t + 3 < nv)
    (hone : one < t ∨ t + 3 < one) :
    WP w (flagCount t nv one F c) (fun k τ => k ≤ 5 * N + 4 ∧
      τ.var c = ((List.range N).filter fun j => s j ≠ 0).length ∧
      Keeps (win t 0 4) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  subst hc
  refine (((?_ : WP w (flagCount t nv one F (t + 3)) (fun k τ => k ≤ 5 * N + 4 ∧
    τ.var (t + 3) = ((List.range N).filter fun j => s j ≠ 0).length) σ).frame').used_frame
    fun B _ => by simp [flagCount, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hτ⟩, hf⟩, hu⟩ => ⟨hk, hτ, hf.keeps (fun x h => by
        simp [flagCount, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by simp [flagCount, forLoop, Stmt.Writes] at h)
      (by simp [flagCount, forLoop, Stmt.Reads]) (by simp [flagCount, forLoop, Stmt.Prints])
      (by simp [flagCount, forLoop, Stmt.Moves]), hf.live, hu⟩
  rw [flagCount, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  refine forLoop_wp_const N (fun k ρ => ρ.arr F = tab N s ∧
      ρ.var (t + 3) = ((List.range k).filter fun j => s j ≠ 0).length) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    (by simp [show nv ≠ t + 3 by omega, hn]) (by simp [show one ≠ t + 3 by omega, h1]) hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ⟨by simpa using hF,
      by simp⟩ (fun k ρ hk ⟨hF', hc⟩ hi _ _ => ?_)
    (fun k ρ hk' ⟨_, hc⟩ _ _ _ _ => ⟨by omega, hc⟩)
  have hle : ((List.range k).filter fun j => s j ≠ 0).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  have hle' := hle
  simp only [ne_eq] at hle'
  have hsk := hs k hk
  wp_simp [hi, hF', hc, getD_tab _ hk]
  refine ⟨by simpa using hk, by omega, by omega, ?_⟩
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h0 : s k = 0
  · simp [h0]
  · simp [h0]
    omega

/-! ### The pass over the positions -/

/-- One round of the pass over the positions, for the position in the variable `t`. Variables:
`t + 2` item, `t + 3`, `t + 4` its tail and head, `t + 5, t + 6, t + 7` the comparison with the
item before, `t + 8` the offset of the run, `t + 9` the number of carried values, `t + 10`,
`t + 11` the tail and head of the item before, `t + 12`, `t + 13` the flag and the value. -/
def grpBody (t one zv S T H W F OFF E : ℕ) : Stmt :=
  .seq (.load (t + 2) S t) <| .seq (.load (t + 3) T (t + 2)) <| .seq (.load (t + 4) H (t + 2)) <|
  .seq (.alu .eq (t + 5) (t + 3) (t + 10)) <| .seq (.alu .eq (t + 6) (t + 4) (t + 11)) <|
  .seq (.alu .mul (t + 7) (t + 5) (t + 6)) <|
  .seq (.ite (t + 7) .skip (.alu .add (t + 8) (t + 9) zv)) <|
  .seq (.store OFF t (t + 8)) <| .seq (.load (t + 12) F (t + 2)) <|
  .seq (.ite (t + 12) (.seq (.load (t + 13) W (t + 2)) <| .seq (.store E (t + 9) (t + 13))
      (.alu .add (t + 9) (t + 9) one)) .skip) <|
  .seq (.alu .add (t + 10) (t + 3) zv) (.alu .add (t + 11) (t + 4) zv)

set_option maxRecDepth 8192 in
/-- One round of the pass over the positions. -/
theorem grpBody_wp {t one zv S T H W F OFF E M p : ℕ} {tl hd f st : ℕ → ℕ}
    {srt : List ℕ} {ρ : HState} {PT PH GS CNT : ℕ} (hi : ρ.var t = p) (hp : p < srt.length)
    (hS : ρ.arr S = srt) (hjM : sj srt p < M) (hT : ρ.arr T = tab M tl)
    (hH : ρ.arr H = tab M hd) (hW : ρ.arr W = tab M f) (hF : ρ.arr F = tab M st)
    (h1 : ρ.var one = 1) (hz : ρ.var zv = 0) (h8 : ρ.var (t + 8) = GS)
    (h9 : ρ.var (t + 9) = CNT) (h10 : ρ.var (t + 10) = PT) (h11 : ρ.var (t + 11) = PH)
    (hOFF : p < (ρ.arr OFF).length) (hE : st (sj srt p) ≠ 0 → CNT < (ρ.arr E).length)
    (hw : CNT + 1 < 2 ^ w) (htl : tl (sj srt p) < 2 ^ w) (hhd : hd (sj srt p) < 2 ^ w)
    (hND : [OFF, E, S, T, H, W, F].Nodup) (hone : one < t ∨ t + 13 < one)
    (hzero : zv < t ∨ t + 13 < zv) :
    WP w (grpBody t one zv S T H W F OFF E) (fun c ρ' => c ≤ 17 ∧
      ρ'.var (t + 8) = (if tl (sj srt p) = PT ∧ hd (sj srt p) = PH then GS else CNT) ∧
      ρ'.var (t + 9) = (if st (sj srt p) = 0 then CNT else CNT + 1) ∧
      ρ'.var (t + 10) = tl (sj srt p) ∧ ρ'.var (t + 11) = hd (sj srt p) ∧
      ρ'.arr OFF = (ρ.arr OFF).set p
        (if tl (sj srt p) = PT ∧ hd (sj srt p) = PH then GS else CNT) ∧
      ρ'.arr E = (if st (sj srt p) = 0 then ρ.arr E else (ρ.arr E).set CNT (f (sj srt p))) ∧
      ρ'.arr S = ρ.arr S ∧ ρ'.arr T = ρ.arr T ∧ ρ'.arr H = ρ.arr H ∧ ρ'.arr W = ρ.arr W ∧
      ρ'.arr F = ρ.arr F) ρ := by
  have hw1 : 1 < 2 ^ w := by omega
  have hw' : 0 < 2 ^ w := Nat.two_pow_pos w
  have hc' : CNT < 2 ^ w := by omega
  have hite : ∀ (c : Prop) [Decidable c], (if c then 1 else 0) < 2 ^ w := fun c _ => by
    split <;> omega
  have n1 : ∀ i, 2 ≤ i → i ≤ 13 → one ≠ t + i := fun i h₁ h₂ => by omega
  have z1 : ∀ i, 2 ≤ i → i ≤ 13 → zv ≠ t + i := fun i h₁ h₂ => by omega
  have hsj : srt[p]?.getD 0 = sj srt p := rfl
  have g1 := getD_tab tl hjM
  have g2 := getD_tab hd hjM
  have g3 := getD_tab f hjM
  have g4 := getD_tab st hjM
  have hjT : sj srt p < (tab M tl).length := by simpa using hjM
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hND
  obtain ⟨⟨oE, oS, oT, oH, oW, oF⟩, ⟨eS, eT, eH, eW, eF⟩, -⟩ := hND
  have y1 := Ne.symm oE
  have y2 := Ne.symm oS
  have y3 := Ne.symm oT
  have y4 := Ne.symm oH
  have y5 := Ne.symm oW
  have y6 := Ne.symm oF
  have y7 := Ne.symm eS
  have y8 := Ne.symm eT
  have y9 := Ne.symm eH
  have y10 := Ne.symm eW
  have y11 := Ne.symm eF
  simp only [ne_eq] at y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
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
  have o12 := n1 12 (by norm_num) (by norm_num)
  have o13 := n1 13 (by norm_num) (by norm_num)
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
  have z12 := z1 12 (by norm_num) (by norm_num)
  have z13 := z1 13 (by norm_num) (by norm_num)
  clear n1 z1
  have hpS : p < (ρ.arr S).length := by rw [hS]; exact hp
  by_cases ha : tl (sj srt p) = PT <;> by_cases hb : hd (sj srt p) = PH <;>
    by_cases hst : st (sj srt p) = 0
  all_goals
    try have hE' := hE hst
    wp_simp [grpBody, hi, hS, hT, hH, hW, hF, h1, hz, h8, h9, h10, h11, hsj, g1, g2, g3, g4,
      hjT, hjM, hpS, hOFF, ha, hb, hst, hw, hw1, hw', hc', hite, htl, hhd, oE, oS, oT, oH, oW, oF,
      eS, eT, eH, eW, eF, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, o2, o3, o4, o5, o6, o7,
      o8, o9, o10, o11, o12, o13, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13]
  all_goals
    try rw [← ha]
    try rw [← hb]
    simp only [length_tab, hp, hjM, htl, hhd, true_and]
    norm_num
  all_goals exact hE ‹_›

/-- Writing the next entry after a prefix. -/
private theorem set_prefix {α : Type*} (pre l : List α) {k : ℕ} (hk : pre.length = k)
    (hl : k < l.length) (v : α) :
    (pre ++ l.drop k).set k v = (pre ++ [v]) ++ l.drop (k + 1) := by
  subst hk
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.append_assoc]
  congr 1
  rw [List.drop_eq_getElem_cons hl, List.set_cons_zero, List.singleton_append]

/-- The pass over the positions: `OFF[p] := gsAt p` for every position `p < A`, the carried
values in `E`, then `OFF[A] := OFF[A + 1] :=` the number of carried values. -/
def grpPass (t nv one zv S T H W F OFF E : ℕ) : Stmt :=
  .seq (.const (t + 8) 0) <| .seq (.const (t + 9) 0) <|
  .seq (forLoop t nv (t + 1) one (grpBody t one zv S T H W F OFF E)) <|
  .seq (.store OFF nv (t + 9)) <| .seq (.alu .add (t + 2) nv one) (.store OFF (t + 2) (t + 9))

section Grp

variable {srt : List ℕ} {tl hd f st : ℕ → ℕ}

/-- At most `p` positions before `p` carry. -/
theorem Groups.cntAt_le (p : ℕ) : cntAt srt st p ≤ p :=
  (List.length_filter_le _ _).trans (by simp)

/-- No position before `0` carries. -/
theorem Groups.cntAt_zero : cntAt srt st 0 = 0 := rfl

/-- The values carried before `b` are as many as the carrying positions before `b`. -/
theorem Groups.length_seg_zero (b : ℕ) : (seg srt st f 0 b).length = cntAt srt st b := by
  simp [seg, cntAt]

/-- The offset of the run of a position from the comparison with the position before. -/
theorem Groups.gsAt_succ (k : ℕ) :
    gsAt srt (pairKey tl hd) st (k + 1) =
      if tl (sj srt (k + 1)) = tl (sj srt k) ∧ hd (sj srt (k + 1)) = hd (sj srt k) then
        gsAt srt (pairKey tl hd) st k else cntAt srt st (k + 1) := by
  have e : kq srt (pairKey tl hd) (k + 1) = kq srt (pairKey tl hd) k ↔
      tl (sj srt (k + 1)) = tl (sj srt k) ∧ hd (sj srt (k + 1)) = hd (sj srt k) := by
    simp [kq, pairKey]
  by_cases h : tl (sj srt (k + 1)) = tl (sj srt k) ∧ hd (sj srt (k + 1)) = hd (sj srt k)
  · rw [ite_eq_left h, gsAt, gsAt, startAt_succ_of_eq _ _ (e.2 h)]
  · rw [ite_eq_right h, gsAt, startAt_succ_of_ne _ _ (fun h' => h (e.1 h'))]

/-- The invariant of the pass over the positions after `k` rounds. -/
def GrpInv (t zv S T H W F OFF E A : ℕ) (srt : List ℕ) (tl hd f st : ℕ → ℕ)
    (O0 E0 : List ℕ) (k : ℕ) (ρ : HState) : Prop :=
  ρ.arr S = srt ∧ ρ.arr T = tab A tl ∧ ρ.arr H = tab A hd ∧ ρ.arr W = tab A f ∧
    ρ.arr F = tab A st ∧ ρ.var zv = 0 ∧
    ρ.var (t + 8) = (if k = 0 then 0 else gsAt srt (pairKey tl hd) st (k - 1)) ∧
    ρ.var (t + 9) = cntAt srt st k ∧
    (0 < k → ρ.var (t + 10) = tl (sj srt (k - 1)) ∧ ρ.var (t + 11) = hd (sj srt (k - 1))) ∧
    ρ.arr OFF = tab k (gsAt srt (pairKey tl hd) st) ++ O0.drop k ∧
    ρ.arr E = seg srt st f 0 k ++ E0.drop (cntAt srt st k)

/-- One round of the pass over the positions keeps the invariant. -/
theorem grpStep {t one zv S T H W F OFF E A k : ℕ} {O0 E0 : List ℕ} {ρ : HState}
    (hk : k < A) (hI : GrpInv t zv S T H W F OFF E A srt tl hd f st O0 E0 k ρ)
    (hi : ρ.var t = k) (h1 : ρ.var one = 1) (hA : srt.length = A)
    (hjA : ∀ p < A, sj srt p < A) (hOFF : O0.length = A + 2) (hE : E0.length = cntAt srt st A)
    (hw : A + 1 < 2 ^ w) (htl : ∀ j < A, tl j < 2 ^ w) (hhd : ∀ j < A, hd j < 2 ^ w)
    (hND : [OFF, E, S, T, H, W, F].Nodup) (hone : one < t ∨ t + 13 < one)
    (hzero : zv < t ∨ t + 13 < zv) :
    WP w (grpBody t one zv S T H W F OFF E) (fun c ρ' => c ≤ 20 ∧
      GrpInv t zv S T H W F OFF E A srt tl hd f st O0 E0 (k + 1) ρ') ρ := by
  obtain ⟨hS', hT', hH', hW', hF', hz', h8, h9, hprev, hOk, hEk⟩ := hI
  have hcl := cntAt_le (srt := srt) (st := st) k
  have hc1 : cntAt srt st (k + 1) ≤ cntAt srt st A := cntAt_mono _ _ (by omega)
  have hcs := cntAt_succ srt st k
  have hlenE : (ρ.arr E).length = cntAt srt st A := by
    rw [hEk, List.length_append, length_seg_zero, List.length_drop, hE]
    have := cntAt_mono srt st (show k ≤ A by omega)
    omega
  refine (grpBody_wp (M := A) (p := k) (tl := tl) (hd := hd) (f := f) (st := st) (srt := srt)
    (PT := ρ.var (t + 10)) (PH := ρ.var (t + 11)) hi (by omega) hS' (hjA k hk) hT' hH' hW' hF'
    h1 hz' h8 h9 rfl rfl (by rw [hOk]; simp; omega)
    (fun hs => by rw [hlenE]; rw [ite_eq_left hs] at hcs; omega)
    (by omega) (htl _ (hjA k hk)) (hhd _ (hjA k hk)) hND hone hzero).frame'.mono
    fun c ρ' ⟨⟨hc, r8, r9, r10, r11, rO, rE, rS, rT, rH, rW, rF⟩, hfr⟩ => ?_
  have hz'' : ρ'.var zv = 0 := by
    rw [hfr.var zv (by simp [grpBody, Stmt.Assigns]; omega), hz']
  have g8 : (if tl (sj srt k) = ρ.var (t + 10) ∧ hd (sj srt k) = ρ.var (t + 11) then
      (if k = 0 then 0 else gsAt srt (pairKey tl hd) st (k - 1)) else cntAt srt st k) =
      gsAt srt (pairKey tl hd) st k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [gsAt, startAt, cntAt_zero]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨p10, p11⟩ := hprev hk0
      rw [p10, p11, gsAt_succ]
      simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
  refine ⟨by omega, rS.trans hS', rT.trans hT', rH.trans hH', rW.trans hW', rF.trans hF', hz'',
    by rw [r8, g8]; simp, ?_, fun _ => ⟨by rw [r10]; simp, by rw [r11]; simp⟩, ?_, ?_⟩
  · rw [r9, hcs]
    by_cases hs : st (sj srt k) = 0 <;> simp [hs]
  · rw [rO, g8, hOk, set_prefix _ _ (length_tab _ _) (by rw [hOFF]; omega), tab_succ]
  · rw [rE, seg_succ _ _ _ _ (Nat.zero_le k), hcs]
    by_cases hs : st (sj srt k) = 0
    · simp [hs, hEk]
    · simp only [hs, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hEk, set_prefix _ _ (length_seg_zero _) (by rw [hE]; rw [ite_eq_left hs] at hcs; omega)]

/-- The last two offsets of the pass over the positions. -/
theorem grpExit {t nv one zv S T H W F OFF E A : ℕ} {O0 E0 : List ℕ} {ρ : HState}
    (hI : GrpInv t zv S T H W F OFF E A srt tl hd f st O0 E0 A ρ)
    (hn : ρ.var nv = A) (h1 : ρ.var one = 1) (hOFF : O0.length = A + 2)
    (hE : E0.length = cntAt srt st A) (hw : A + 1 < 2 ^ w) (hOE : OFF ≠ E) :
    WP w (.seq (.store OFF nv (t + 9)) <| .seq (.alu .add (t + 2) nv one)
      (.store OFF (t + 2) (t + 9))) (fun c τ => c ≤ 3 ∧
      τ.arr OFF = tab (A + 2) (offTab srt (pairKey tl hd) st A) ∧
      τ.arr E = seg srt st f 0 A) ρ := by
  obtain ⟨-, -, -, -, -, -, -, h9, -, hOk, hEk⟩ := hI
  have hlenO : (ρ.arr OFF).length = A + 2 := by
    rw [hOk, List.length_append, length_tab, List.length_drop, hOFF]
    omega
  have hO2 : O0.drop A = [O0.getD A 0, O0.getD (A + 1) 0] := by
    refine List.ext_getElem (by simp [hOFF]) fun i h₁ h₂ => ?_
    simp only [List.length_cons, List.length_nil] at h₂
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show A < O0.length by omega)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show A + 1 < O0.length by omega)]
  rw [wp_seq, wp_store, hn, hlenO]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [HState.setArr_var, Machine.AluOp.eval, hn, h1]
  refine ⟨by omega, ?_⟩
  rw [wp_store]
  simp only [HState.setVar_apply, ↓reduceIte, HState.setArr_arr, HState.setVar_arr,
    List.length_set, hlenO, HState.setArr_var, show t + 9 ≠ t + 2 by omega]
  refine ⟨by omega, ?_⟩
  simp only [↓reduceIte, Ne.symm hOE]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hOk, h9, hO2]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [length_tab] at h₂
    simp only [tab, List.getElem_map, List.getElem_range]
    rcases Nat.lt_or_ge i A with hi | hi
    · simp [offTab, hi]
    · rcases (show i = A ∨ i = A + 1 by omega) with rfl | rfl
      · simp [offTab]
      · simp [offTab]
  · rw [hEk, List.drop_eq_nil_of_le (by rw [hE]), List.append_nil]

/-- The pass over the positions, without the frame. -/
theorem grpPass_core {t nv one zv S T H W F OFF E A : ℕ} {σ : HState} (hn : σ.var nv = A)
    (h1 : σ.var one = 1) (hz : σ.var zv = 0) (hA : srt.length = A) (hS : σ.arr S = srt)
    (hjA : ∀ p < A, sj srt p < A) (hT : σ.arr T = tab A tl) (hH : σ.arr H = tab A hd)
    (hW : σ.arr W = tab A f) (hF : σ.arr F = tab A st) (hOFF : (σ.arr OFF).length = A + 2)
    (hE : (σ.arr E).length = cntAt srt st A) (hw : A + 1 < 2 ^ w)
    (htl : ∀ j < A, tl j < 2 ^ w) (hhd : ∀ j < A, hd j < 2 ^ w)
    (hND : [OFF, E, S, T, H, W, F].Nodup) (hnv : nv < t ∨ t + 13 < nv)
    (hone : one < t ∨ t + 13 < one) (hzero : zv < t ∨ t + 13 < zv) :
    WP w (grpPass t nv one zv S T H W F OFF E) (fun c τ => c ≤ 23 * A + 8 ∧
      τ.arr OFF = tab (A + 2) (offTab srt (pairKey tl hd) st A) ∧
      τ.arr E = seg srt st f 0 A) σ := by
  have hOE : OFF ≠ E := by
    intro h
    simp [h] at hND
  rw [grpPass, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq]
  refine forLoop_wp_const A (GrpInv t zv S T H W F OFF E A srt tl hd f st (σ.arr OFF)
      (σ.arr E)) 20
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [grpBody, Stmt.Assigns]) (by simp [grpBody, Stmt.Assigns]; omega)
    (by simp [grpBody, Stmt.Assigns]; omega)
    (by simp [show nv ≠ t + 8 by omega, show nv ≠ t + 9 by omega, hn])
    (by simp [show one ≠ t + 8 by omega, show one ≠ t + 9 by omega, h1]) hw
    (fun k ρ v h => by
      unfold GrpInv at h ⊢
      simpa [show t + 8 ≠ t by omega, show t + 9 ≠ t by omega,
        show t + 10 ≠ t by omega, show t + 11 ≠ t by omega, show zv ≠ t by omega] using h)
    (fun k ρ v h => by
      unfold GrpInv at h ⊢
      simpa [show t + 8 ≠ t + 1 by omega, show t + 9 ≠ t + 1 by omega,
        show t + 10 ≠ t + 1 by omega, show t + 11 ≠ t + 1 by omega,
        show zv ≠ t + 1 by omega] using h)
    ⟨by simpa using hS, by simpa using hT, by simpa using hH, by simpa using hW,
      by simpa using hF, by simp [show zv ≠ t + 8 by omega, show zv ≠ t + 9 by omega, hz],
      by simp, by simp [cntAt_zero], fun h => absurd h (lt_irrefl 0), by simp [tab],
      by simp [seg, cntAt_zero]⟩
    (fun k ρ hk hI hi _ h1' => grpStep hk hI hi h1' hA hjA hOFF hE hw htl hhd hND hone hzero)
    (fun c ρ hc hI _ _ hn' h1' => (grpExit hI hn' h1' hOFF hE hw hOE).mono
      fun c' τ ⟨hc', hO, hE'⟩ => ⟨by nlinarith, hO, hE'⟩)

/-- **The pass over the positions.** -/
theorem grpPass_wp {t nv one zv S T H W F OFF E A : ℕ} {σ : HState} (hn : σ.var nv = A)
    (h1 : σ.var one = 1) (hz : σ.var zv = 0) (hA : srt.length = A) (hS : σ.arr S = srt)
    (hjA : ∀ p < A, sj srt p < A) (hT : σ.arr T = tab A tl) (hH : σ.arr H = tab A hd)
    (hW : σ.arr W = tab A f) (hF : σ.arr F = tab A st) (hOFF : (σ.arr OFF).length = A + 2)
    (hE : (σ.arr E).length = cntAt srt st A) (hw : A + 1 < 2 ^ w)
    (htl : ∀ j < A, tl j < 2 ^ w) (hhd : ∀ j < A, hd j < 2 ^ w)
    (hND : [OFF, E, S, T, H, W, F].Nodup) (hnv : nv < t ∨ t + 13 < nv)
    (hone : one < t ∨ t + 13 < one) (hzero : zv < t ∨ t + 13 < zv) :
    WP w (grpPass t nv one zv S T H W F OFF E) (fun c τ => c ≤ 23 * A + 8 ∧
      τ.arr OFF = tab (A + 2) (offTab srt (pairKey tl hd) st A) ∧
      τ.arr E = seg srt st f 0 A ∧
      Keeps (win t 0 14) (fun B => B = OFF ∨ B = E) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ :=
  (((grpPass_core hn h1 hz hA hS hjA hT hH hW hF hOFF hE hw htl hhd hND hnv hone
    hzero).frame').used_frame
    fun B _ => by simp [grpPass, grpBody, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hO, hE'⟩, hf⟩, hu⟩ => ⟨hk, hO, hE', hf.keeps (fun x h => by
        simp [grpPass, grpBody, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by
        simp [grpPass, grpBody, forLoop, Stmt.Writes] at h
        tauto)
      (by simp [grpPass, grpBody, forLoop, Stmt.Reads])
      (by simp [grpPass, grpBody, forLoop, Stmt.Prints])
      (by simp [grpPass, grpBody, forLoop, Stmt.Moves]), hf.live, hu⟩

end Grp

end GraphLinear.KernelMachine
