import GraphLinear.KernelMachine.MsgProg

/-!
# The kernel procedure on the machine: one round of the queue of the messages

One round of the main loop of the search of the messages (`stepP`): dequeue the next arc `i`
(into `1704`), read its head `v` (into `1705`); if `v` is not a seed, read its arrival code: at
the first arrival record `i + 1` and forward the message of `i`, one longer, to the arcs at `v`
other than the reverse of `i` (`fwdP`); at the second arrival record `A + 1` and forward it to
the reverse of the first arrival; then recompute the loop flag `1703`. The round computes one
step `MsgQueue.bstep` of the pure search (`step_wp`), in at most `30` operations plus `10` per
arc at `v` at the first arrival.
-/

namespace GraphLinear.KernelMachine.MsgProg

open Structured Machine Routines MsgQueue Function

variable {w : ℕ}

/-- The first arrival at the vertex in `1705` of the arc in `1704`. -/
def firstP (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 1725) (t + 1704) (t + 4)) <|
  .seq (.store (a + 1101) (t + 1705) (t + 1725)) <|
  .seq (.load (t + 1708) (a + 1014) (t + 1704)) <|
  .seq (.alu .lt (t + 1714) (t + 1708) (t + 1700)) <|
  .ite (t + 1714)
    (.seq (.load (t + 1713) (a + 1007) (t + 1704)) <|
      .seq (.load (t + 1709) (a + 1015) (t + 1704)) <|
      .seq (.alu .add (t + 1715) (t + 1708) (t + 4)) <| .seq (blockP t a) (fwdP t a))
    .skip

/-- The second arrival (or a later one) at the vertex in `1705`, with the arrival code in
`1707`. -/
def secondP (t a : ℕ) : Stmt :=
  .seq (.alu .lt (t + 1714) (t + 1707) (t + 1716)) <|
  .ite (t + 1714)
    (.seq (.store (a + 1101) (t + 1705) (t + 1716)) <|
      .seq (.load (t + 1708) (a + 1014) (t + 1704)) <|
      .seq (.alu .lt (t + 1714) (t + 1708) (t + 1700)) <|
      .ite (t + 1714)
        (.seq (.alu .sub (t + 1725) (t + 1707) (t + 4)) <|
          .seq (.load (t + 1712) (a + 1007) (t + 1725)) <|
          .seq (.alu .add (t + 1715) (t + 1708) (t + 4)) <|
          .seq (.load (t + 1709) (a + 1015) (t + 1704)) <|
          .seq (.store (a + 1014) (t + 1712) (t + 1715)) <|
          .seq (.store (a + 1015) (t + 1712) (t + 1709))
            (enq (a + 1100) (t + 1702) (t + 4) (t + 1712)))
        .skip)
    .skip

/-- **One round of the search.** -/
def stepP (t a : ℕ) : Stmt :=
  .seq (deq (a + 1100) (t + 1701) (t + 4) (t + 1704)) <|
  .seq (.load (t + 1705) (a + 1006) (t + 1704)) <|
  .seq (.load (t + 1706) (a + 1013) (t + 1705)) <|
  .seq (.ite (t + 1706) .skip
    (.seq (.load (t + 1707) (a + 1101) (t + 1705)) (.ite (t + 1707) (secondP t a) (firstP t a)))) <|
  .alu .lt (t + 1703) (t + 1701) (t + 1702)

/-- The state of the main loop after `p` arcs of the queue are processed. -/
structure MainAt (t a n A S R : ℕ) (tl hd op sn ko : ℕ → ℕ) (s : BSt) (p : ℕ) (ρ : HState) :
    Prop where
  env : Env t a n A S R hd op sn ko ρ
  arr_len : ρ.arr (a + 1014) = tab A s.len
  arr_nm : ρ.arr (a + 1015) = tab A s.nm
  arr_fa : ρ.arr (a + 1101) = tab n s.fa
  queue : QueueAt (a + 1100) (t + 1701) (t + 1702) A (s.q.take p) (s.q.drop p) ρ
  flag : ρ.var (t + 1703) = if p < s.q.length then 1 else 0
  good : Good n A S R tl hd op sn s p

theorem queue_split {q js : List ℕ} {p : ℕ} (hp : p + 1 ≤ q.length) :
    (q ++ js).take (p + 1) = q.take (p + 1) ∧ (q ++ js).drop (p + 1) = q.drop (p + 1) ++ js :=
  ⟨List.take_append_of_le_length hp, List.drop_append_of_le_length hp⟩

/-- **One round of the search** computes one step of the pure search. -/
theorem step_wp {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {s : BSt} {p : ℕ} {ρ : HState}
    (hN : Net n A S R tl hd op sn ko) (h : MainAt t a n A S R tl hd op sn ko s p ρ)
    (hp : p < s.q.length) (hw : n + 2 * A + S + 3 < 2 ^ w) (hR : R < 2 ^ w) :
    WP w (stepP t a) (fun c ρ' => c ≤ 30 + (if sn (hd s.q[p]) = 0 ∧ s.fa (hd s.q[p]) = 0 then
        10 * (ko (hd s.q[p] + 1) - ko (hd s.q[p])) else 0) ∧
      MainAt t a n A S R tl hd op sn ko (bstep A R hd op sn ko s s.q[p]) (p + 1) ρ') ρ := by
  obtain ⟨hE, hlen, hnm, hfa, hq, hflag, hG⟩ := h
  have hG' := good_step hN hG hp
  set i := s.q[p] with hi_def
  have hiq : i ∈ s.q := List.getElem_mem hp
  have hi : i < A := hG.lt i hiq
  have hv : hd i < n := hN.hd_lt hi
  have hqA := hG.length_le
  have hdrop : s.q.drop p = i :: s.q.drop (p + 1) := List.drop_eq_getElem_cons hp
  have htk : (s.q.take p).length = p := by simp; omega
  rw [hdrop] at hq
  have hq1 := hq.deq (show t + 1701 ≠ t + 1702 by omega)
  rw [← take_succ_eq hp, htk] at hq1
  obtain ⟨hlt0, hget0⟩ := hq.getElem_hd
  rw [htk] at hlt0 hget0
  have hvar_hd : ρ.var (t + 1701) = p := by rw [hq.var_hd, htk]
  have hvar_tl : ρ.var (t + 1702) = s.q.length := by
    rw [hq.var_tl, htk]
    simp only [List.length_cons, List.length_drop]
    omega
  have hhd : (ρ.arr (a + 1006))[i]?.getD 0 = hd i := by rw [hE.hd, getD_tab _ hi]
  have hsn : (ρ.arr (a + 1013))[hd i]?.getD 0 = sn (hd i) := by rw [hE.sn, getD_tab _ hv]
  have hfav : (ρ.arr (a + 1101))[hd i]?.getD 0 = s.fa (hd i) := by rw [hfa, getD_tab _ hv]
  have hfale := hG.fa_le hv
  have hlenle := hG.len_le i hi
  have hnmle := hG.nm_le i hi
  have hleni : (ρ.arr (a + 1014))[i]?.getD 0 = s.len i := by rw [hlen, getD_tab _ hi]
  have hnmi : (ρ.arr (a + 1015))[i]?.getD 0 = s.nm i := by rw [hnm, getD_tab _ hi]
  have lHD : (ρ.arr (a + 1006)).length = A := by rw [hE.hd, length_tab]
  have lOP : (ρ.arr (a + 1007)).length = A := by rw [hE.op, length_tab]
  have lSN : (ρ.arr (a + 1013)).length = n := by rw [hE.sn, length_tab]
  have lKO : (ρ.arr (a + 1004)).length = n + 1 := by rw [hE.ko, length_tab]
  have lFA : (ρ.arr (a + 1101)).length = n := by rw [hfa, length_tab]
  have lLEN : (ρ.arr (a + 1014)).length = A := by rw [hlen, length_tab]
  have lNM : (ρ.arr (a + 1015)).length = A := by rw [hnm, length_tab]
  have lQU : (ρ.arr (a + 1100)).length = A := hq.length_eq
  by_cases hs : sn (hd i) = 0
  · by_cases h0 : s.fa (hd i) = 0
    · by_cases hlt : s.len i < R
      · have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (i + 1), s.q⟩
            (fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i)) (s.len i + 1) (s.nm i) := by
          simp [bstep, hs, h0, hlt]
        rw [e] at hG' ⊢
        have hopi : (ρ.arr (a + 1007))[i]?.getD 0 = op i := by rw [hE.op, getD_tab _ hi]
        have hko1 : (ρ.arr (a + 1004))[hd i]?.getD 0 = ko (hd i) := by
          rw [hE.ko, getD_tab _ (by omega)]
        have hko2 : (ρ.arr (a + 1004))[hd i + 1]?.getD 0 = ko (hd i + 1) := by
          rw [hE.ko, getD_tab _ (by omega)]
        have hblk : ko (hd i) + (ko (hd i + 1) - ko (hd i)) ≤ A := by
          have := hN.ko_mono (show hd i ≤ hd i + 1 by omega)
          have := hN.ko_mono (show hd i + 1 ≤ n by omega)
          rw [hN.ko_n] at this
          omega
        wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl,
          firstP, blockP, hfav, h0, lFA, lLEN, lNM, lOP, lKO, hleni, hnmi, hopi, hko1, hko2,
          hE.var_R, hlt]
        have hlen1 : s.len i + 1 < 2 ^ w := by omega
        refine ⟨by omega, by omega, hi, hv, hv, by omega, hv, hi, by omega, hi, hi, hlen1, by omega,
          by omega, by omega, by omega, ?_⟩
        have hfv : ∀ x, x = t ∨ x = t + 4 ∨ x = t + 1000 ∨ x = t + 1400 ∨ x = t + 1700 ∨
            x = t + 1716 ∨ x = t + 1701 → ¬ (fwdP t a).Assigns x := by
          intro x hx
          simp only [fwdP, forLoop, enq, Stmt.Assigns, not_or, not_false_eq_true, true_and]
          omega
        have hfa' : ∀ B, B = a + 1004 ∨ B = a + 1006 ∨ B = a + 1007 ∨ B = a + 1013 ∨
            B = a + 1101 → ¬ (fwdP t a).Writes B := by
          intro B hB
          simp only [fwdP, forLoop, enq, Stmt.Writes, not_or, not_false_eq_true, and_true,
            true_and]
          omega
        refine ((fwd_wp (lo := ko (hd i)) (cnt := ko (hd i + 1) - ko (hd i)) (o := op i)
          (L := s.len i + 1) (N := s.nm i) (len := s.len) (nm := s.nm) (d := s.q.take (p + 1))
          (l := s.q.drop (p + 1)) (A := A) (by simp [hE.var_one]) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp [hlen]) (by simp [hnm])
          (hq1.of_eq (by simp) (by simp) (by simp))
          (by rw [List.take_append_drop]; exact hG.nodup)
          (by rw [List.take_append_drop]; exact hG.lt) (fun j hj => ?_) (by omega)).frame').mono
          fun c σ' ⟨⟨hc, hlen', hnm', hq'⟩, hfr⟩ => ?_
        · rw [List.take_append_drop]
          obtain ⟨k, hk, rfl⟩ := List.mem_range'.1 hj
          have hjA : ko (hd i) + 1 * k < A := hN.lt_of_block hv (by omega)
          have htl : tl (ko (hd i) + 1 * k) = hd i := (hN.tl_eq_iff hjA).2 ⟨by omega, by omega⟩
          exact ⟨hjA, (hG.first_free hN hp hs h0 hjA htl).2⟩
        · have hv1 : σ'.var (t + 1701) = p + 1 := by
            rw [hfr.var _ (hfv _ (by omega))]
            simp
          have hv2 : σ'.var (t + 1702) = s.q.length +
              (fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i)).length := by
            rw [hq'.var_tl]
            simp only [List.length_take, List.length_append, List.length_drop]
            omega
          rw [hv1, hv2]
          refine ⟨by split_ifs <;> omega, by omega, ?_⟩
          refine ⟨hE.of_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by simp [hlen', putAll],
            by simp [hnm', putAll], ?_, ?_, by simp [putAll], hG'⟩
          all_goals try first
            | (simp only [HState.setVar_apply, HState.setVar_arr]
               rw [hfr.var _ (hfv _ (by omega))]; simp)
            | (simp only [HState.setVar_arr]
               rw [hfr.arr _ (hfa' _ (by omega))]; simp)
          · rw [hfa, set_tab]
          · simp only [putAll_q]
            rw [(queue_split hp).1, (queue_split hp).2]
            exact hq'.of_eq (by simp) (by simp) (by simp)
      · have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (i + 1), s.q⟩
            [] (s.len i + 1) (s.nm i) := by simp [bstep, hs, h0, hlt]
        rw [e] at hG' ⊢
        wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl,
          firstP, hfav, h0, lFA, lLEN, hleni, hE.var_R, hlt]
        refine ⟨by omega, by omega, hi, hv, hv, by omega, hv, hi, by split_ifs <;> omega,
          by omega, ?_⟩
        exact ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp), by simp [hlen, putAll], by simp [hnm, putAll],
          by simp [hfa, set_tab, putAll],
          (by simpa [putAll] using hq1.of_eq (by simp) (by simp) (by simp)), by simp [putAll], hG'⟩
    · by_cases hA : s.fa (hd i) ≤ A
      · obtain ⟨hi1, hop1, hl1, hq1'⟩ := hG.second_free hN hp hs h0 hA
        by_cases hlt : s.len i < R
        · have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (A + 1),
              s.q⟩ [op (s.fa (hd i) - 1)] (s.len i + 1) (s.nm i) := by
            simp [bstep, hs, h0, hA, hlt]
          rw [e] at hG' ⊢
          have hopv : (ρ.arr (a + 1007))[s.fa (hd i) - 1]?.getD 0 = op (s.fa (hd i) - 1) := by
            rw [hE.op, getD_tab _ hi1]
          have hcap : s.q.length < A := length_add_lt_of_nodup (d := s.q) (l := [])
            (by simpa using hG.nodup) (by simpa using hG.lt) hop1 (by simpa using hq1') |>.trans_eq'
            (by simp)
          have hdl : (s.q.take (p + 1)).length + (s.q.drop (p + 1)).length = s.q.length := by
            simp only [List.length_take, List.length_drop]
            omega
          wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl,
            secondP, enq, hfav, h0, lFA, lLEN, lNM, lOP, hleni, hnmi, hE.var_R, hlt, hE.var_A1,
            show s.fa (hd i) < A + 1 by omega, hopv]
          have hlen1 : s.len i + 1 < 2 ^ w := by omega
          refine ⟨by omega, by omega, hi, hv, hv, by omega, hv, hi, by omega, by omega, hi1, hlen1,
            hi, hop1, hop1, hcap, by omega, by split_ifs <;> omega, by omega, ?_⟩
          refine ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp), ?_, ?_, by simp [hfa, set_tab, putAll], ?_,
            by simp [putAll], hG'⟩
          · simp only [hlen, HState.setVar_arr, HState.setArr_arr, ↓reduceIte, set_tab, putAll,
              List.mem_singleton, show a + 1014 ≠ a + 1100 by omega,
              show a + 1014 ≠ a + 1015 by omega]
            exact tab_congr fun j _ => Function.update_apply ..
          · simp only [hnm, HState.setVar_arr, HState.setArr_arr, ↓reduceIte, set_tab, putAll,
              List.mem_singleton, show a + 1015 ≠ a + 1100 by omega]
            exact tab_congr fun j _ => Function.update_apply ..
          · have hmin : min (p + 1) s.q.length + (s.q.length - (p + 1)) = s.q.length := by omega
            simp only [putAll_q]
            rw [(queue_split hp).1, (queue_split hp).2]
            exact (hq1.enq (by omega) (by rw [hdl]; exact hcap) _).of_eq (by simp [hmin]) (by simp)
              (by simp [hmin])
        · have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (A + 1), s.q⟩
              [] (s.len i + 1) (s.nm i) := by simp [bstep, hs, h0, hA, hlt]
          rw [e] at hG' ⊢
          wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl,
            secondP, hfav, h0, lFA, lLEN, hleni, hE.var_R, hlt, hE.var_A1,
            show s.fa (hd i) < A + 1 by omega]
          refine ⟨by omega, by omega, hi, hv, hv, by omega, hv, hi, by split_ifs <;> omega,
            by omega, ?_⟩
          exact ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp), by simp [hlen, putAll], by simp [hnm, putAll],
            by simp [hfa, set_tab, putAll],
            (by simpa [putAll] using hq1.of_eq (by simp) (by simp) (by simp)), by simp [putAll],
            hG'⟩
      · have e : bstep A R hd op sn ko s i = s := by simp [bstep, hs, h0, hA]
        rw [e] at hG' ⊢
        wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl,
          secondP, hfav, h0, lFA, hE.var_A1, show ¬ s.fa (hd i) < A + 1 by omega]
        refine ⟨by omega, by omega, hi, hv, hv, by split_ifs <;> omega, by omega, ?_⟩
        exact ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp), by simp [hlen], by simp [hnm], by simp [hfa],
          hq1.of_eq (by simp) (by simp) (by simp), by simp, hG'⟩
  · have e : bstep A R hd op sn ko s i = s := by simp [bstep, hs]
    rw [e] at hG' ⊢
    wp_simp [stepP, deq, hvar_hd, hget0, hE.var_one, hhd, hsn, hs, lHD, lSN, lQU, hvar_tl]
    refine ⟨by omega, by omega, hi, hv, by split_ifs <;> omega, by simp, ?_⟩
    exact ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), by simp [hlen], by simp [hnm], by simp [hfa],
      hq1.of_eq (by simp) (by simp) (by simp), by simp, hG'⟩

end GraphLinear.KernelMachine.MsgProg
