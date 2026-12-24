import GraphLinear.KernelMachine.FreePeelScan
import GraphLinear.Routines.PeelMain

/-!
# The block of the free trees: the rounds of leaf removal on the word RAM

The phase `freePeelPhase` (`KernelMachine/FreeProg.lean`) computes the rounds `freeRnd` of
simultaneous leaf removal on the free vertices into the array `a + 1101`.

* The initialization (`FreePeel.initRound_wp`, at most `13` operations per vertex) sets the
  degrees `DG[v] = deg v`, the rounds `RD[v] = 0` and enqueues the initial leaves `lowF`, the
  free vertices with at most one neighbour.
* One removal (`FreePeel.mainRound_wp`, at most `12 |R x| + 10` operations) dequeues `x` and
  scans its row; the invariant `FreePeel.FMainAt` of the loop holds the remaining degrees, the
  rounds of the whole history and the invariant `FreeRounds.FGood` on lists. The loop ends
  with every free vertex removed (`FreePeel.mainLoop_wp`).
* **`freePeel_wp`**: the phase costs at most `40 n + 20 |H| + 20` operations, leaves
  `tab n (freeRnd n (row H) kd)` in the array `a + 1101`, and changes only its own variables and
  the arrays `a + 1100`, `a + 1101`, `a + 1102`.
-/

namespace GraphLinear.KernelMachine

open Structured Structured.Incidence Machine Routines Routines.Peel FreeRounds

namespace FreePeel

variable {w : ℕ}

/-! ### The loop of removals -/

/-- The state of the loop of removals after the removal of `d`, with the queue `l`. -/
structure FMainAt (t a n : ℕ) (H : List (ℕ × ℕ)) (kd : ℕ → ℕ) (d l : List ℕ) (ρ : HState) :
    Prop where
  env : FEnv t a n H ρ
  good : FGood n (row H) kd d l
  dg : ρ.arr (a + 1100) = tab n (rdeg (row H) d)
  rd : ρ.arr (a + 1101) = tab n fun v => if v ∈ d ++ l then freeRnd n (row H) kd v else 0
  queue : QueueAt (a + 1102) (t + 3228) (t + 3229) n d l ρ

/-- **One removal**: dequeue `x`, compute its round plus one, and scan its row, in at most
`12 |R x| + 10` operations. -/
theorem mainRound_wp {t a n : ℕ} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ} {d l : List ℕ} {x : ℕ}
    {ρ : HState} (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n)
    (hw : 2 * n + H.length + 4 < 2 ^ w) (h : FMainAt t a n H kd d (x :: l) ρ) :
    WP w (freePeelRound t a) (fun c ρ' => c ≤ 12 * deg H x + 10 ∧
      FMainAt t a n H kd (d ++ [x]) (l ++ (row H x).filter fun u => rdeg (row H) d u = 2) ρ' ∧
      (ρ'.var (t + 3238) = 0 ↔ l ++ (row H x).filter (fun u => rdeg (row H) d u = 2) = []))
      ρ := by
  obtain ⟨hE, hg, hdg, hrd, hq⟩ := h
  have hxn : x < n := hg.lt x (by simp)
  have hxd : x ∉ d := hg.not_mem
  obtain ⟨hlt0, hv0⟩ := hq.getElem_hd
  have hO1 : (ρ.arr (a + 3))[x]?.getD 0 = off H x := by rw [hE.offs, getD_tab _ (by omega)]
  have hO2 : (ρ.arr (a + 3))[x + 1]?.getD 0 = off H (x + 1) := by
    rw [hE.offs, getD_tab _ (by omega)]
  have hOlen : (ρ.arr (a + 3)).length = n + 1 := by rw [hE.offs, length_tab]
  have hRx : (ρ.arr (a + 1101))[x]?.getD 0 = freeRnd n (row H) kd x := by
    rw [hrd, getD_tab _ hxn]
    simp
  have hRlen : (ρ.arr (a + 1101)).length = n := by rw [hrd, length_tab]
  have hrx := rnd_lt hF hxn
  have hpn : off H (x + 1) ≤ H.length := off_le_length hHn (by omega)
  have hql := hq.length_le
  simp only [List.length_cons] at hql
  wp_simp [freePeelRound, deq, hq.var_hd, hv0, hE.var_one, hRx, hRlen, hO1, hO2, hOlen]
  refine ⟨hlt0, by omega, hxn, by omega, by omega, by omega, by omega, by split_ifs <;> omega,
    ?_⟩
  refine (scan_wp (l := l) hF hHn hg hw ?_).mono fun c ρ' ⟨hc, hS⟩ => ?_
  · refine ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp), by simp, by simp, by simp,
      by simp, ?_, ?_, ?_, ?_⟩
    · simp [off_succ]
    · simp only [HState.setVar_arr, hdg]
      exact tab_congr fun v _ => (curScan_zero _ d x v).symm
    · simp only [HState.setVar_arr, hrd, newF_zero, List.append_nil]
      exact tab_congr fun v _ => by simp
    · rw [newF_zero, List.append_nil]
      exact (hq.deq (by omega)).of_eq (by simp) (by simp) (by simp)
  · have h3 := hS.queue.var_hd
    have h4 := hS.queue.var_tl
    have hnl : newF (row H) d x (deg H x) = (row H x).filter fun u => rdeg (row H) d u = 2 :=
      newF_length _ _ _
    have hSr := hS.rd
    have hSq := hS.queue
    rw [hnl] at hSr hSq h4
    refine ⟨by split_ifs <;> omega, by omega, ⟨hS.env.of_eq (by simp) (by simp) (by simp)
      (by simp), hg.step hF, ?_, by simpa using hSr, hSq.setVar (by omega) (by omega) _⟩,
      ?_⟩
    · simp only [HState.setVar_arr, hS.dg]
      exact tab_congr fun u hu => curScan_length hF.sym hxn hxd hu
    · rw [h3, h4]
      by_cases hL : l ++ (row H x).filter (fun u => rdeg (row H) d u = 2) = []
      · simp [hL]
      · have := List.length_pos_iff.2 hL
        simp only [hL, iff_false]
        intro h0
        split_ifs at h0 with hh
        exact hh (Nat.lt_add_of_pos_right this)

/-- **The loop of removals.** From the state after the removal of `d` with the queue `l`, the
loop removes queued vertices until the queue is empty, at a cost of at most `11` per removed
vertex plus `12` per entry of its row, plus one. -/
theorem mainLoop_wp {t a n : ℕ} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ} {d l : List ℕ} {ρ : HState}
    (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n) (hw : 2 * n + H.length + 4 < 2 ^ w)
    (h : FMainAt t a n H kd d l ρ) (hf : ρ.var (t + 3238) = 0 ↔ l = []) :
    WP w (.loop (t + 3238) (freePeelRound t a)) (fun c ρ' => ∃ d', FMainAt t a n H kd d' [] ρ' ∧
      c + 11 * d.length + 12 * rowSum (row H) d ≤ 11 * d'.length + 12 * rowSum (row H) d' + 1)
      ρ := by
  refine wp_loop (fun c ρ' => ∃ d' l', FMainAt t a n H kd d' l' ρ' ∧
      (ρ'.var (t + 3238) = 0 ↔ l' = []) ∧
      c + 11 * d.length + 12 * rowSum (row H) d ≤ 11 * d'.length + 12 * rowSum (row H) d')
    (fun ρ' => n - ρ'.var (t + 3228)) ?_ ?_ ⟨d, l, h, hf, by omega⟩
  · rintro c ρ' ⟨d', l', hP, hf', hc⟩ hne
    obtain ⟨x, l'', rfl⟩ : ∃ x l'', l' = x :: l'' := by
      cases l' with
      | nil => exact absurd (hf'.2 rfl) hne
      | cons x l'' => exact ⟨x, l'', rfl⟩
    have h3 := hP.queue.var_hd
    have hle := hP.queue.length_le
    simp only [List.length_cons] at hle
    refine (mainRound_wp hF hHn hw hP).mono fun c' ρ'' ⟨hc', hP', hf''⟩ =>
      ⟨⟨_, _, hP', hf'', ?_⟩, ?_⟩
    · rw [List.length_append, List.length_singleton, rowSum_append_singleton]
      have : (row H x).length = deg H x := rfl
      omega
    · rw [hP'.queue.var_hd, h3, List.length_append, List.length_singleton]
      omega
  · rintro c ρ' ⟨d', l', hP, hf', hc⟩ h0
    obtain rfl := hf'.1 h0
    exact ⟨d', hP, by omega⟩

/-! ### The initialization -/

theorem setTab_lt_succ {m k v : ℕ} {f g : ℕ → ℕ} (hv : v = f k) :
    (tab m fun i => if i < k then f i else g i).set k v =
      tab m fun i => if i < k + 1 then f i else g i := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp [hv]
  · simp only [h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- The state of the initialization after `i` vertices, from the initial contents `g0`, `r0` of
the arrays of the degrees and of the rounds. -/
structure FInitAt (t a n : ℕ) (H : List (ℕ × ℕ)) (kd g0 r0 : ℕ → ℕ) (i : ℕ) (ρ : HState) :
    Prop where
  env : FEnv t a n H ρ
  two : ρ.var (t + 3227) = 2
  zero : ρ.var (t + 3201) = 0
  kinds : ρ.arr (a + 1003) = tab n kd
  dg : ρ.arr (a + 1100) = tab n fun v => if v < i then deg H v else g0 v
  rd : ρ.arr (a + 1101) = tab n fun v => if v < i then 0 else r0 v
  queue : QueueAt (a + 1102) (t + 3228) (t + 3229) n [] (lowF (row H) kd i) ρ

/-- **One vertex of the initialization**, in at most `13` operations. -/
theorem initRound_wp {t a n i : ℕ} {H : List (ℕ × ℕ)} {kd g0 r0 : ℕ → ℕ} {ρ : HState}
    (hHn : ∀ p ∈ H, p.1 < n) (hw : 2 * n + H.length + 4 < 2 ^ w)
    (h : FInitAt t a n H kd g0 r0 i ρ) (hi : i < n) (hv : ρ.var (t + 3220) = i) :
    WP w (freePeelInit t a) (fun c ρ' => c ≤ 13 ∧ FInitAt t a n H kd g0 r0 (i + 1) ρ') ρ := by
  obtain ⟨hE, h2, h0, hK, hdg, hrd, hq⟩ := h
  have hO1 : (ρ.arr (a + 3))[i]?.getD 0 = off H i := by rw [hE.offs, getD_tab _ (by omega)]
  have hO2 : (ρ.arr (a + 3))[i + 1]?.getD 0 = off H (i + 1) := by
    rw [hE.offs, getD_tab _ (by omega)]
  have hOlen : (ρ.arr (a + 3)).length = n + 1 := by rw [hE.offs, length_tab]
  have hd : off H (i + 1) - off H i = deg H i := by rw [off_succ]; omega
  have hpn : off H (i + 1) ≤ H.length := off_le_length hHn (by omega)
  have hKi : (ρ.arr (a + 1003))[i]?.getD 0 = kd i := by rw [hK, getD_tab _ hi]
  have hKlen : (ρ.arr (a + 1003)).length = n := by rw [hK, length_tab]
  have hlow := length_lowF_le (row H) kd i
  have hdg' : (ρ.arr (a + 1100)).set i (deg H i) =
      tab n fun v => if v < i + 1 then deg H v else g0 v := by
    rw [hdg]; exact setTab_lt_succ rfl
  have hrd' : (ρ.arr (a + 1101)).set i 0 = tab n fun v => if v < i + 1 then 0 else r0 v := by
    rw [hrd]; exact setTab_lt_succ (f := fun _ => 0) rfl
  have hlen1 : (ρ.arr (a + 1100)).length = n := by rw [hdg, length_tab]
  have hlen2 : (ρ.arr (a + 1101)).length = n := by rw [hrd, length_tab]
  have hE' : ∀ ρ' : HState, ρ'.var t = ρ.var t → ρ'.var (t + 4) = ρ.var (t + 4) →
      ρ'.arr (a + 2) = ρ.arr (a + 2) → ρ'.arr (a + 3) = ρ.arr (a + 3) → FEnv t a n H ρ' :=
    fun ρ' h0 h1 h2 h3 => hE.of_eq h0 h1 h2 h3
  by_cases hc : kd i = 1 ∧ deg H i < 2
  · have hq' := hq.enq (by omega) (by simpa using hlow.trans_lt hi) i
    have hlow' : lowF (row H) kd (i + 1) = lowF (row H) kd i ++ [i] := by
      rw [lowF_succ]
      simp [hc.1, show (row H i).length < 2 from hc.2]
    wp_simp [freePeelInit, enq, hv, hO1, hO2, hOlen, hE.var_one, hd, hdg', hrd', h2, h0, hKi,
      hc.1, hc.2, hlen1, hlen2, hKlen, hq.var_tl, hq.length_eq]
    have hdH := deg_le_length H i
    refine ⟨by omega, by omega, by omega, by omega, hi, hi, hi, by omega, by omega, by omega,
      by simpa using hlow.trans_lt hi, by omega, le_rfl, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp), by simp [h2], by simp [h0],
      by simp [hK], by simp, by simp, ?_⟩
    rw [hlow']
    exact hq'.of_eq (by simp) (by simp) (by simp)
  · have hlow' : lowF (row H) kd (i + 1) = lowF (row H) kd i := by
      rw [lowF_succ]
      have hc' : ¬ (kd i = 1 ∧ (row H i).length < 2) := hc
      simp only [hc', ↓reduceIte, List.append_nil]
    have hm : ((if deg H i < 2 then 1 else 0) * if kd i = 1 then 1 else 0) = 0 := by
      by_cases hk : kd i = 1
      · have hd : ¬ deg H i < 2 := fun hd => hc ⟨hk, hd⟩
        simp [hd]
      · simp [hk]
    wp_simp [freePeelInit, enq, hv, hO1, hO2, hOlen, hE.var_one, hd, hdg', hrd', h2, h0, hKi,
      hlen1, hlen2, hKlen, hm]
    have hdH := deg_le_length H i
    refine ⟨by omega, by omega, by omega, by omega, hi, hi, hi, by split_ifs <;> omega,
      by split_ifs <;> omega, by omega, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp), by simp [h2], by simp [h0],
      by simp [hK], by simp, by simp, ?_⟩
    rw [hlow']
    exact hq.of_eq (by simp) (by simp) (by simp)

theorem FInitAt.setVar {t a n i : ℕ} {H : List (ℕ × ℕ)} {kd g0 r0 : ℕ → ℕ} {ρ : HState}
    (h : FInitAt t a n H kd g0 r0 i ρ) {y : ℕ} (h0 : y ≠ t) (h4 : y ≠ t + 4)
    (h27 : y ≠ t + 3227) (h01 : y ≠ t + 3201) (h28 : y ≠ t + 3228) (h29 : y ≠ t + 3229)
    (v : ℕ) : FInitAt t a n H kd g0 r0 i (ρ.setVar y v) :=
  ⟨h.env.of_eq (by simp [Ne.symm h0]) (by simp [Ne.symm h4]) (by simp) (by simp),
    by simp [Ne.symm h27, h.two], by simp [Ne.symm h01, h.zero], by simp [h.kinds],
    by simp [h.dg], by simp [h.rd], h.queue.setVar h28 h29 v⟩

theorem rowSum_le {n : ℕ} {H : List (ℕ × ℕ)} (hHn : ∀ p ∈ H, p.1 < n) {d : List ℕ}
    (hnd : d.Nodup) (hlt : ∀ x ∈ d, x < n) : rowSum (row H) d ≤ H.length := by
  rw [← off_eq_length hHn]
  exact sum_map_le_of_nodup hnd hlt fun x => (row H x).length

/-- The rounds of leaf removal into the array `a + 1101`, in at most `40 n + 20 |H| + 20`
operations. -/
theorem freePeel_core {t a n : ℕ} {σ : HState} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ}
    (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 3201) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hK : σ.arr (a + 1003) = tab n kd)
    (hDG : (σ.arr (a + 1100)).length = n) (hRD : (σ.arr (a + 1101)).length = n)
    (hQU : (σ.arr (a + 1102)).length = n) (hw : 2 * n + H.length + 4 < 2 ^ w) :
    WP w (freePeelPhase t a) (fun c τ => c ≤ 40 * n + 20 * H.length + 20 ∧
      τ.arr (a + 1101) = tab n (freeRnd n (row H) kd)) σ := by
  have hE : FEnv t a n H σ := ⟨hn, h1, a2, a3⟩
  unfold freePeelPhase
  wp_simp
  refine ⟨by omega, ?_⟩
  set g0 : ℕ → ℕ := fun v => (σ.arr (a + 1100))[v]?.getD 0 with hg0
  set r0 : ℕ → ℕ := fun v => (σ.arr (a + 1101))[v]?.getD 0 with hr0
  have hA : ∀ y, y = t + 3220 ∨ y = t ∨ y = t + 4 → ¬ (freePeelInit t a).Assigns y := by
    intro y hy
    simp only [freePeelInit, enq, Stmt.Assigns, or_false, false_or]
    omega
  refine forLoop_wp_const n (fun i ρ => FInitAt t a n H kd g0 r0 i ρ) 13 (by omega) (by omega)
    (by omega) (by omega) (by omega) (hA _ (Or.inl rfl)) (hA _ (Or.inr (Or.inl rfl)))
    (hA _ (Or.inr (Or.inr rfl))) (by simp [hn]) (by simp [h1])
    (by omega) (fun k ρ v h => h.setVar (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) v)
    (fun k ρ v h => h.setVar (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v)
    ?_ (fun k ρ hk hP hi _ _ => initRound_wp hHn hw hP hk hi) ?_
  · refine ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp), by simp, by simp [h0],
      by simp [hK], ?_, ?_, QueueAt.empty (by simpa using hQU) (by simp) (by simp)⟩
    · simp only [HState.setVar_arr]
      exact (eq_tab hDG).trans (tab_congr fun v _ => by simp [hg0])
    · simp only [HState.setVar_arr]
      exact (eq_tab hRD).trans (tab_congr fun v _ => by simp [hr0])
  · intro c ρ hc hP hi hf hlim hone
    have hq := hP.queue
    have hM : FMainAt t a n H kd [] (lowF (row H) kd n)
        (ρ.setVar (t + 3238) (if ρ.var (t + 3228) < ρ.var (t + 3229) then 1 else 0)) := by
      refine ⟨hP.env.of_eq (by simp) (by simp) (by simp) (by simp), FGood.init hF, ?_, ?_,
        hq.setVar (by omega) (by omega) _⟩
      · simp only [HState.setVar_arr, hP.dg]
        exact tab_congr fun v hv => by simp [hv, deg]
      · simp only [HState.setVar_arr, hP.rd]
        refine tab_congr fun v hv => ?_
        simp only [hv, ↓reduceIte, List.nil_append]
        split_ifs with hm
        · obtain ⟨-, hk, hl⟩ := mem_lowF.1 hm
          exact (rnd_eq_zero_of_length hF hv hk (by omega)).symm
        · rfl
    have hfl : (ρ.setVar (t + 3238) (if ρ.var (t + 3228) < ρ.var (t + 3229) then 1 else 0)).var
        (t + 3238) = 0 ↔ lowF (row H) kd n = [] := by
      rw [HState.setVar_apply]
      simp only [↓reduceIte, hq.var_hd, hq.var_tl, List.length_nil, Nat.zero_add]
      by_cases hL : lowF (row H) kd n = []
      · simp [hL]
      · have := List.length_pos_iff.2 hL
        simp only [hL, iff_false]
        intro h0
        split_ifs at h0
    refine ⟨by split_ifs <;> omega, (mainLoop_wp hF hHn hw hM hfl).mono ?_⟩
    rintro c' τ ⟨d', hM', hc'⟩
    have hlen := hM'.queue.length_le
    have hrs := rowSum_le hHn (by simpa using hM'.good.nodup)
      (fun x hx => hM'.good.lt x (by simpa using hx))
    simp only [List.length_nil, mul_zero, add_zero] at hc' hlen
    have e0 : rowSum (row H) [] = 0 := rfl
    rw [e0, mul_zero, add_zero] at hc'
    refine ⟨by omega, ?_⟩
    rw [hM'.rd]
    refine tab_congr fun v hv => ?_
    by_cases hk : kd v = 1
    · simp [hM'.good.complete hF v hv hk]
    · simp [rnd_of_not_free hk]

end FreePeel

open FreePeel

/-- **The rounds of leaf removal on the word RAM.** The phase `freePeelPhase` leaves the rounds
`freeRnd` of simultaneous leaf removal on the free vertices in the array `a + 1101`, in at most
`40 n + 20 |H| + 20` operations; it assigns only its variables `t + 3220, …, t + 3239` and writes
only the arrays `a + 1100`, `a + 1101`, `a + 1102`. -/
theorem freePeel_wp {w n t a : ℕ} {σ : HState} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ}
    (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n) (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 3201) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (σ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : σ.arr (a + 3) = tab (n + 1) (off H)) (hK : σ.arr (a + 1003) = tab n kd)
    (hDG : (σ.arr (a + 1100)).length = n) (hRD : (σ.arr (a + 1101)).length = n)
    (hQU : (σ.arr (a + 1102)).length = n) (hw : 2 * n + H.length + 4 < 2 ^ w) :
    WP w (freePeelPhase t a) (fun c τ => c ≤ 40 * n + 20 * H.length + 20 ∧
      τ.arr (a + 1101) = tab n (freeRnd n (row H) kd) ∧
      Keeps (freePeelV t) (fun B => B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨hr, hp, hm, hpu⟩ := (freePhases_syn (t := t) (a := a)).2.1
  refine ((freePeel_core hF hHn hn h1 h0 a2 a3 hK hDG hRD hQU hw).frame'.used_frame
    fun A _ => hpu A).mono fun c τ ⟨⟨⟨hc, hR⟩, hfr⟩, hu⟩ => ⟨hc, hR, ?_, hfr.live, hu⟩
  exact hfr.keeps (fun x hx => freePeelPhase_assigns hx) (fun B hB => freePeelPhase_writes hB)
    hr hp hm

end GraphLinear.KernelMachine
