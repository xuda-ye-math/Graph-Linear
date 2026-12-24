import GraphLinear.Routines.PeelMain

/-!
# Peeling on the word RAM: the initialization

The first pass of the peeling routine of `GraphLinear.Routines.Peel`: for every vertex `i < n`
the current degree becomes the length `|R i| = O[i + 1] - O[i]` of its row, and the vertices of
degree below `k` are queued in increasing order (`low R k n`). The pass costs at most `13 n + 6`
operations and ends in the state `PeelAt … [] (low R k n)` of the peeling loop
(`initPass_wp`), with nothing removed.
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset

variable {w : ℕ}

/-- The vertices below `i` whose row is shorter than `k`, in increasing order. -/
def low (R : ℕ → List ℕ) (k i : ℕ) : List ℕ := (List.range i).filter fun v => (R v).length < k

variable {n k : ℕ} {R : ℕ → List ℕ}

theorem low_succ (R : ℕ → List ℕ) (k i : ℕ) :
    low R k (i + 1) = low R k i ++ if (R i).length < k then [i] else [] := by
  rw [low, List.range_succ, List.filter_append, ← low]
  congr 1
  rw [List.filter_singleton]
  split_ifs <;> simp_all

theorem mem_low {i v : ℕ} : v ∈ low R k i ↔ v < i ∧ (R v).length < k := by
  simp [low]

theorem length_low_le (R : ℕ → List ℕ) (k i : ℕ) : (low R k i).length ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

/-- The vertices of short rows are the queue of a loop invariant with nothing removed. -/
theorem good_low : Good n R k [] (low R k n) where
  nodup := by simpa [low] using (List.nodup_range).filter _
  lt x hx := (mem_low.1 (by simpa using hx)).1
  peel := isPeel_nil k
  low x hx := by simpa using (mem_low.1 hx).2
  high v hv hvl := by
    simp only [List.nil_append, mem_low, not_and, not_lt] at hvl
    simpa using hvl hv

/-- The state of the initialization after `i` vertices. -/
structure InitAt (t a O N n k : ℕ) (R : ℕ → List ℕ) (i : ℕ) (ρ : HState) : Prop where
  env : Env t O N n k R ρ
  var_i : ρ.var (t + 6) = i
  flag : ρ.var (t + 5) = if i < n then 1 else 0
  cur : ρ.arr a = tab n fun v => if v < i then (R v).length else 0
  st : ρ.arr (a + 1) = tab n fun v => if v ∈ low R k i then 1 else 0
  par : ρ.arr (a + 2) = tab n fun _ => 0
  queue : QueueAt (a + 3) (t + 3) (t + 4) n [] (low R k i) ρ

/-- One round of the initialization: `cur[i] := O[i + 1] - O[i]`, and `i` is enqueued and
marked queued if this is below `k`. -/
def initRound (t a O : ℕ) : Stmt :=
  .seq (.load (t + 7) O (t + 6)) <| .seq (.alu .add (t + 14) (t + 6) (t + 2)) <|
    .seq (.load (t + 8) O (t + 14)) <| .seq (.alu .sub (t + 11) (t + 8) (t + 7)) <|
    .seq (.store a (t + 6) (t + 11)) <| .seq (.alu .lt (t + 13) (t + 11) (t + 1)) <|
    .seq (.ite (t + 13)
      (.seq (enq (a + 3) (t + 4) (t + 2) (t + 6)) (.store (a + 1) (t + 6) (t + 2))) .skip) <|
    .seq (.alu .add (t + 6) (t + 6) (t + 2)) (.alu .lt (t + 5) (t + 6) t)

/-- The initialization: the constant one, the empty queue, and a round for every vertex. -/
def initPass (t a O : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const (t + 3) 0) <| .seq (.const (t + 4) 0) <|
    .seq (.const (t + 6) 0) <| .seq (.alu .lt (t + 5) (t + 6) t) (.loop (t + 5) (initRound t a O))

theorem initRound_wp {t a O N i : ℕ} {ρ : HState} (hw : n + ofs R n + 2 < 2 ^ w)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa3 : O ≠ a + 3)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa3 : N ≠ a + 3)
    (h : InitAt t a O N n k R i ρ) (hi : i < n) :
    WP w (initRound t a O) (fun c ρ' => c ≤ 12 ∧ InitAt t a O N n k R (i + 1) ρ') ρ := by
  obtain ⟨hE, h6, h5, hcur, hst, hpar, hq⟩ := h
  have hO1 : (ρ.arr O)[i]?.getD 0 = ofs R i := by rw [hE.offs, getD_tab _ (by omega)]
  have hO2 : (ρ.arr O)[i + 1]?.getD 0 = ofs R (i + 1) := by rw [hE.offs, getD_tab _ (by omega)]
  have hOlen : (ρ.arr O).length = n + 1 := by rw [hE.offs, length_tab]
  have hd : ofs R (i + 1) - ofs R i = (R i).length := by rw [ofs_succ]; omega
  have hle : (R i).length ≤ ofs R n := length_le_ofs hi
  have hpn : ofs R (i + 1) ≤ ofs R n := ofs_mono R hi
  have hlow := length_low_le R k i
  have hcur' : ∀ v, Function.update (fun v => if v < i then (R v).length else 0) i (R i).length v =
      if v < i + 1 then (R v).length else 0 := fun v => by
    by_cases hv : v = i
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; split_ifs <;> omega
  have hE' : ∀ ρ' : HState, ρ'.var t = ρ.var t → ρ'.var (t + 1) = ρ.var (t + 1) →
      ρ'.var (t + 2) = ρ.var (t + 2) → ρ'.arr O = ρ.arr O → ρ'.arr N = ρ.arr N →
      Env t O N n k R ρ' := fun ρ' h0 h1 h2 hO hN => hE.of_eq h0 h1 h2 hO hN
  have hflag : (if i + 1 < n then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  by_cases hk : (R i).length < k
  · have hq' := hq.enq (by omega) (by simpa using hlow.trans_lt hi) i
    wp_simp [initRound, enq, h6, hO1, hO2, hOlen, hE.var_one, hE.var_k, hcur, hst, hd, hk,
      set_tab, length_tab, hq.var_tl, hq.length_eq, hE.var_n]
    refine ⟨by omega, by omega, by omega, by omega, hi, by omega, by omega, by omega, hi,
      by omega, hflag, le_rfl, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa, hOa1, hOa3])
      (by simp [hNa, hNa1, hNa3]), by simp, by simp, ?_, ?_, by simp [hpar], ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 1 by omega,
        show a ≠ a + 3 by omega, ↓reduceIte]
      exact tab_congr fun v _ => hcur' v
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, low_succ, hk]
      refine tab_congr fun v _ => ?_
      by_cases hv : v = i
      · subst hv; simp
      · simp [hv]
    · simp only [low_succ, hk, ↓reduceIte]
      exact hq'.of_eq (by simp) (by simp) (by simp)
  · wp_simp [initRound, enq, h6, hO1, hO2, hOlen, hE.var_one, hE.var_k, hcur, hst, hd, hk,
      set_tab, length_tab, hE.var_n]
    refine ⟨by omega, by omega, by omega, by omega, hi, by omega, hflag, by norm_num, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa]) (by simp [hNa]), by simp,
      by simp, ?_, by simp [hst, low_succ, hk], by simp [hpar], ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      exact tab_congr fun v _ => hcur' v
    · rw [low_succ]
      simp only [hk, ↓reduceIte, List.append_nil]
      exact hq.of_eq (by simp) (by simp) (by simp)

/-- **The initialization.** From freshly allocated arrays, the initialization ends with the
current degrees `|R v|`, the vertices of degree below `k` queued in increasing order and
nothing removed, in at most `13 n + 6` operations. -/
theorem initPass_wp {t a O N : ℕ} {ρ : HState} (hw : n + ofs R n + 2 < 2 ^ w)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa3 : O ≠ a + 3)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa3 : N ≠ a + 3)
    (h0 : ρ.var t = n) (h1 : ρ.var (t + 1) = k) (hO : ρ.arr O = tab (n + 1) (ofs R))
    (hN : ∀ v < n, ∀ j < (R v).length, (ρ.arr N)[ofs R v + j]? = (R v)[j]?)
    (ha : ρ.arr a = tab n fun _ => 0) (ha1 : ρ.arr (a + 1) = tab n fun _ => 0)
    (ha2 : ρ.arr (a + 2) = tab n fun _ => 0) (ha3 : (ρ.arr (a + 3)).length = n) :
    WP w (initPass t a O) (fun c ρ' => c ≤ 13 * n + 6 ∧
      PeelAt t a O N n k R [] (low R k n) ρ') ρ := by
  wp_simp [initPass, h0]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_le n (fun i ρ' => InitAt t a O N n k R i ρ') (fun _ => 12)
    (fun i ρ' hi h => by rw [h.flag]; split_ifs <;> simp <;> omega)
    (fun i ρ' hi h => initRound_wp hw hOa hOa1 hOa3 hNa hNa1 hNa3 h hi)
    (fun c ρ' hc h => ?_) ?_
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    refine ⟨by omega, ?_⟩
    refine ⟨h.env, good_low, ?_, ?_, ⟨fun _ => 0, h.par, fun _ _ => rfl,
      fun i hi => by simp at hi⟩, h.queue⟩
    · rw [h.cur]; exact tab_congr fun v hv => by simp [hv]
    · rw [h.st]; exact tab_congr fun v _ => by simp [stOf]
  · refine ⟨⟨by simp [h0], by simp [h1], by simp, by simp [hO], by simpa using hN⟩,
      by simp, by simp, ?_, ?_, by simp [ha2], ?_⟩
    · simp only [HState.setVar_arr, ha]; exact tab_congr fun v _ => by simp
    · simp only [HState.setVar_arr, ha1]; exact tab_congr fun v _ => by simp [low]
    · exact QueueAt.empty (by simpa using ha3) (by simp) (by simp)

end GraphLinear.Routines.Peel
