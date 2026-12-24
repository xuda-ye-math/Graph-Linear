import GraphLinear.Routines.PeelScan

/-!
# Peeling on the word RAM: the main loop

The outer loop of the peeling routine of `GraphLinear.Routines.Peel`: while the queue is
nonempty, remove its first vertex `v` (state code `2`) and scan its row
(`GraphLinear.Routines.PeelScan`).

`Good n R k d l` is the invariant on lists after the removal of `d` with the queue `l`: the
history `d ++ l` has no repetitions, `d` is a peeling list, every queued vertex has fewer than
`k` remaining neighbours and every other vertex at least `k`. `PeelAt … d l ρ` adds the arrays:
the current degrees are the remaining degrees `rdeg R d`, the state codes are `stOf d l`, the
attachments satisfy `ParOK R d` and the queue holds `d`, `l`. One round preserves it
(`Good.step`, `ParOK.step`, `mainRound_wp`, at most `19 |R v| + 10` operations), and the loop
ends with an empty queue, so `d` is a maximal peeling list (`mainLoop_wp`), in at most
`11 |d| + 19 ∑_{x ∈ d} |R x| + 1` operations.
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset

variable {w : ℕ}

/-- The invariant of the peeling loop on lists, after the removal of `d` with the queue `l`. -/
structure Good (n : ℕ) (R : ℕ → List ℕ) (k : ℕ) (d l : List ℕ) : Prop where
  nodup : (d ++ l).Nodup
  lt : ∀ x ∈ d ++ l, x < n
  peel : IsPeel R k d
  low : ∀ x ∈ l, rdeg R d x < k
  high : ∀ v < n, v ∉ d ++ l → k ≤ rdeg R d v

variable {n k : ℕ} {R : ℕ → List ℕ} {d l : List ℕ} {v : ℕ}

theorem newQ_length (R : ℕ → List ℕ) (k : ℕ) (d l : List ℕ) (v : ℕ) :
    newQ R k d l v (R v).length =
      (R v).filter fun u => u ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) u < k := by
  rw [newQ, List.take_length]

/-- **One round on lists.** Removing the first queued vertex `v` and enqueueing the untouched
neighbours whose remaining degree falls below `k` preserves the invariant. -/
theorem Good.step (hR : SymRows n R) (h : Good n R k d (v :: l)) :
    Good n R k (d ++ [v]) (l ++ newQ R k d l v (R v).length) := by
  have hv : v < n := h.lt v (by simp)
  have hvd : v ∉ d := fun hvd => (List.nodup_append.1 h.nodup).2.2 v hvd v (by simp) rfl
  refine ⟨nodup_newQ (hR.nodup v hv) h.nodup, fun x hx => ?_, h.peel.append (h.low v (by simp)),
    fun x hx => ?_, fun u hu hun => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx | hx
    · exact h.lt x (by simp [hx])
    · exact hv
    · exact h.lt x (by simp [hx])
    · exact hR.lt v hv x (List.mem_of_mem_take (mem_newQ hx).1)
  · rcases List.mem_append.1 hx with hx | hx
    · exact (rdeg_anti (fun y hy => List.mem_append_left _ hy) x).trans_lt
        (h.low x (List.mem_cons_of_mem _ hx))
    · exact (mem_newQ hx).2.2
  · simp only [List.mem_append, List.mem_singleton, not_or] at hun
    obtain ⟨⟨hud, huv⟩, hul, huA⟩ := hun
    have hk := h.high u hu (by simp [hud, huv, hul])
    by_cases huR : u ∈ R v
    · by_contra hlt
      exact huA (by rw [newQ_length]; simp [huR, hud, huv, hul]; omega)
    · have hvu : v ∉ R u := fun hvu => huR (hR.symm u hu v hvu)
      rwa [rdeg_append_of_not_mem (hR.nodup u hu) hvd hvu]

/-- **Attachments after one round.** Recording for the removed vertex `v` a neighbour `u + 1`
that was not removed before, or `0` if all its neighbours were removed before, extends the
attachments. -/
theorem ParOK.step {par : ℕ → ℕ} (h : ParOK R d par) (hvd : v ∉ d) {pv : ℕ}
    (h0 : pv = 0 → ∀ u ∈ R v, u ∈ d) (h1 : ∀ u, pv = u + 1 → u ∈ R v ∧ u ∉ d) :
    ParOK R (d ++ [v]) (Function.update par v pv) := by
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hx
    rw [Function.update_of_ne hx.2]
    exact h.1 x hx.1
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : d[i] ≠ v := fun e => hvd (e ▸ List.getElem_mem hi)
      simp only [List.getElem_append_left hi, List.take_append_of_le_length hi.le,
        Function.update_of_ne hne]
      exact h.2 i hi
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        List.take_left', Function.update_self]
      exact ⟨h0, h1⟩

/-- After the scan of the whole row of `v`, the current degrees are the remaining degrees after
the removal of `v`. -/
theorem curScan_length (hR : SymRows n R) (hv : v < n) (hvd : v ∉ d) {u : ℕ} (hu : u < n) :
    curScan R d v (R v).length u = rdeg R (d ++ [v]) u := by
  rw [curScan, List.take_length]
  by_cases huR : u ∈ R v
  · have := rdeg_append_singleton (S := d) (R := R) (hR.nodup u hu) hvd
    simp only [hR.symm v hv u huR, ↓reduceIte] at this
    simp only [huR, ↓reduceIte]
    omega
  · have hvu : v ∉ R u := fun hvu => huR (hR.symm u hu v hvu)
    simp [huR, rdeg_append_of_not_mem (hR.nodup u hu) hvd hvu]

theorem stOf_deq (hvd : v ∉ d) (x : ℕ) :
    Function.update (stOf d (v :: l)) v 2 x = stOf (d ++ [v]) (l ++ []) x := by
  by_cases hx : x = v
  · subst hx; simp [stOf]
  · simp [stOf, hx]

/-- The state of the peeling loop after the removal of `d`, with the queue `l`. -/
structure PeelAt (t a O N n k : ℕ) (R : ℕ → List ℕ) (d l : List ℕ) (ρ : HState) : Prop where
  env : Env t O N n k R ρ
  good : Good n R k d l
  cur : ρ.arr a = tab n (rdeg R d)
  st : ρ.arr (a + 1) = tab n (stOf d l)
  par : ∃ par, ρ.arr (a + 2) = tab n par ∧ ParOK R d par
  queue : QueueAt (a + 3) (t + 3) (t + 4) n d l ρ

/-- One round of the peeling loop: dequeue `v`, mark it removed, find its row and scan it. -/
def mainRound (t a O N : ℕ) : Stmt :=
  .seq (deq (a + 3) (t + 3) (t + 2) (t + 6)) <| .seq (.const (t + 14) 2) <|
    .seq (.store (a + 1) (t + 6) (t + 14)) <| .seq (.load (t + 7) O (t + 6)) <|
    .seq (.alu .add (t + 14) (t + 6) (t + 2)) <| .seq (.load (t + 8) O (t + 14)) <|
    .seq (.alu .lt (t + 9) (t + 7) (t + 8)) <|
    .seq (.loop (t + 9) (scanRound t a N)) (.alu .lt (t + 5) (t + 3) (t + 4))

theorem mainRound_wp {t a O N : ℕ} {ρ : HState} (hR : SymRows n R)
    (hw : n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h : PeelAt t a O N n k R d (v :: l) ρ) :
    WP w (mainRound t a O N) (fun c ρ' => c ≤ 19 * (R v).length + 10 ∧
      PeelAt t a O N n k R (d ++ [v]) (l ++ newQ R k d l v (R v).length) ρ' ∧
      (ρ'.var (t + 5) = 0 ↔ l ++ newQ R k d l v (R v).length = [])) ρ := by
  obtain ⟨hE, hg, hcur, hst, ⟨par, hpar, hpok⟩, hq⟩ := h
  have hv : v < n := hg.lt v (by simp)
  have hvd : v ∉ d := fun hvd => (List.nodup_append.1 hg.nodup).2.2 v hvd v (by simp) rfl
  obtain ⟨hlt0, hv0⟩ := hq.getElem_hd
  have hO1 : (ρ.arr O)[v]?.getD 0 = ofs R v := by rw [hE.offs, getD_tab _ (by omega)]
  have hO2 : (ρ.arr O)[v + 1]?.getD 0 = ofs R (v + 1) := by rw [hE.offs, getD_tab _ (by omega)]
  have hOlen : (ρ.arr O).length = n + 1 := by rw [hE.offs, length_tab]
  have hpv : Function.update par v 0 = par := by
    rw [← hpok.1 v hvd]; exact Function.update_eq_self v par
  have hpn : ofs R (v + 1) ≤ ofs R n := ofs_mono R hv
  have hql := hq.length_le
  simp only [List.length_cons] at hql
  wp_simp [mainRound, deq, hq.var_hd, hv0, hE.var_one, hst, set_tab, hOa1, hOa3, hO1, hO2,
    length_tab]
  refine ⟨hlt0, by omega, by omega, hv, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine (scan_wp (k := k) (par := par) hR hv hg.nodup hg.lt hw hNa hNa1 hNa2 hNa3 hOa hOa1
    hOa2 hOa3 ?_).mono fun c ρ' ⟨hc, hS⟩ => ?_
  · refine ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp [hOa1]) (by simp [hNa1]), by simp,
      by simp, by simp, by simp [ofs_succ], ?_, ?_, ?_, ⟨0, ?_, fun _ x hx => by simp at hx,
      fun x hx => by omega⟩⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 1 by omega, ↓reduceIte,
        hcur]
      exact tab_congr fun x _ => (curScan_zero R d v x).symm
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, newQ_zero]
      exact tab_congr fun x _ => stOf_deq hvd x
    · rw [newQ_zero, List.append_nil]
      exact (hq.deq (by omega)).of_eq (by simp) (by simp) (by simp)
    · simp [hpar, hpv]
  · have h3 := hS.queue.var_hd
    have h4 := hS.queue.var_tl
    obtain ⟨pv, hpa, hp0, hp1⟩ := hS.par
    rw [List.take_length] at hp0
    refine ⟨by split_ifs <;> omega, by omega, ⟨hS.env.of_eq (by simp) (by simp) (by simp)
      (by simp) (by simp), hg.step hR, ?_, by simpa using hS.st,
      ⟨Function.update par v pv, by simpa using hpa, hpok.step hvd hp0 hp1⟩,
      hS.queue.setVar (by omega) (by omega) _⟩, ?_⟩
    · simp only [HState.setVar_arr, hS.cur]
      exact tab_congr fun u hu => curScan_length hR hv hvd hu
    · rw [h3, h4]
      by_cases hL : l ++ newQ R k d l v (R v).length = []
      · simp [hL]
      · have hlt := Nat.lt_add_of_pos_right (n := (d ++ [v]).length) (List.length_pos_iff.2 hL)
        simp only [hlt, ↓reduceIte, one_ne_zero, false_iff]
        exact hL

/-- The total length of the rows of the vertices of `d`. -/
def rowSum (R : ℕ → List ℕ) (d : List ℕ) : ℕ := (d.map fun x => (R x).length).sum

theorem rowSum_append_singleton (R : ℕ → List ℕ) (d : List ℕ) (v : ℕ) :
    rowSum R (d ++ [v]) = rowSum R d + (R v).length := by
  simp [rowSum]

/-- A loop invariant that ends with an empty queue gives a maximal peeling list. -/
theorem Good.isMaxPeel (h : Good n R k d []) : IsMaxPeel n R k d :=
  ⟨by simpa using h.nodup, fun x hx => h.lt x (by simpa using hx), h.peel,
    fun v hv hvd => h.high v hv (by simpa using hvd)⟩

/-- **The peeling loop.** From the state after the removal of `d` with the queue `l`, the loop
removes queued vertices until the queue is empty. It ends after the removal of some `d'` with an
empty queue, so that `d'` is a maximal peeling list (`Good.isMaxPeel`), at a cost of at most
`11` per removed vertex plus `19` per entry of its row, plus one. -/
theorem mainLoop_wp {t a O N : ℕ} {ρ : HState} (hR : SymRows n R)
    (hw : n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h : PeelAt t a O N n k R d l ρ) (hf : ρ.var (t + 5) = 0 ↔ l = []) :
    WP w (.loop (t + 5) (mainRound t a O N)) (fun c ρ' => ∃ d', PeelAt t a O N n k R d' [] ρ' ∧
      c + 11 * d.length + 19 * rowSum R d ≤ 11 * d'.length + 19 * rowSum R d' + 1) ρ := by
  refine wp_loop (fun c ρ' => ∃ d' l', PeelAt t a O N n k R d' l' ρ' ∧
      (ρ'.var (t + 5) = 0 ↔ l' = []) ∧
      c + 11 * d.length + 19 * rowSum R d ≤ 11 * d'.length + 19 * rowSum R d')
    (fun ρ' => n - ρ'.var (t + 3)) ?_ ?_ ⟨d, l, h, hf, by omega⟩
  · rintro c ρ' ⟨d', l', hP, hf', hc⟩ hne
    obtain ⟨v, l'', rfl⟩ : ∃ v l'', l' = v :: l'' := by
      cases l' with
      | nil => exact absurd (hf'.2 rfl) hne
      | cons v l'' => exact ⟨v, l'', rfl⟩
    have h3 := hP.queue.var_hd
    have hle := hP.queue.length_le
    simp only [List.length_cons] at hle
    refine (mainRound_wp hR hw hNa hNa1 hNa2 hNa3 hOa hOa1 hOa2 hOa3 hP).mono
      fun c' ρ'' ⟨hc', hP', hf''⟩ => ⟨⟨_, _, hP', hf'', ?_⟩, ?_⟩
    · rw [List.length_append, List.length_singleton, rowSum_append_singleton]
      omega
    · rw [hP'.queue.var_hd, h3, List.length_append, List.length_singleton]
      omega
  · rintro c ρ' ⟨d', l', hP, hf', hc⟩ h0
    obtain rfl := hf'.1 h0
    exact ⟨d', hP, by omega⟩

end GraphLinear.Routines.Peel
