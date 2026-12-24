import GraphLinear.Routines.PeelSpec
import GraphLinear.Routines.Queue
import GraphLinear.Structured.Loops

/-!
# Peeling on the word RAM: the scan of one row

The inner loop of the peeling routine of `GraphLinear.Routines.Peel`. The routine sees a graph
on `[n]` through its rows `R v`, stored as in `GraphLinear.Structured.Incidence`: the array `O`
holds the offsets `ofs R v = ∑_{u < v} |R u|` and the array `N` the concatenation of the rows
(`Env`). It keeps the current degrees in the array `a`, a state code for every vertex in `a + 1`
(`stOf`: `2` removed, `1` queued, `0` untouched), attachments in `a + 2` and the queue of
`GraphLinear.Routines.Queue` in `a + 3`, with read pointer `t + 3` and write pointer `t + 4`.

When the vertex `v` is removed, the scan of its row (`scanRound`, one entry per round) lowers the
current degree of every neighbour `u`, records `u` as the attachment of `v` unless `u` was
removed before, and enqueues `u` when its degree falls below `k` and it was untouched.
`ScanAt … d l v par j ρ` describes the state after `j` entries, when `d` was removed before `v`
and `l` follows `v` in the queue: the degrees are `curScan`, the newly queued vertices are
`newQ`, the queue is `d ++ [v]`, `l ++ newQ`. One round costs at most `18` operations
(`scanRound_wp`) and the scan of the whole row at most `19 |R v| + 1` (`scan_wp`).
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset

variable {w : ℕ}

/-- The offset of the row of `v` in the concatenation of the rows. -/
def ofs (R : ℕ → List ℕ) (v : ℕ) : ℕ := ∑ u ∈ range v, (R u).length

theorem ofs_succ (R : ℕ → List ℕ) (v : ℕ) : ofs R (v + 1) = ofs R v + (R v).length :=
  sum_range_succ _ _

theorem ofs_mono (R : ℕ → List ℕ) {v u : ℕ} (h : v ≤ u) : ofs R v ≤ ofs R u :=
  sum_le_sum_of_subset (range_mono h)

/-- The state code of a vertex: `2` if removed, `1` if queued, `0` otherwise. -/
def stOf (d l : List ℕ) (v : ℕ) : ℕ := if v ∈ d then 2 else if v ∈ l then 1 else 0

/-- The vertices enqueued during the scan of the first `j` entries of the row of `v`, when `d`
was removed before `v` and `l` follows `v` in the queue. -/
def newQ (R : ℕ → List ℕ) (k : ℕ) (d l : List ℕ) (v j : ℕ) : List ℕ :=
  ((R v).take j).filter fun u => u ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) u < k

/-- The facts that hold throughout the routine: `n` in the variable `t`, `k` in `t + 1`, `1` in
`t + 2`, the offsets of the rows in the array `O` and the rows in the array `N`. -/
structure Env (t O N n k : ℕ) (R : ℕ → List ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_k : ρ.var (t + 1) = k
  var_one : ρ.var (t + 2) = 1
  offs : ρ.arr O = tab (n + 1) (ofs R)
  rows : ∀ v < n, ∀ j < (R v).length, (ρ.arr N)[ofs R v + j]? = (R v)[j]?

theorem Env.of_eq {t O N n k : ℕ} {R : ℕ → List ℕ} {ρ ρ' : HState} (h : Env t O N n k R ρ)
    (h0 : ρ'.var t = ρ.var t) (h1 : ρ'.var (t + 1) = ρ.var (t + 1))
    (h2 : ρ'.var (t + 2) = ρ.var (t + 2)) (hO : ρ'.arr O = ρ.arr O) (hN : ρ'.arr N = ρ.arr N) :
    Env t O N n k R ρ' :=
  ⟨h0 ▸ h.var_n, h1 ▸ h.var_k, h2 ▸ h.var_one, hO ▸ h.offs, hN ▸ h.rows⟩

/-- The current degrees during the scan of the row of `v`: the remaining degrees after the
removal of `d`, lowered by one at the first `j` entries of the row. -/
def curScan (R : ℕ → List ℕ) (d : List ℕ) (v j u : ℕ) : ℕ :=
  rdeg R d u - if u ∈ (R v).take j then 1 else 0

/-- One step of the scan of the row of the removed vertex `v` (in `t + 6`) at the position `p`
(in `t + 7`, the row ending at `t + 8`): `u := N[p]`, decrement the current degree of `u`, record
`u` as the attachment of `v` unless `u` is removed, enqueue `u` if its degree falls below `k` and
it was untouched, and advance. -/
def scanRound (t a N : ℕ) : Stmt :=
  .seq (.load (t + 10) N (t + 7)) <| .seq (.load (t + 11) a (t + 10)) <|
    .seq (.alu .sub (t + 11) (t + 11) (t + 2)) <| .seq (.store a (t + 10) (t + 11)) <|
    .seq (.load (t + 12) (a + 1) (t + 10)) <| .seq (.alu .lt (t + 13) (t + 2) (t + 12)) <|
    .seq (.ite (t + 13) .skip
      (.seq (.alu .add (t + 14) (t + 10) (t + 2)) (.store (a + 2) (t + 6) (t + 14)))) <|
    .seq (.alu .lt (t + 13) (t + 11) (t + 1)) <| .seq (.alu .lt (t + 14) (t + 12) (t + 2)) <|
    .seq (.alu .mul (t + 13) (t + 13) (t + 14)) <|
    .seq (.ite (t + 13)
      (.seq (enq (a + 3) (t + 4) (t + 2) (t + 10)) (.store (a + 1) (t + 10) (t + 2))) .skip) <|
    .seq (.alu .add (t + 7) (t + 7) (t + 2)) (.alu .lt (t + 9) (t + 7) (t + 8))

/-! ### The scan in terms of lists -/

theorem take_succ_eq {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    L.take (j + 1) = L.take j ++ [L[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

theorem getElem_not_mem_take {L : List ℕ} (hL : L.Nodup) {j : ℕ} (hj : j < L.length) :
    L[j] ∉ L.take j := by
  have := (hL.sublist (List.take_sublist (j + 1) L))
  rw [take_succ_eq hj, List.nodup_append] at this
  exact fun h => this.2.2 _ h _ (List.mem_singleton_self _) rfl

theorem curScan_zero (R : ℕ → List ℕ) (d : List ℕ) (v u : ℕ) : curScan R d v 0 u = rdeg R d u := by
  simp [curScan]

theorem curScan_succ {R : ℕ → List ℕ} {d : List ℕ} {v j : ℕ} (hL : (R v).Nodup)
    (hj : j < (R v).length) (x : ℕ) :
    curScan R d v (j + 1) x =
      Function.update (curScan R d v j) (R v)[j] (rdeg R d (R v)[j] - 1) x := by
  have hn := getElem_not_mem_take hL hj
  simp only [curScan, take_succ_eq hj, List.mem_append, List.mem_singleton, Function.update_apply]
  by_cases hx : x = (R v)[j]
  · rw [hx]; simp [hn]
  · simp [hx]

theorem curScan_self {R : ℕ → List ℕ} {d : List ℕ} {v j : ℕ} (hL : (R v).Nodup)
    (hj : j < (R v).length) : curScan R d v j (R v)[j] = rdeg R d (R v)[j] := by
  simp [curScan, getElem_not_mem_take hL hj]

theorem newQ_zero (R : ℕ → List ℕ) (k : ℕ) (d l : List ℕ) (v : ℕ) : newQ R k d l v 0 = [] := by
  simp [newQ]

theorem newQ_succ {R : ℕ → List ℕ} {k : ℕ} {d l : List ℕ} {v j : ℕ} (hj : j < (R v).length) :
    newQ R k d l v (j + 1) = newQ R k d l v j ++
      if (R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k then [(R v)[j]] else [] := by
  rw [newQ, take_succ_eq hj, List.filter_append, ← newQ]
  congr 1
  rw [List.filter_singleton]
  split_ifs <;> simp_all

theorem mem_newQ {R : ℕ → List ℕ} {k : ℕ} {d l : List ℕ} {v j x : ℕ} (h : x ∈ newQ R k d l v j) :
    x ∈ (R v).take j ∧ x ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) x < k := by
  simp only [newQ, List.mem_filter, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem nodup_newQ {R : ℕ → List ℕ} {k : ℕ} {d l : List ℕ} {v j : ℕ} (hL : (R v).Nodup)
    (hnd : (d ++ v :: l).Nodup) : (d ++ [v] ++ (l ++ newQ R k d l v j)).Nodup := by
  have e : d ++ [v] ++ (l ++ newQ R k d l v j) = d ++ v :: l ++ newQ R k d l v j := by simp
  rw [e, List.nodup_append]
  exact ⟨hnd, (hL.sublist (List.take_sublist _ _)).filter _,
    fun x hx y hy hxy => (mem_newQ hy).2.1 (hxy ▸ hx)⟩

theorem stOf_append_singleton {D L : List ℕ} {u : ℕ} (hu : u ∉ D) (x : ℕ) :
    stOf D (L ++ [u]) x = Function.update (stOf D L) u 1 x := by
  by_cases hx : x = u
  · subst hx; simp [stOf, hu]
  · simp [stOf, hx]

/-- The state of the scan of the row of the removed vertex `v` after its first `j` entries,
when `d` was removed before `v`, `l` follows `v` in the queue, and `par` records the attachments
of the removed vertices before `v`. -/
structure ScanAt (t a O N n k : ℕ) (R : ℕ → List ℕ) (d l : List ℕ) (v : ℕ) (par : ℕ → ℕ)
    (j : ℕ) (ρ : HState) : Prop where
  env : Env t O N n k R ρ
  var_v : ρ.var (t + 6) = v
  var_p : ρ.var (t + 7) = ofs R v + j
  var_e : ρ.var (t + 8) = ofs R (v + 1)
  flag : ρ.var (t + 9) = if j < (R v).length then 1 else 0
  cur : ρ.arr a = tab n (curScan R d v j)
  st : ρ.arr (a + 1) = tab n (stOf (d ++ [v]) (l ++ newQ R k d l v j))
  queue : QueueAt (a + 3) (t + 3) (t + 4) n (d ++ [v]) (l ++ newQ R k d l v j) ρ
  par : ∃ pv, ρ.arr (a + 2) = tab n (Function.update par v pv) ∧
    (pv = 0 → ∀ u ∈ (R v).take j, u ∈ d) ∧ ∀ u, pv = u + 1 → u ∈ R v ∧ u ∉ d

theorem ofs_add_lt {R : ℕ → List ℕ} {v j : ℕ} (hj : j < (R v).length) {n : ℕ} (hv : v < n) :
    ofs R v + j < ofs R n := by
  have := ofs_mono R (show v + 1 ≤ n by omega)
  rw [ofs_succ] at this
  omega

theorem length_le_ofs {R : ℕ → List ℕ} {u n : ℕ} (hu : u < n) : (R u).length ≤ ofs R n := by
  have := ofs_mono R (show u + 1 ≤ n by omega)
  rw [ofs_succ] at this
  omega

theorem newQ_succ_of_not {R : ℕ → List ℕ} {k : ℕ} {d l : List ℕ} {v j : ℕ}
    (hj : j < (R v).length)
    (h : ¬ ((R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k)) :
    newQ R k d l v (j + 1) = newQ R k d l v j := by
  simp only [newQ_succ hj, h, ↓reduceIte, List.append_nil]

theorem newQ_succ_of {R : ℕ → List ℕ} {k : ℕ} {d l : List ℕ} {v j : ℕ} (hj : j < (R v).length)
    (h : (R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k) :
    newQ R k d l v (j + 1) = newQ R k d l v j ++ [(R v)[j]] := by
  simp only [newQ_succ hj, h, not_false_eq_true, and_self, ↓reduceIte]

/-- **One step of the scan.** The `j`-th entry `u` of the row of `v` is processed in at most `18`
operations. -/
theorem scanRound_wp {t a O N n k j : ℕ} {R : ℕ → List ℕ} {d l : List ℕ} {v : ℕ}
    {par : ℕ → ℕ} {ρ : HState} (hR : SymRows n R) (hv : v < n) (hnd : (d ++ v :: l).Nodup)
    (hlt : ∀ x ∈ d ++ v :: l, x < n) (hw : n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h : ScanAt t a O N n k R d l v par j ρ) (hj : j < (R v).length) :
    WP w (scanRound t a N) (fun c ρ' => c ≤ 18 ∧ ScanAt t a O N n k R d l v par (j + 1) ρ') ρ := by
  obtain ⟨hE, h6, h7, h8, h9, hcur, hst, hq, pv, hpar, hpv0, hpv1⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, (R v)[j] = u := ⟨_, rfl⟩
  have huR : u ∈ R v := hu ▸ List.getElem_mem hj
  have hun : u < n := hR.lt v hv u huR
  have huv : u ≠ v := fun e => hR.irrefl v hv (e ▸ huR)
  have hvu : v ∈ R u := hR.symm v hv u huR
  have hut : u ∉ (R v).take j := hu ▸ getElem_not_mem_take (hR.nodup v hv) hj
  have hNu : (ρ.arr N)[ofs R v + j]? = some u := by
    rw [hE.rows v hv j hj, List.getElem?_eq_getElem hj, hu]
  have hNlt : ofs R v + j < (ρ.arr N).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hNu
    exact absurd hNu (by simp)
  have hNu' : (ρ.arr N)[ofs R v + j]?.getD 0 = u := by rw [hNu]; rfl
  have hcu : curScan R d v j u = rdeg R d u := hu ▸ curScan_self (d := d) (hR.nodup v hv) hj
  have hvd : v ∉ d := fun hvd => (List.nodup_append.1 hnd).2.2 v hvd v (by simp) rfl
  have hrdeg : rdeg R (d ++ [v]) u + 1 = rdeg R d u := by
    simpa [hvu] using rdeg_append_singleton (S := d) (R := R) (hR.nodup u hun) hvd
  have hdeg_le : rdeg R d u ≤ ofs R n := (rdeg_le_length d u).trans (length_le_ofs hun)
  have hun' : u ∉ newQ R k d l v j := fun h' => hut (mem_newQ h').1
  have hpj : ofs R v + j + 1 ≤ ofs R (v + 1) := by rw [ofs_succ]; omega
  have hpn : ofs R (v + 1) ≤ ofs R n := ofs_mono R hv
  have hcur' : ∀ x, Function.update (curScan R d v j) u (rdeg R d u - 1) x =
      curScan R d v (j + 1) x := fun x => by rw [curScan_succ (hR.nodup v hv) hj, hu]
  have hflag : (if ofs R v + j + 1 < ofs R (v + 1) then 1 else 0) =
      if j + 1 < (R v).length then 1 else 0 := by
    rw [ofs_succ]; split_ifs <;> omega
  have htake : (R v).take (j + 1) = (R v).take j ++ [u] := by rw [take_succ_eq hj, hu]
  have hE' : ∀ ρ' : HState, ρ'.var t = ρ.var t → ρ'.var (t + 1) = ρ.var (t + 1) →
      ρ'.var (t + 2) = ρ.var (t + 2) → ρ'.arr O = ρ.arr O → ρ'.arr N = ρ.arr N →
      Env t O N n k R ρ' := fun ρ' h0 h1 h2 hO hN => hE.of_eq h0 h1 h2 hO hN
  have hlt' : ∀ x ∈ d ++ [v] ++ (l ++ newQ R k d l v j), x < n := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx | hx
    · exact hlt x (by simp [hx])
    · exact hv
    · exact hlt x (by simp [hx])
    · exact hR.lt v hv x (List.mem_of_mem_take (mem_newQ hx).1)
  have hnd' := nodup_newQ (k := k) (j := j) (hR.nodup v hv) hnd
  by_cases hud : u ∈ d
  · -- `u` is removed: no attachment, no enqueueing
    have hs : stOf (d ++ [v]) (l ++ newQ R k d l v j) u = 2 := by simp [stOf, hud]
    have hc : ¬ ((R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k) := by
      rw [hu]; exact fun h => h.1 (by simp [hud])
    wp_simp [scanRound, enq, hE.var_one, hE.var_k, hcur, hst, hpar, hNa, hNa1, hNa2, hNa3, h7,
      hNu', getD_tab _ hun, hcu, hs, set_tab, h6, h8, Nat.one_lt_two, Nat.lt_irrefl,
      Nat.zero_lt_one, Nat.not_lt_zero, Nat.lt_one_iff, length_tab, mul_zero, mul_one]
    refine ⟨hNlt, hun, by omega, hun, hun, by omega, by split_ifs <;> omega, by omega,
      by split_ifs <;> omega, by norm_num, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa]) (by simp [hNa]), by simp [h6],
      by simp; omega, by simp [h8], by simp [hflag], ?_, by simp [hst, newQ_succ_of_not hj hc],
      by rw [newQ_succ_of_not hj hc]; exact hq.of_eq (by simp) (by simp) (by simp), ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      exact tab_congr fun x _ => hcur' x
    · refine ⟨pv, by simp [hpar], fun h0 x hx => ?_, hpv1⟩
      rw [htake, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      exacts [hpv0 h0 x hx, hud]
  · -- `u` remains: it becomes the attachment of `v`
    have hpar' : ∃ pv', (∀ x, Function.update (Function.update par v pv) v (u + 1) x =
        Function.update par v pv' x) ∧ (pv' = 0 → ∀ x ∈ (R v).take (j + 1), x ∈ d) ∧
        ∀ x, pv' = x + 1 → x ∈ R v ∧ x ∉ d :=
      ⟨u + 1, fun x => by simp [Function.update_idem], fun h0 => absurd h0 (by omega),
        fun x hx => by obtain rfl : x = u := by omega
                       exact ⟨huR, hud⟩⟩
    obtain ⟨pv', hpe, hp0, hp1⟩ := hpar'
    have hpar2 : ∀ L : List ℕ, L = tab n (Function.update (Function.update par v pv) v (u + 1)) →
        ∃ pv, L = tab n (Function.update par v pv) ∧ (pv = 0 → ∀ x ∈ (R v).take (j + 1), x ∈ d) ∧
          ∀ x, pv = x + 1 → x ∈ R v ∧ x ∉ d :=
      fun L hL => ⟨pv', hL.trans (tab_congr fun x _ => hpe x), hp0, hp1⟩
    by_cases hul : u ∈ l
    · -- `u` is queued: no enqueueing
      have hs : stOf (d ++ [v]) (l ++ newQ R k d l v j) u = 1 := by simp [stOf, hud, huv, hul]
      have hc : ¬ ((R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k) := by
        rw [hu]; exact fun h => h.1 (by simp [hul])
      wp_simp [scanRound, enq, hE.var_one, hE.var_k, hcur, hst, hpar, hNa, hNa1, hNa2, hNa3, h7,
        hNu', getD_tab _ hun, hcu, hs, set_tab, h6, h8, Nat.one_lt_two, Nat.lt_irrefl,
        Nat.zero_lt_one, Nat.not_lt_zero, Nat.lt_one_iff, length_tab, mul_zero, mul_one]
      refine ⟨hNlt, hun, by omega, hun, hun, by omega, hv, by split_ifs <;> omega, by omega,
        by split_ifs <;> omega, by norm_num, ?_⟩
      refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa, hOa2]) (by simp [hNa, hNa2]),
        by simp [h6], by simp; omega, by simp [h8], by simp [hflag], ?_,
        by simp [hst, newQ_succ_of_not hj hc],
        by rw [newQ_succ_of_not hj hc]; exact hq.of_eq (by simp) (by simp) (by simp),
        hpar2 _ (by simp)⟩
      simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 2 by omega, ↓reduceIte]
      exact tab_congr fun x _ => hcur' x
    · have hs : stOf (d ++ [v]) (l ++ newQ R k d l v j) u = 0 := by
        simp [stOf, hud, huv, hul, hun']
      by_cases hk : rdeg R d u - 1 < k
      · -- `u` is enqueued
        have hc : (R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k := by
          rw [hu]; exact ⟨by simp [hud, huv, hul], by omega⟩
        wp_simp [scanRound, enq, hE.var_one, hE.var_k, hcur, hst, hpar, hNa, hNa1, hNa2, hNa3,
          h7, hNu', getD_tab _ hun, hcu, hs, set_tab, h6, h8, Nat.one_lt_two, Nat.lt_irrefl,
          Nat.zero_lt_one, Nat.not_lt_zero, Nat.lt_one_iff, length_tab, mul_zero, mul_one, hk,
          hq.var_tl, hq.length_eq]
        have hcap : (d ++ [v]).length + (l ++ newQ R k d l v j).length < n :=
          length_add_lt_of_nodup hnd' hlt' hun (by simp [hud, huv, hul, hun'])
        have hcap' : d.length + 1 + (l.length + (newQ R k d l v j).length) < n := by
          simpa using hcap
        refine ⟨hNlt, hun, by omega, hun, hun, by omega, hv, by omega, by omega, by omega, hcap',
          by omega, hun, by omega, by split_ifs <;> omega, le_rfl, ?_⟩
        have hq' : l ++ newQ R k d l v (j + 1) = l ++ newQ R k d l v j ++ [u] := by
          rw [newQ_succ_of hj hc, hu, List.append_assoc]
        refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa, hOa1, hOa2, hOa3])
          (by simp [hNa, hNa1, hNa2, hNa3]), by simp [h6], by simp; omega, by simp [h8],
          by simp [hflag], ?_, ?_, ?_, hpar2 _ (by simp)⟩
        · simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 1 by omega,
            show a ≠ a + 2 by omega, show a ≠ a + 3 by omega, ↓reduceIte]
          exact tab_congr fun x _ => hcur' x
        · rw [hq']
          simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
          exact tab_congr fun x _ => (stOf_append_singleton (by simp [hud, huv]) x).symm
        · rw [hq']
          exact (hq.enq (by omega) hcap u).of_eq (by simp) (by simp) (by simp)
      · -- `u` stays untouched
        have hc : ¬ ((R v)[j] ∉ d ++ v :: l ∧ rdeg R (d ++ [v]) (R v)[j] < k) := by
          rw [hu]; exact fun h => hk (by omega)
        wp_simp [scanRound, enq, hE.var_one, hE.var_k, hcur, hst, hpar, hNa, hNa1, hNa2, hNa3,
          h7, hNu', getD_tab _ hun, hcu, hs, set_tab, h6, h8, Nat.one_lt_two, Nat.lt_irrefl,
          Nat.zero_lt_one, Nat.not_lt_zero, Nat.lt_one_iff, length_tab, mul_zero, mul_one, hk]
        refine ⟨hNlt, hun, by omega, hun, hun, by omega, hv, by omega, by omega,
          by split_ifs <;> omega, by norm_num, ?_⟩
        refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp [hOa, hOa2]) (by simp [hNa, hNa2]),
          by simp [h6], by simp; omega, by simp [h8], by simp [hflag], ?_,
          by simp [hst, newQ_succ_of_not hj hc],
          by rw [newQ_succ_of_not hj hc]; exact hq.of_eq (by simp) (by simp) (by simp),
          hpar2 _ (by simp)⟩
        simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 2 by omega, ↓reduceIte]
        exact tab_congr fun x _ => hcur' x

/-- **The scan of a row.** From the state before the first entry, the loop processes the whole
row of `v` in at most `19 |R v| + 1` operations. -/
theorem scan_wp {t a O N n k : ℕ} {R : ℕ → List ℕ} {d l : List ℕ} {v : ℕ} {par : ℕ → ℕ}
    {ρ : HState} (hR : SymRows n R) (hv : v < n) (hnd : (d ++ v :: l).Nodup)
    (hlt : ∀ x ∈ d ++ v :: l, x < n) (hw : n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h : ScanAt t a O N n k R d l v par 0 ρ) :
    WP w (.loop (t + 9) (scanRound t a N)) (fun c ρ' => c ≤ 19 * (R v).length + 1 ∧
      ScanAt t a O N n k R d l v par (R v).length ρ') ρ :=
  wp_loop_count_le (R v).length (fun j ρ => ScanAt t a O N n k R d l v par j ρ) (fun _ => 18)
    (fun j ρ hj h => by rw [h.flag]; split_ifs <;> simp <;> omega)
    (fun j ρ hj h => scanRound_wp hR hv hnd hlt hw hNa hNa1 hNa2 hNa3 hOa hOa1 hOa2 hOa3 h hj)
    (fun c ρ hc h => ⟨by simpa [Finset.sum_const, mul_comm] using hc, h⟩) h

end GraphLinear.Routines.Peel
