import GraphLinear.KernelMachine.Functional

/-!
# The kernel procedure on the machine: the queue of the messages

The breadth-first search of `kernel lem::queue` as a pure computation on numbered arcs. The arcs
are `0, …, A - 1`; the arcs with tail `v` are `ko v, …, ko (v + 1) - 1`; an arc `j` has the tail
`tl j`, the head `hd j` and the opposite arc `op j`; the vertex `v` is a seed when `sn v ≠ 0`, with
the name `sn v - 1`; the lengths are capped at `R` (`Net`).

The search keeps, for every arc, the length and the name of its message (`0, 0` while it has
none), for every vertex the code `fa` of its arrivals (`0`: none, `i + 1`: the arc `i` only,
`A + 1`: at least two) and the queue `q` of all arcs that received a message, in order. The arcs
at the seeds are enqueued first, in increasing order of the names (`initSt`). Processing the arc
`i` (`bstep`) at a vertex `v` that is not a seed forwards its message, one longer, to all arcs at
`v` except the reverse of `i` when it is the first arrival, and to the reverse of the first
arrival when it is the second one, as long as the length stays at most `R`.

`Good` is the invariant of the search after `p` arcs are processed: the queue is sorted by the
pairs (length, name), and the message of every arc at a vertex that is not a seed is the first
arrival among the processed arcs other than its reverse, one longer. When all arcs of the queue
are processed, the tables satisfy the equation of the messages (`good_isMsgTable`).
-/

namespace GraphLinear.KernelMachine.MsgQueue

open Function

/-- **The data of the search**: lengths and names of the messages, arrival codes, the queue. -/
structure BSt where
  /-- The lengths of the messages (`0` for none). -/
  len : ℕ → ℕ
  /-- The names of the messages. -/
  nm : ℕ → ℕ
  /-- The arrival codes of the vertices. -/
  fa : ℕ → ℕ
  /-- The arcs with a message, in the order of the queue. -/
  q : List ℕ

/-- The arcs `lo, …, lo + cnt - 1` other than `o`. -/
def fwd (lo cnt o : ℕ) : List ℕ := (List.range' lo cnt).filter (· ≠ o)

/-- Give the arcs `js` the message `(L, N)` and append them to the queue. -/
def putAll (s : BSt) (js : List ℕ) (L N : ℕ) : BSt :=
  ⟨fun j => if j ∈ js then L else s.len j, fun j => if j ∈ js then N else s.nm j, s.fa,
    s.q ++ js⟩

/-- The arrival code of a list of arrivals. -/
def faOf (A : ℕ) : List ℕ → ℕ
  | [] => 0
  | [i] => i + 1
  | _ :: _ :: _ => A + 1

/-- The key of the message of an arc. -/
def key (s : BSt) (j : ℕ) : ℕ ×ₗ ℕ := toLex (s.len j, s.nm j)

/-- The value of a pair at a sum of indices of a scatter: the vertex `v < V` with `sn v = x + 1`
(`0` if there is none). -/
def scat (sn : ℕ → ℕ) (V x : ℕ) : ℕ := ∑ u ∈ Finset.range V, if sn u = x + 1 then u else 0

/-- **The structure of the arcs and the seeds.** -/
structure Net (n A S R : ℕ) (tl hd op sn ko : ℕ → ℕ) : Prop where
  tl_lt : ∀ j < A, tl j < n
  ko_tl : ∀ j < A, ko (tl j) ≤ j ∧ j < ko (tl j + 1)
  ko_mono : Monotone ko
  ko_n : ko n = A
  op_lt : ∀ j < A, op j < A
  op_op : ∀ j < A, op (op j) = j
  tl_op : ∀ j < A, tl (op j) = hd j
  sn_le : ∀ v < n, sn v ≤ S
  sn_inj : ∀ u < n, ∀ v < n, sn u = sn v → sn u ≠ 0 → u = v
  sn_surj : ∀ k < S, ∃ v < n, sn v = k + 1
  R_pos : 0 < R

section Search

variable (A R : ℕ) (hd op sn ko : ℕ → ℕ)

/-- **One step of the search**: process the arc `i`. -/
def bstep (s : BSt) (i : ℕ) : BSt :=
  if sn (hd i) ≠ 0 then s
  else if s.fa (hd i) = 0 then
    putAll ⟨s.len, s.nm, update s.fa (hd i) (i + 1), s.q⟩
      (if s.len i < R then fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i) else [])
      (s.len i + 1) (s.nm i)
  else if s.fa (hd i) ≤ A then
    putAll ⟨s.len, s.nm, update s.fa (hd i) (A + 1), s.q⟩
      (if s.len i < R then [op (s.fa (hd i) - 1)] else []) (s.len i + 1) (s.nm i)
  else s

end Search

/-- The arcs at the seeds of names below `K`, in increasing order of the names. -/
def seedQ (ko sn : ℕ → ℕ) (n K : ℕ) : List ℕ :=
  (List.range K).flatMap fun k =>
    List.range' (ko (scat sn n k)) (ko (scat sn n k + 1) - ko (scat sn n k))

/-- The data after the arcs of the seeds of names below `K` are enqueued. -/
def initSt (ko sn tl : ℕ → ℕ) (n K : ℕ) : BSt :=
  ⟨fun j => if j ∈ seedQ ko sn n K then 1 else 0,
    fun j => if j ∈ seedQ ko sn n K then sn (tl j) - 1 else 0, fun _ => 0, seedQ ko sn n K⟩

/-- The arrivals at `v` among the arcs `P`, other than `x`. -/
def arrv (hd : ℕ → ℕ) (P : List ℕ) (v x : ℕ) : List ℕ := P.filter fun i => hd i = v ∧ i ≠ x

/-- The message given by a list of arrivals: the first one, one longer, if it is shorter than
`R`. -/
def msgOf (R : ℕ) (s : BSt) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | i :: _ => if s.len i < R then (s.len i + 1, s.nm i) else (0, 0)

/-- **The invariant of the search** after `p` arcs of the queue are processed. -/
structure Good (n A S R : ℕ) (tl hd op sn : ℕ → ℕ) (s : BSt) (p : ℕ) : Prop where
  p_le : p ≤ s.q.length
  nodup : s.q.Nodup
  lt : ∀ x ∈ s.q, x < A
  mem : ∀ j < A, s.len j ≠ 0 ↔ j ∈ s.q
  len_le : ∀ j < A, s.len j ≤ R
  nm_le : ∀ j < A, s.nm j ≤ S
  nm_zero : ∀ j < A, s.len j = 0 → s.nm j = 0
  sorted : (s.q.map (key s)).Pairwise (· ≤ ·)
  front : ∀ hp : p < s.q.length, ∀ y ∈ s.q,
    key s y ≤ toLex (s.len s.q[p] + 1, s.nm s.q[p])
  fa : ∀ v < n, s.fa v = if sn v = 0 then faOf A ((s.q.take p).filter (hd · = v)) else 0
  seed : ∀ j < A, sn (tl j) ≠ 0 → s.len j = 1 ∧ s.nm j = sn (tl j) - 1
  arc : ∀ j < A, sn (tl j) = 0 → (s.len j, s.nm j) = msgOf R s (arrv hd (s.q.take p) (tl j) (op j))

variable {n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ}

namespace Net

variable (hN : Net n A S R tl hd op sn ko)
include hN

theorem hd_lt {j : ℕ} (hj : j < A) : hd j < n := by
  rw [← hN.tl_op j hj]
  exact hN.tl_lt _ (hN.op_lt j hj)

/-- The arcs with tail `v` are the arcs `ko v, …, ko (v + 1) - 1`. -/
theorem tl_eq_iff {j v : ℕ} (hj : j < A) : tl j = v ↔ ko v ≤ j ∧ j < ko (v + 1) := by
  constructor
  · rintro rfl
    exact hN.ko_tl j hj
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hN.ko_tl j hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hN.ko_mono (show tl j + 1 ≤ v by omega)
      omega
    · have := hN.ko_mono (show v + 1 ≤ tl j by omega)
      omega

theorem lt_of_block {j v : ℕ} (hv : v < n) (h : j < ko (v + 1)) : j < A := by
  have := hN.ko_mono (show v + 1 ≤ n by omega)
  rw [hN.ko_n] at this
  omega

/-- The members of `fwd` at the block of a vertex. -/
theorem mem_fwd {v o j : ℕ} (hv : v < n) :
    j ∈ fwd (ko v) (ko (v + 1) - ko v) o ↔ j < A ∧ tl j = v ∧ j ≠ o := by
  simp only [fwd, List.mem_filter, List.mem_range', decide_eq_true_eq, one_mul]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, ho⟩
    have hlt : ko v + k < A := hN.lt_of_block hv (by omega)
    exact ⟨hlt, (hN.tl_eq_iff hlt).2 ⟨by omega, by omega⟩, ho⟩
  · rintro ⟨hj, rfl, ho⟩
    obtain ⟨h1, h2⟩ := hN.ko_tl j hj
    exact ⟨⟨j - ko (tl j), by omega, by omega⟩, ho⟩

theorem scat_spec {k : ℕ} (hk : k < S) : scat sn n k < n ∧ sn (scat sn n k) = k + 1 := by
  obtain ⟨v, hv, hsv⟩ := hN.sn_surj k hk
  have : scat sn n k = v := by
    unfold scat
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_range.2 hv) fun u hu hne => ?_]
    · simp [hsv]
    · have hu' := Finset.mem_range.1 hu
      split_ifs with h
      · exact absurd (hN.sn_inj u hu' v hv (h.trans hsv.symm) (by omega)) hne
      · rfl
  rw [this]
  exact ⟨hv, hsv⟩

theorem scat_sn {v : ℕ} (hv : v < n) (hs : sn v ≠ 0) : scat sn n (sn v - 1) = v := by
  have hS := hN.sn_le v hv
  obtain ⟨h1, h2⟩ := hN.scat_spec (k := sn v - 1) (by omega)
  exact hN.sn_inj _ h1 v hv (by omega) (by omega)

end Net

/-! ### Lemmas on the pieces -/

theorem nodup_fwd (lo cnt o : ℕ) : (fwd lo cnt o).Nodup :=
  (List.nodup_range' ..).filter _

@[simp] theorem putAll_q (s : BSt) (js : List ℕ) (L N : ℕ) : (putAll s js L N).q = s.q ++ js := rfl

@[simp] theorem putAll_fa (s : BSt) (js : List ℕ) (L N : ℕ) : (putAll s js L N).fa = s.fa := rfl

theorem putAll_len_of_not_mem {s : BSt} {js : List ℕ} {L N j : ℕ} (h : j ∉ js) :
    (putAll s js L N).len j = s.len j ∧ (putAll s js L N).nm j = s.nm j := by
  simp [putAll, h]

theorem putAll_len_of_mem {s : BSt} {js : List ℕ} {L N j : ℕ} (h : j ∈ js) :
    (putAll s js L N).len j = L ∧ (putAll s js L N).nm j = N := by
  simp [putAll, h]

theorem msgOf_congr {s s' : BSt} {l : List ℕ} (h : ∀ i ∈ l.head?, s'.len i = s.len i ∧
    s'.nm i = s.nm i) : msgOf R s' l = msgOf R s l := by
  cases l with
  | nil => rfl
  | cons i l =>
    obtain ⟨h1, h2⟩ := h i rfl
    simp [msgOf, h1, h2]

theorem arrv_append (hd : ℕ → ℕ) (P : List ℕ) (i v x : ℕ) :
    arrv hd (P ++ [i]) v x = arrv hd P v x ++ if hd i = v ∧ i ≠ x then [i] else [] := by
  simp only [arrv, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem msgOf_append_of_ne_nil {s : BSt} {l l' : List ℕ} (h : l ≠ []) :
    msgOf R s (l ++ l') = msgOf R s l := by
  cases l with
  | nil => exact absurd rfl h
  | cons i l => rfl

theorem faOf_append (A i : ℕ) (l : List ℕ) :
    faOf A (l ++ [i]) = if l = [] then i + 1 else A + 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem faOf_le (A : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < A) : faOf A l ≤ A + 1 := by
  match l with
  | [] => simp [faOf]
  | [x] => have := hl x (by simp); simp [faOf]; omega
  | _ :: _ :: _ => simp [faOf]

/-- The arrival code determines the arrivals when it is at most `A`. -/
theorem faOf_eq_zero {A : ℕ} {l : List ℕ} : faOf A l = 0 ↔ l = [] := by
  match l with
  | [] => simp [faOf]
  | [_] => simp [faOf]
  | _ :: _ :: _ => simp [faOf]

theorem faOf_eq_single {A : ℕ} {l : List ℕ} (h0 : faOf A l ≠ 0) (hA : faOf A l ≤ A) :
    l = [faOf A l - 1] := by
  match l with
  | [] => simp [faOf] at h0
  | [_] => simp [faOf]
  | _ :: _ :: _ => simp [faOf] at hA

theorem two_le_of_faOf {A : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < A) (hA : A < faOf A l) :
    2 ≤ l.length := by
  match l with
  | [] => simp [faOf] at hA
  | [x] => have := hl x (by simp); simp [faOf] at hA; omega
  | _ :: _ :: _ => simp

end GraphLinear.KernelMachine.MsgQueue
