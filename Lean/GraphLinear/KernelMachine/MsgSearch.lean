import GraphLinear.KernelMachine.MsgQueue

/-!
# The kernel procedure on the machine: correctness of the queue of the messages

The invariant `Good` of the breadth-first search holds after the arcs of the seeds are enqueued
(`good_init`), is kept by every step (`good_step`), and when all arcs of the queue are processed
the tables of lengths and names satisfy the equation of the messages (`good_isMsgTable`).
-/

namespace GraphLinear.KernelMachine.MsgQueue

open Function

variable {n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ}

/-! ### The end of the search -/

/-- **When all arcs of the queue are processed, the tables satisfy the equation of the
messages.** -/
theorem good_isMsgTable {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p)
    (hp : p = s.q.length) : IsMsgTable A R tl hd op sn s.len s.nm := by
  subst hp
  intro j hj
  have harc := hG.arc j hj
  rw [List.take_length] at harc
  have hsort : s.q.Pairwise fun a b => key s a ≤ key s b := List.pairwise_map.1 hG.sorted
  set L := arrv hd s.q (tl j) (op j) with hLdef
  have hsub : ∀ i ∈ L, i ∈ s.q ∧ hd i = tl j ∧ i ≠ op j := by
    intro i hi
    simpa [hLdef, arrv] using hi
  have hsortL : L.Pairwise fun a b => key s a ≤ key s b :=
    hsort.sublist List.filter_sublist
  have hmemL : ∀ i < A, hd i = tl j → i ≠ op j → s.len i ≠ 0 → i ∈ L := by
    intro i hi hh ho hl
    simp [hLdef, arrv, (hG.mem i hi).1 hl, hh, ho]
  by_cases hs : sn (tl j) ≠ 0
  · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte]
    exact hG.seed j hj hs
  · simp only [hs, ↓reduceIte]
    push Not at hs
    have harc := harc hs
    split_ifs with hall
    · cases hL : L with
      | nil =>
        rw [hL] at harc
        simpa [msgOf] using harc
      | cons i0 rest =>
        obtain ⟨hq, hh, ho⟩ := hsub i0 (by simp [hL])
        have hi0 : i0 < A := hG.lt i0 hq
        rcases hall i0 hi0 hh ho with h | h
        · exact absurd h ((hG.mem i0 hi0).2 hq)
        · rw [hL] at harc
          simpa [msgOf, show ¬ s.len i0 < R by omega] using harc
    · push Not at hall
      obtain ⟨i, hi, hh, ho, hl0, hlR⟩ := hall
      have hiL := hmemL i hi hh ho hl0
      cases hL : L with
      | nil => simp [hL] at hiL
      | cons i0 rest =>
        have hmin : ∀ x ∈ L, key s i0 ≤ key s x := by
          intro x hx
          rw [hL] at hx hsortL
          rcases List.mem_cons.1 hx with rfl | hx
          · exact le_rfl
          · exact (List.pairwise_cons.1 hsortL).1 x hx
        obtain ⟨hq0, hh0, ho0⟩ := hsub i0 (by simp [hL])
        have hi0A := hG.lt i0 hq0
        have hlen : s.len i0 ≤ s.len i := by
          have := hmin i hiL
          simp only [key, Prod.Lex.toLex_le_toLex] at this
          omega
        rw [hL] at harc
        simp only [msgOf, show s.len i0 < R by omega, ↓reduceIte, Prod.mk.injEq] at harc
        refine ⟨i0, hi0A, hh0, ho0, (hG.mem i0 hi0A).2 hq0, by omega, harc.1, harc.2,
          fun i' hi' hh' ho' hl' _ => hmin i' (hmemL i' hi' hh' ho' hl')⟩

/-! ### The start of the search -/

section Init

variable (hN : Net n A S R tl hd op sn ko)
include hN

/-- The block of the seed of name `k`. -/
theorem mem_block {k : ℕ} (hk : k < S) {x : ℕ} :
    x ∈ List.range' (ko (scat sn n k)) (ko (scat sn n k + 1) - ko (scat sn n k)) ↔
      x < A ∧ tl x = scat sn n k := by
  obtain ⟨h1, -⟩ := hN.scat_spec hk
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hlt : ko (scat sn n k) + m < A := hN.lt_of_block h1 (by omega)
    exact ⟨hlt, (hN.tl_eq_iff hlt).2 ⟨by omega, by omega⟩⟩
  · rintro ⟨hx, e⟩
    obtain ⟨h3, h4⟩ := (hN.tl_eq_iff hx).1 e
    exact ⟨x - ko (scat sn n k), by omega, by omega⟩

theorem mem_seedQ {K : ℕ} (hK : K ≤ S) {j : ℕ} :
    j ∈ seedQ ko sn n K ↔ j < A ∧ sn (tl j) ≠ 0 ∧ sn (tl j) - 1 < K := by
  simp only [seedQ, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, hj⟩
    obtain ⟨hlt, htl⟩ := (mem_block hN (by omega)).1 hj
    obtain ⟨-, h2⟩ := hN.scat_spec (k := k) (by omega)
    rw [htl, h2]
    exact ⟨hlt, by omega, by omega⟩
  · rintro ⟨hj, hs, hk⟩
    have hpos := hN.scat_sn (hN.tl_lt j hj) hs
    refine ⟨sn (tl j) - 1, hk, (mem_block hN (by omega)).2 ⟨hj, hpos.symm⟩⟩

theorem nodup_seedQ {K : ℕ} (hK : K ≤ S) : (seedQ ko sn n K).Nodup := by
  unfold seedQ
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ => List.nodup_range' .., List.pairwise_lt_range.imp_of_mem
    fun {a b} ha hb hab => ?_⟩
  rw [List.mem_range] at ha hb
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro x hxa hxb
  obtain ⟨-, ea⟩ := (mem_block hN (by omega)).1 hxa
  obtain ⟨-, eb⟩ := (mem_block hN (by omega)).1 hxb
  have h2a := (hN.scat_spec (k := a) (by omega)).2
  have h2b := (hN.scat_spec (k := b) (by omega)).2
  rw [← ea, ← eb] at *
  omega

omit hN in
theorem fwd_eq_range' {lo cnt : ℕ} (h : lo + cnt ≤ A) : fwd lo cnt A = List.range' lo cnt :=
  List.filter_eq_self.2 fun x hx => by
    simp only [List.mem_range', one_mul] at hx
    simp only [ne_eq, decide_eq_true_eq]
    omega

omit hN in
theorem seedQ_succ (K : ℕ) : seedQ ko sn n (K + 1) = seedQ ko sn n K ++
    List.range' (ko (scat sn n K)) (ko (scat sn n K + 1) - ko (scat sn n K)) := by
  simp [seedQ, List.range_succ, List.flatMap_append]

/-- **Enqueueing the arcs of the next seed.** -/
theorem initSt_succ {K : ℕ} (hK : K < S) :
    putAll (initSt ko sn tl n K)
      (fwd (ko (scat sn n K)) (ko (scat sn n K + 1) - ko (scat sn n K)) A) 1 K =
      initSt ko sn tl n (K + 1) := by
  obtain ⟨h1, h2⟩ := hN.scat_spec hK
  have hle : ko (scat sn n K) + (ko (scat sn n K + 1) - ko (scat sn n K)) ≤ A := by
    have := hN.ko_mono (show scat sn n K ≤ scat sn n K + 1 by omega)
    have := hN.ko_mono (show scat sn n K + 1 ≤ n by omega)
    rw [hN.ko_n] at this
    omega
  rw [fwd_eq_range' hle]
  simp only [putAll, initSt, seedQ_succ, BSt.mk.injEq, List.mem_append]
  refine ⟨funext fun j => ?_, funext fun j => ?_, trivial, trivial⟩
  · by_cases hj : j ∈ List.range' (ko (scat sn n K)) (ko (scat sn n K + 1) - ko (scat sn n K))
    · simp [hj]
    · simp [hj]
  · by_cases hj : j ∈ List.range' (ko (scat sn n K)) (ko (scat sn n K + 1) - ko (scat sn n K))
    · obtain ⟨-, e⟩ := (mem_block hN hK).1 hj
      simp [hj, e, h2]
    · simp [hj]

/-- **The invariant holds when the arcs of all seeds are enqueued.** -/
theorem good_init : Good n A S R tl hd op sn (initSt ko sn tl n S) 0 := by
  have hmem := fun j => mem_seedQ hN (K := S) le_rfl (j := j)
  have hR := hN.R_pos
  refine ⟨Nat.zero_le _, nodup_seedQ hN le_rfl, fun x hx => ((hmem x).1 hx).1,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hl => ?_, ?_, fun hp y hy => ?_,
    fun v hv => ?_, fun j hj hs => ?_, fun j hj hs => ?_⟩
  · simp only [initSt]
    split_ifs with h <;> simp [h]
  · simp only [initSt]
    split_ifs <;> omega
  · simp only [initSt]
    have := hN.sn_le (tl j) (hN.tl_lt j hj)
    split_ifs <;> omega
  · simp only [initSt] at hl ⊢
    split_ifs at hl ⊢
    rfl
  · have hk : ∀ x ∈ seedQ ko sn n S, key (initSt ko sn tl n S) x = toLex (1, sn (tl x) - 1) :=
      fun x hx => by simp [key, initSt, hx]
    simp only [initSt] at hk ⊢
    rw [List.map_congr_left hk, List.pairwise_map]
    unfold seedQ
    rw [List.pairwise_flatMap]
    refine ⟨fun k hk => ?_, List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {x y} hx hy _ => ?_) (List.nodup_range' ..)
      rw [List.mem_range] at hk
      obtain ⟨hx1, hx2⟩ := (mem_block hN (by omega)).1 hx
      obtain ⟨hy1, hy2⟩ := (mem_block hN (by omega)).1 hy
      rw [hx2, hy2]
    · intro x hx y hy
      rw [List.mem_range] at ha hb
      obtain ⟨hx1, hx2⟩ := (mem_block hN (by omega)).1 hx
      obtain ⟨hy1, hy2⟩ := (mem_block hN (by omega)).1 hy
      have ea := (hN.scat_spec (k := a) (by omega)).2
      have eb := (hN.scat_spec (k := b) (by omega)).2
      rw [hx2, hy2, ea, eb, Prod.Lex.toLex_le_toLex]
      omega
  · have h0 := List.getElem_mem hp
    simp only [initSt] at hy h0 ⊢
    simp only [hy, h0, ↓reduceIte, key, Prod.Lex.toLex_le_toLex]
    omega
  · simp [initSt, faOf]
  · have hq : j ∈ seedQ ko sn n S :=
      (hmem j).2 ⟨hj, hs, by have := hN.sn_le (tl j) (hN.tl_lt j hj); omega⟩
    simp [initSt, hq]
  · have hq : j ∉ seedQ ko sn n S := fun h => ((hmem j).1 h).2.1 hs
    simp [initSt, hq, arrv, msgOf]

end Init

end GraphLinear.KernelMachine.MsgQueue
