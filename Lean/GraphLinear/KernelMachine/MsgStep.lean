import GraphLinear.KernelMachine.MsgSearch

/-!
# The kernel procedure on the machine: one step of the queue of the messages

Processing the next arc of the queue keeps the invariant `Good` of the breadth-first search
(`good_step`). The common part (`good_putAll`): the arcs that receive a message had none, are at
the head of the processed arc and get its message one longer; the queue stays sorted because
every arc of the queue has a key at most the key of the processed arc one longer. The arrival
codes and the messages of the arcs at the head of the processed arc are then checked case by
case: the head is a seed, or this is the first, the second or a later arrival.
-/

namespace GraphLinear.KernelMachine.MsgQueue

open Function

variable {n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ}

theorem take_succ_eq {q : List ℕ} {p : ℕ} (hp : p < q.length) :
    q.take (p + 1) = q.take p ++ [q[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp]
  rfl

theorem not_mem_take {q : List ℕ} (hq : q.Nodup) {p : ℕ} (hp : p < q.length) :
    q[p] ∉ q.take p := by
  intro h
  have hd : q[p] ∈ q.drop p := by
    rw [List.drop_eq_getElem_cons hp]
    exact List.mem_cons_self ..
  rw [← List.take_append_drop p q] at hq
  exact List.disjoint_of_nodup_append hq h hd

theorem arrv_eq (P : List ℕ) (v x : ℕ) :
    arrv hd P v x = (P.filter (hd · = v)).filter (· ≠ x) := by
  simp only [arrv, List.filter_filter]
  congr 1
  funext i
  simp [Bool.and_comm]

theorem filter_ne_ne_nil {l : List ℕ} (hl : l.Nodup) (h2 : 2 ≤ l.length) (x : ℕ) :
    l.filter (· ≠ x) ≠ [] := by
  match l, hl, h2 with
  | a :: b :: l, hl, _ =>
    have hab : a ≠ b := fun e => by simp [e] at hl
    by_cases ha : a = x
    · subst ha
      simp [Ne.symm hab]
    · simp [List.filter_cons, ha]

theorem putAll_eta (s : BSt) (L N : ℕ) : putAll ⟨s.len, s.nm, s.fa, s.q⟩ [] L N = s := by
  cases s
  simp [putAll]

variable (hN : Net n A S R tl hd op sn ko)
include hN

omit hN in
/-- **The common part of a step**: the arcs `js` receive the message of the processed arc, one
longer. -/
theorem good_putAll {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p) (hp : p < s.q.length)
    (fa' : ℕ → ℕ) (js : List ℕ) (hjs : js.Nodup)
    (hj : ∀ j ∈ js, j < A ∧ s.len j = 0 ∧ sn (tl j) = 0)
    (hR : js ≠ [] → s.len s.q[p] < R)
    (hfa : ∀ v < n, fa' v = if sn v = 0 then faOf A ((s.q.take (p + 1)).filter (hd · = v))
      else 0)
    (harc : ∀ j < A, sn (tl j) = 0 →
      ((putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len s.q[p] + 1) (s.nm s.q[p])).len j,
        (putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len s.q[p] + 1) (s.nm s.q[p])).nm j) =
        msgOf R s (arrv hd (s.q.take (p + 1)) (tl j) (op j))) :
    Good n A S R tl hd op sn
      (putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len s.q[p] + 1) (s.nm s.q[p])) (p + 1) := by
  set i := s.q[p] with hi_def
  set s' := putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len i + 1) (s.nm i) with hs'
  have hiq : i ∈ s.q := List.getElem_mem hp
  have hi : i < A := hG.lt i hiq
  have hjq : ∀ j ∈ js, j ∉ s.q := fun j hj' h =>
    ((hG.mem j (hj j hj').1).2 h) (hj j hj').2.1
  have hq : ∀ x ∈ s.q, s'.len x = s.len x ∧ s'.nm x = s.nm x := fun x hx =>
    putAll_len_of_not_mem fun h => hjq x h hx
  have hkq : ∀ x ∈ s.q, key s' x = key s x := fun x hx => by
    simp only [key, (hq x hx).1, (hq x hx).2]
  have hkjs : ∀ x ∈ js, key s' x = toLex (s.len i + 1, s.nm i) := fun x hx => by
    rw [hs']
    simp only [key, (putAll_len_of_mem hx).1, (putAll_len_of_mem hx).2]
  have htk : s'.q.take (p + 1) = s.q.take (p + 1) := by
    rw [hs', putAll_q]
    exact List.take_append_of_le_length (show p + 1 ≤ s.q.length by omega)
  have hR' : ∀ x ∈ js, s.len i < R := fun x hx => hR (List.ne_nil_of_mem hx)
  have hsorted : (s'.q.map (key s')).Pairwise (· ≤ ·) := by
    rw [hs', putAll_q, List.map_append, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_congr_left hkq]
      exact hG.sorted
    · rw [List.map_congr_left hkjs, List.map_const']
      exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      rw [hkq x hx, hkjs y hy]
      exact hG.front hp x hx
  refine ⟨by simp [hs']; omega, ?_, ?_, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_,
    fun j hj' hl => ?_, hsorted, fun hp' y hy => ?_, fun v hv => ?_, fun j hj' hs => ?_,
    fun j hj' hs => ?_⟩
  · exact List.nodup_append.2 ⟨hG.nodup, hjs, fun a ha b hb e => hjq b hb (e ▸ ha)⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hG.lt x hx
    · exact (hj x hx).1
  · by_cases hm : j ∈ js
    · simp [hs', putAll, hm]
    · rw [(putAll_len_of_not_mem hm).1]
      simp [hs', hm, hG.mem j hj']
  · by_cases hm : j ∈ js
    · rw [(putAll_len_of_mem hm).1]
      have := hR' j hm
      omega
    · rw [(putAll_len_of_not_mem hm).1]
      exact hG.len_le j hj'
  · by_cases hm : j ∈ js
    · rw [(putAll_len_of_mem hm).2]
      exact hG.nm_le i hi
    · rw [(putAll_len_of_not_mem hm).2]
      exact hG.nm_le j hj'
  · by_cases hm : j ∈ js
    · rw [(putAll_len_of_mem hm).1] at hl
      omega
    · rw [(putAll_len_of_not_mem hm).1] at hl
      rw [(putAll_len_of_not_mem hm).2]
      exact hG.nm_zero j hj' hl
  · have h1 : key s' y ≤ toLex (s.len i + 1, s.nm i) := by
      rcases List.mem_append.1 hy with hy | hy
      · rw [hkq y hy]
        exact hG.front hp y hy
      · rw [hkjs y hy]
    have hlen : (s'.q).length = s.q.length + js.length := by simp [hs']
    have h2 := List.pairwise_iff_getElem.1 hsorted p (p + 1) (by simp; omega)
      (by simpa using hp') (by omega)
    simp only [List.getElem_map] at h2
    have hqp : s'.q[p] = i := by
      simp only [hs', putAll_q]
      rw [List.getElem_append_left hp]
    rw [hqp, hkq i hiq] at h2
    refine h1.trans ?_
    simp only [key, Prod.Lex.toLex_le_toLex] at h2 ⊢
    omega
  · simp only [hs', putAll_fa]
    rw [hfa v hv, ← htk]
  · have hm : j ∉ js := fun h => hs (hj j h).2.2
    rw [(putAll_len_of_not_mem hm).1, (putAll_len_of_not_mem hm).2]
    exact hG.seed j hj' hs
  · rw [harc j hj' hs, htk]
    refine (msgOf_congr fun x hx => hq x ?_).symm
    have hx' : x ∈ arrv hd (s.q.take (p + 1)) (tl j) (op j) := List.mem_of_mem_head? hx
    simp only [arrv, List.mem_filter] at hx'
    exact List.mem_of_mem_take hx'.1

/-- **One step of the search keeps the invariant.** -/
theorem good_step {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p) (hp : p < s.q.length) :
    Good n A S R tl hd op sn (bstep A R hd op sn ko s s.q[p]) (p + 1) := by
  set i := s.q[p] with hi_def
  have hiq : i ∈ s.q := List.getElem_mem hp
  have hi : i < A := hG.lt i hiq
  have hv : hd i < n := hN.hd_lt hi
  have hiP : i ∉ s.q.take p := not_mem_take hG.nodup hp
  have htake : s.q.take (p + 1) = s.q.take p ++ [i] := take_succ_eq hp
  have hPA : ∀ x ∈ s.q.take p, x < A := fun x hx => hG.lt x (List.mem_of_mem_take hx)
  have hfilt : ∀ u, (s.q.take (p + 1)).filter (hd · = u) =
      (s.q.take p).filter (hd · = u) ++ if hd i = u then [i] else [] := by
    intro u
    rw [htake, List.filter_append]
    by_cases h : hd i = u <;> simp [h]
  have harrv : ∀ v x, arrv hd (s.q.take (p + 1)) v x =
      arrv hd (s.q.take p) v x ++ if hd i = v ∧ i ≠ x then [i] else [] := fun v x => by
    rw [htake, arrv_append]
  -- the arcs at other vertices keep their messages and their arrivals
  have hother : ∀ (fa' : ℕ → ℕ) (js : List ℕ) (j : ℕ), j < A → sn (tl j) = 0 → tl j ≠ hd i →
      j ∉ js → ((putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len i + 1) (s.nm i)).len j,
        (putAll ⟨s.len, s.nm, fa', s.q⟩ js (s.len i + 1) (s.nm i)).nm j) =
        msgOf R s (arrv hd (s.q.take (p + 1)) (tl j) (op j)) := by
    intro fa' js j hj hsj hne hm
    rw [(putAll_len_of_not_mem hm).1, (putAll_len_of_not_mem hm).2, harrv,
      ite_eq_right fun h => hne h.1.symm, List.append_nil]
    exact hG.arc j hj hsj
  have hfaother : ∀ v < n, v ≠ hd i → s.fa v = if sn v = 0 then
      faOf A ((s.q.take (p + 1)).filter (hd · = v)) else 0 := by
    intro v hv' hne
    rw [hG.fa v hv', hfilt, ite_eq_right (Ne.symm hne), List.append_nil]
  by_cases hs : sn (hd i) ≠ 0
  · have e : bstep A R hd op sn ko s i = s := by simp [bstep, hs]
    rw [e, ← putAll_eta s (s.len i + 1) (s.nm i)]
    refine good_putAll hG hp s.fa [] List.nodup_nil (by simp) (by simp) (fun v hv' => ?_)
      fun j hj hsj => hother s.fa [] j hj hsj (fun e => hs (e ▸ hsj)) (List.not_mem_nil)
    by_cases hvi : v = hd i
    · subst hvi
      rw [hG.fa _ hv']
      simp [hs]
    · exact hfaother v hv' hvi
  push Not at hs
  have hfa0 := hG.fa _ hv
  simp only [hs, ↓reduceIte] at hfa0
  by_cases h0 : s.fa (hd i) = 0
  · -- the first arrival at the head of `i`
    have hF : (s.q.take p).filter (hd · = hd i) = [] := faOf_eq_zero.1 (hfa0 ▸ h0)
    have hnone : ∀ x, arrv hd (s.q.take p) (hd i) x = [] := fun x => by rw [arrv_eq, hF]; rfl
    have hzero : ∀ j < A, tl j = hd i → s.len j = 0 ∧ s.nm j = 0 := by
      intro j hj e
      have := hG.arc j hj (e ▸ hs)
      rw [e, hnone] at this
      simpa [msgOf] using this
    have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (i + 1), s.q⟩
        (if s.len i < R then fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i) else [])
        (s.len i + 1) (s.nm i) := by simp [bstep, hs, h0]
    rw [e]
    refine good_putAll hG hp _ _ ?_ ?_ ?_ ?_ ?_
    · split_ifs
      · exact nodup_fwd ..
      · exact List.nodup_nil
    · intro j hj
      split_ifs at hj with hlt
      · obtain ⟨hjA, htl, -⟩ := (hN.mem_fwd hv).1 hj
        exact ⟨hjA, (hzero j hjA htl).1, htl ▸ hs⟩
      · simp at hj
    · split_ifs with hlt
      · exact fun _ => hlt
      · simp
    · intro v hv'
      by_cases hvi : v = hd i
      · subst hvi
        rw [update_self, hfilt, hF]
        simp [hs, faOf]
      · rw [update_of_ne hvi]
        exact hfaother v hv' hvi
    · intro j hj hsj
      by_cases htl : tl j = hd i
      · rw [harrv, htl, hnone, List.nil_append]
        by_cases hio : i = op j
        · have hjop : j = op i := by rw [hio, hN.op_op j hj]
          have hm : j ∉ if s.len i < R then fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i)
              else [] := by
            split_ifs
            · rw [hN.mem_fwd hv]
              exact fun h => h.2.2 hjop
            · simp
          rw [(putAll_len_of_not_mem hm).1, (putAll_len_of_not_mem hm).2,
            (hzero j hj htl).1, (hzero j hj htl).2]
          simp [hio, msgOf]
        · simp only [hio, ne_eq, not_false_eq_true, and_self, ↓reduceIte, msgOf]
          split_ifs with hlt
          · have hm : j ∈ fwd (ko (hd i)) (ko (hd i + 1) - ko (hd i)) (op i) :=
              (hN.mem_fwd hv).2 ⟨hj, htl, fun h => hio (by rw [h, hN.op_op i hi])⟩
            rw [(putAll_len_of_mem hm).1, (putAll_len_of_mem hm).2]
          · rw [(putAll_len_of_not_mem List.not_mem_nil).1,
              (putAll_len_of_not_mem List.not_mem_nil).2, (hzero j hj htl).1, (hzero j hj htl).2]
      · refine hother _ _ j hj hsj htl fun h => ?_
        split_ifs at h
        · exact htl ((hN.mem_fwd hv).1 h).2.1
        · simp at h
  by_cases hA : s.fa (hd i) ≤ A
  · -- the second arrival
    set i1 := s.fa (hd i) - 1 with hi1_def
    have hF : (s.q.take p).filter (hd · = hd i) = [i1] := by
      rw [hi1_def, hfa0]
      exact faOf_eq_single (hfa0 ▸ h0) (hfa0 ▸ hA)
    have hi1P : i1 ∈ s.q.take p := by
      have : i1 ∈ (s.q.take p).filter (hd · = hd i) := by rw [hF]; simp
      exact (List.mem_filter.1 this).1
    have hhd1 : hd i1 = hd i := by
      have : i1 ∈ (s.q.take p).filter (hd · = hd i) := by rw [hF]; simp
      simpa using (List.mem_filter.1 this).2
    have hi1 : i1 < A := hPA i1 hi1P
    have hii1 : i ≠ i1 := fun e => hiP (e ▸ hi1P)
    have harr1 : ∀ x, arrv hd (s.q.take p) (hd i) x = if i1 ≠ x then [i1] else [] := by
      intro x
      rw [arrv_eq, hF]
      by_cases h : i1 = x <;> simp [h]
    have htl1 : tl (op i1) = hd i := (hN.tl_op i1 hi1).trans hhd1
    have hzero1 : s.len (op i1) = 0 ∧ s.nm (op i1) = 0 := by
      have := hG.arc (op i1) (hN.op_lt i1 hi1) (htl1 ▸ hs)
      rw [htl1, harr1, hN.op_op i1 hi1] at this
      simpa [msgOf] using this
    have e : bstep A R hd op sn ko s i = putAll ⟨s.len, s.nm, update s.fa (hd i) (A + 1), s.q⟩
        (if s.len i < R then [op i1] else []) (s.len i + 1) (s.nm i) := by
      simp [bstep, hs, h0, hA, hi1_def]
    rw [e]
    refine good_putAll hG hp _ _ ?_ ?_ ?_ ?_ ?_
    · split_ifs <;> simp
    · intro j hj
      split_ifs at hj with hlt
      · rw [List.mem_singleton] at hj
        subst hj
        exact ⟨hN.op_lt i1 hi1, hzero1.1, htl1 ▸ hs⟩
      · simp at hj
    · split_ifs with hlt
      · exact fun _ => hlt
      · simp
    · intro v hv'
      by_cases hvi : v = hd i
      · subst hvi
        rw [update_self, hfilt, hF]
        simp [hs, faOf]
      · rw [update_of_ne hvi]
        exact hfaother v hv' hvi
    · intro j hj hsj
      by_cases htl : tl j = hd i
      · rw [harrv, htl, harr1]
        by_cases hj1 : j = op i1
        · have hop : op j = i1 := by rw [hj1, hN.op_op i1 hi1]
          simp only [hop, ne_eq, not_true_eq_false, ↓reduceIte, List.nil_append, hii1,
            not_false_eq_true, and_self, msgOf]
          split_ifs with hlt
          · rw [(putAll_len_of_mem (by simp [hj1])).1, (putAll_len_of_mem (by simp [hj1])).2]
          · rw [(putAll_len_of_not_mem List.not_mem_nil).1,
              (putAll_len_of_not_mem List.not_mem_nil).2, hj1, hzero1.1, hzero1.2]
        · have hop : i1 ≠ op j := fun h => hj1 (by rw [h, hN.op_op j hj])
          have hm : j ∉ if s.len i < R then [op i1] else [] := by
            split_ifs <;> simp [hj1]
          rw [(putAll_len_of_not_mem hm).1, (putAll_len_of_not_mem hm).2, ite_eq_left hop,
            List.singleton_append]
          have := hG.arc j hj hsj
          rw [htl, harr1, ite_eq_left hop] at this
          rw [this]
          rfl
      · refine hother _ _ j hj hsj htl fun h => ?_
        split_ifs at h
        · rw [List.mem_singleton] at h
          exact htl (h ▸ htl1)
        · simp at h
  · -- a later arrival
    push Not at hA
    have e : bstep A R hd op sn ko s i = s := by
      simp [bstep, hs, h0, show ¬ s.fa (hd i) ≤ A by omega]
    rw [e, ← putAll_eta s (s.len i + 1) (s.nm i)]
    have h2 : 2 ≤ ((s.q.take p).filter (hd · = hd i)).length :=
      two_le_of_faOf (fun x hx => hPA x (List.mem_filter.1 hx).1) (hfa0 ▸ hA)
    have hnd : ((s.q.take p).filter (hd · = hd i)).Nodup :=
      ((hG.nodup.sublist (List.take_sublist p s.q))).filter _
    refine good_putAll hG hp s.fa [] List.nodup_nil (by simp) (by simp) (fun v hv' => ?_)
      fun j hj hsj => ?_
    · by_cases hvi : v = hd i
      · subst hvi
        rw [hfilt, hfa0]
        have hle := faOf_le A ((s.q.take p).filter (hd · = hd i))
          (fun x hx => hPA x (List.mem_filter.1 hx).1)
        have hne : (s.q.take p).filter (hd · = hd i) ≠ [] := by
          intro h
          rw [h] at h2
          simp at h2
        simp only [hs, ↓reduceIte, faOf_append, hne]
        rw [hfa0] at hA
        omega
      · exact hfaother v hv' hvi
    · by_cases htl : tl j = hd i
      · rw [(putAll_len_of_not_mem List.not_mem_nil).1,
          (putAll_len_of_not_mem List.not_mem_nil).2, harrv, msgOf_append_of_ne_nil]
        · exact hG.arc j hj hsj
        · rw [htl, arrv_eq]
          exact filter_ne_ne_nil hnd h2 _
      · exact hother s.fa [] j hj hsj htl List.not_mem_nil

end GraphLinear.KernelMachine.MsgQueue
