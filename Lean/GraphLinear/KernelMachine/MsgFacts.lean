import GraphLinear.KernelMachine.MsgStep

/-!
# The kernel procedure on the machine: facts of the search of the messages for the machine

What the program of the search needs to know about a step of the breadth-first search: at the
first arrival at a vertex, all arcs at it are still without a message (`Good.first_free`); at the
second arrival, the reverse of the first arrival is without a message (`Good.second_free`); the
arrival codes are words (`Good.fa_le`); the queue has at most `A` arcs. The potential `pot`, the
number of arcs at the vertices without an arrival, drops by the number of arcs at the head of the
processed arc at its first arrival (`pot_bstep`), which pays for the forwarding loop.
-/

namespace GraphLinear.KernelMachine.MsgQueue

open Function

variable {n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ}

/-- The number of arcs at the vertices `v < n` whose arrival code is zero. -/
def pot (n : ℕ) (ko fa : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range n, if fa v = 0 then ko (v + 1) - ko v else 0

theorem pot_update (ko fa : ℕ → ℕ) {v x : ℕ} (hv : v < n) (hx : x ≠ 0) :
    pot n ko (update fa v x) + (if fa v = 0 then ko (v + 1) - ko v else 0) = pot n ko fa := by
  unfold pot
  have hmem : v ∈ Finset.range n := Finset.mem_range.2 hv
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  simp only [update_self, hx, ↓reduceIte, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hu)]

theorem length_le_of_nodup {l : List ℕ} {A : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < A) :
    l.length ≤ A := by
  have := (hnd.subperm fun x hx => List.mem_range.2 (hlt x hx)).length_le
  simpa using this

theorem Good.length_le {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p) :
    s.q.length ≤ A :=
  length_le_of_nodup hG.nodup hG.lt

theorem Good.fa_le {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p) {v : ℕ} (hv : v < n) :
    s.fa v ≤ A + 1 := by
  rw [hG.fa v hv]
  split_ifs
  · exact faOf_le A _ fun x hx =>
      hG.lt x (List.mem_of_mem_take (List.mem_filter.1 hx).1)
  · omega

variable (hN : Net n A S R tl hd op sn ko)
include hN

/-- At the first arrival at a vertex, its arcs have no message. -/
theorem Good.first_free {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p)
    (hp : p < s.q.length) (hs : sn (hd s.q[p]) = 0) (h0 : s.fa (hd s.q[p]) = 0) {j : ℕ}
    (hj : j < A) (htl : tl j = hd s.q[p]) : s.len j = 0 ∧ j ∉ s.q := by
  have hv : hd s.q[p] < n := hN.hd_lt (hG.lt _ (List.getElem_mem hp))
  have hfa0 := hG.fa _ hv
  simp only [hs, ↓reduceIte] at hfa0
  have hF : (s.q.take p).filter (hd · = hd s.q[p]) = [] := faOf_eq_zero.1 (hfa0 ▸ h0)
  have := hG.arc j hj (htl ▸ hs)
  rw [htl, arrv_eq, hF] at this
  have hl : s.len j = 0 := by simpa [msgOf] using congrArg Prod.fst this
  exact ⟨hl, fun h => ((hG.mem j hj).2 h) hl⟩

/-- At the second arrival at a vertex, the reverse of the first arrival has no message. -/
theorem Good.second_free {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p)
    (hp : p < s.q.length) (hs : sn (hd s.q[p]) = 0) (h0 : s.fa (hd s.q[p]) ≠ 0)
    (hA : s.fa (hd s.q[p]) ≤ A) :
    s.fa (hd s.q[p]) - 1 < A ∧ op (s.fa (hd s.q[p]) - 1) < A ∧
      s.len (op (s.fa (hd s.q[p]) - 1)) = 0 ∧ op (s.fa (hd s.q[p]) - 1) ∉ s.q := by
  set i := s.q[p]
  have hv : hd i < n := hN.hd_lt (hG.lt _ (List.getElem_mem hp))
  have hfa0 := hG.fa _ hv
  simp only [hs, ↓reduceIte] at hfa0
  set i1 := s.fa (hd i) - 1 with hi1_def
  have hF : (s.q.take p).filter (hd · = hd i) = [i1] := by
    rw [hi1_def, hfa0]
    exact faOf_eq_single (hfa0 ▸ h0) (hfa0 ▸ hA)
  have hmem : i1 ∈ (s.q.take p).filter (hd · = hd i) := by rw [hF]; simp
  have hi1 : i1 < A := hG.lt i1 (List.mem_of_mem_take (List.mem_filter.1 hmem).1)
  have hhd1 : hd i1 = hd i := by simpa using (List.mem_filter.1 hmem).2
  have htl1 : tl (op i1) = hd i := (hN.tl_op i1 hi1).trans hhd1
  have hop := hN.op_lt i1 hi1
  have := hG.arc (op i1) hop (htl1 ▸ hs)
  rw [htl1, arrv_eq, hF, hN.op_op i1 hi1] at this
  have hl : s.len (op i1) = 0 := by simpa [msgOf] using congrArg Prod.fst this
  exact ⟨hi1, hop, hl, fun h => ((hG.mem _ hop).2 h) hl⟩

/-- **The potential pays for the forwarding.** -/
theorem pot_bstep {s : BSt} {p : ℕ} (hG : Good n A S R tl hd op sn s p) (hp : p < s.q.length) :
    pot n ko (bstep A R hd op sn ko s s.q[p]).fa +
      (if sn (hd s.q[p]) = 0 ∧ s.fa (hd s.q[p]) = 0 then
        ko (hd s.q[p] + 1) - ko (hd s.q[p]) else 0) ≤ pot n ko s.fa := by
  have hv : hd s.q[p] < n := hN.hd_lt (hG.lt _ (List.getElem_mem hp))
  by_cases hs : sn (hd s.q[p]) = 0
  · by_cases h0 : s.fa (hd s.q[p]) = 0
    · have e : (bstep A R hd op sn ko s s.q[p]).fa = update s.fa (hd s.q[p]) (s.q[p] + 1) := by
        simp [bstep, hs, h0]
      rw [e]
      have := pot_update ko s.fa hv (show s.q[p] + 1 ≠ 0 by omega)
      simp only [h0, ↓reduceIte] at this
      simp only [hs, h0, and_self, ↓reduceIte]
      omega
    · by_cases hA : s.fa (hd s.q[p]) ≤ A
      · have e : (bstep A R hd op sn ko s s.q[p]).fa = update s.fa (hd s.q[p]) (A + 1) := by
          simp [bstep, hs, h0, hA]
        rw [e]
        have := pot_update ko s.fa hv (show A + 1 ≠ 0 by omega)
        simp only [h0, ↓reduceIte] at this
        simp only [hs, h0, and_false, ↓reduceIte]
        omega
      · have e : bstep A R hd op sn ko s s.q[p] = s := by simp [bstep, hs, h0, hA]
        simp [e, h0]
  · have e : bstep A R hd op sn ko s s.q[p] = s := by simp [bstep, hs]
    simp [e, hs]

end GraphLinear.KernelMachine.MsgQueue
