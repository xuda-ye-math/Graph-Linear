import GraphLinear.KernelMachine.MsgMain

/-!
# The kernel procedure on the machine: the whole search of the messages

* `mainP`: the main loop of the search, while the queue is not empty (`main_wp`): it ends with
  all arcs of the queue processed, so the tables satisfy the invariant `Good` at the end of the
  queue, in at most `50 A + 3` operations (the potential `phi`: `40` per arc still in the queue
  and `10` per arc at a vertex without an arrival);
* `bfsP`: the scratch arrays (the queue, the arrival codes, the seeds by name), the seeds by name,
  the arcs at the seeds and the main loop (`bfs_wp`).
-/

namespace GraphLinear.KernelMachine.MsgProg

open Structured Machine Routines MsgQueue Function

variable {w : ℕ}

/-- **The main loop of the search.** -/
def mainP (t a : ℕ) : Stmt :=
  .seq (.alu .lt (t + 1703) (t + 1701) (t + 1702)) (.loop (t + 1703) (stepP t a))

/-- **The search of the messages**, with its scratch arrays. -/
def bfsP (t a : ℕ) : Stmt :=
  .scope (a + 1100) (t + 1000) <| .scope (a + 1101) t <| .scope (a + 1102) (t + 1400) <|
  .seq (.const (t + 1701) 0) <| .seq (.const (t + 1702) 0) <|
  .seq (.alu .add (t + 1716) (t + 1000) (t + 4)) <|
  .seq (scatP t a) <| .seq (seedsP t a) (mainP t a)

theorem pot_le {ko : ℕ → ℕ} (fa : ℕ → ℕ) (hko : Monotone ko) (n : ℕ) : pot n ko fa ≤ ko n := by
  induction n with
  | zero => simp [pot]
  | succ n ih =>
    unfold pot at *
    rw [Finset.sum_range_succ]
    have : ko n ≤ ko (n + 1) := hko (Nat.le_add_right n 1)
    split_ifs <;> omega

theorem pot_congr {n : ℕ} {ko f g : ℕ → ℕ} (h : ∀ v < n, f v = g v) :
    pot n ko f = pot n ko g :=
  Finset.sum_congr rfl fun v hv => by rw [h v (Finset.mem_range.1 hv)]

/-- The potential of the main loop. -/
def phi (t a n A : ℕ) (ko : ℕ → ℕ) (σ : HState) : ℕ :=
  40 * (A - σ.var (t + 1701)) + 10 * pot n ko fun v => (σ.arr (a + 1101))[v]?.getD 0

theorem MainAt.phi_eq {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {s : BSt} {p : ℕ} {σ : HState}
    (h : MainAt t a n A S R tl hd op sn ko s p σ) :
    phi t a n A ko σ = 40 * (A - p) + 10 * pot n ko s.fa := by
  have h1 : σ.var (t + 1701) = p := by
    rw [h.queue.var_hd]
    simp only [List.length_take]
    have := h.good.p_le
    omega
  rw [phi, h1, pot_congr fun v hv => by rw [h.arr_fa, getD_tab _ hv]]

/-- **The main loop of the search.** -/
theorem main_wp {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {s : BSt} {ρ : HState}
    (hN : Net n A S R tl hd op sn ko) (hE : Env t a n A S R hd op sn ko ρ)
    (hlen : ρ.arr (a + 1014) = tab A s.len) (hnm : ρ.arr (a + 1015) = tab A s.nm)
    (hfa : ρ.arr (a + 1101) = tab n s.fa)
    (hq : QueueAt (a + 1100) (t + 1701) (t + 1702) A [] s.q ρ)
    (hG : Good n A S R tl hd op sn s 0) (hw : n + 2 * A + S + 3 < 2 ^ w) (hR : R < 2 ^ w) :
    WP w (mainP t a) (fun c ρ' => c ≤ 50 * A + 3 ∧ ∃ s' : BSt,
      Good n A S R tl hd op sn s' s'.q.length ∧ ρ'.arr (a + 1014) = tab A s'.len ∧
      ρ'.arr (a + 1015) = tab A s'.nm) ρ := by
  have hqA := hG.length_le
  rw [mainP, wp_seq, wp_alu]
  refine ⟨by simp only [AluOp.eval]; split_ifs <;> omega, ?_⟩
  have hM0 : MainAt t a n A S R tl hd op sn ko s 0 (ρ.setVar (t + 1703)
      (AluOp.eval .lt (ρ.var (t + 1701)) (ρ.var (t + 1702)))) := by
    refine ⟨hE.of_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), by simp [hlen], by simp [hnm], by simp [hfa],
      by simpa using hq.setVar (by omega) (by omega) _, ?_, hG⟩
    simp [AluOp.eval, hq.var_hd, hq.var_tl]
  refine (wp_loop_potential (fun σ => ∃ s p, MainAt t a n A S R tl hd op sn ko s p σ)
    (phi t a n A ko) (fun σ ⟨s, p, hM⟩ hc => ?_) ⟨s, 0, hM0⟩).mono
    fun c ρ' ⟨⟨s', p', hM'⟩, hc0, hcost⟩ => ?_
  · have hp : p < s.q.length := by
      rw [hM.flag] at hc
      by_contra h
      simp [h] at hc
    have hpot := pot_bstep hN hM.good hp
    have hqA' := hM.good.length_le
    refine (step_wp hN hM hp hw hR).mono fun c σ' ⟨hc', hM''⟩ => ⟨⟨_, _, hM''⟩, ?_⟩
    rw [hM.phi_eq, hM''.phi_eq]
    split_ifs at hc' hpot <;> omega
  · have hp : p' = s'.q.length := by
      rw [hM'.flag] at hc0
      have := hM'.good.p_le
      by_contra h
      simp [show p' < s'.q.length by omega] at hc0
    subst hp
    refine ⟨?_, s', hM'.good, hM'.arr_len, hM'.arr_nm⟩
    rw [hM0.phi_eq] at hcost
    have := pot_le s.fa hN.ko_mono n
    rw [hN.ko_n] at this
    omega

/-- **The search of the messages**: from zero tables of lengths and names, the tables of a search
whose queue is processed to its end. -/
theorem bfs_wp {t a n A S R : ℕ} {tl hd op sn ko : ℕ → ℕ} {ρ : HState}
    (hN : Net n A S R tl hd op sn ko)
    (h0 : ρ.var t = n) (h4 : ρ.var (t + 4) = 1) (h1000 : ρ.var (t + 1000) = A)
    (h1400 : ρ.var (t + 1400) = S) (h1700 : ρ.var (t + 1700) = R)
    (hko : ρ.arr (a + 1004) = tab (n + 1) ko) (hhd : ρ.arr (a + 1006) = tab A hd)
    (hop : ρ.arr (a + 1007) = tab A op) (hsn : ρ.arr (a + 1013) = tab n sn)
    (hlen : ρ.arr (a + 1014) = tab A fun _ => 0) (hnm : ρ.arr (a + 1015) = tab A fun _ => 0)
    (hl : a + 1100 ∉ ρ.live ∧ a + 1101 ∉ ρ.live ∧ a + 1102 ∉ ρ.live)
    (hcap : ρ.used + A + n + S < 2 ^ w) (hw : n + 2 * A + S + 3 < 2 ^ w) (hR : R < 2 ^ w) :
    WP w (bfsP t a) (fun c ρ' => c ≤ 8 * n + 15 * S + 61 * A + 20 ∧ ∃ s' : BSt,
      Good n A S R tl hd op sn s' s'.q.length ∧ ρ'.arr (a + 1014) = tab A s'.len ∧
      ρ'.arr (a + 1015) = tab A s'.nm) ρ := by
  obtain ⟨hl0, hl1, hl2⟩ := hl
  wp_simp [bfsP, h1000, h0, h1400, hl0, hl1, hl2, h4]
  have hu1 := HState.used_alloc ρ hl0 A
  have hu2 := HState.used_alloc (ρ.alloc (a + 1100) A) (A := a + 1101) (by simp [hl1]) n
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  set σ1 := ((((((ρ.alloc (a + 1100) A).alloc (a + 1101) n).alloc (a + 1102) S).setVar (t + 1701)
    0).setVar (t + 1702) 0).setVar (t + 1716) (A + 1)) with hσ1
  have hE1 : Env t a n A S R hd op sn ko σ1 := ⟨by simp [hσ1, h0], by simp [hσ1, h4],
    by simp [hσ1, h1000], by simp [hσ1, h1400], by simp [hσ1, h1700], by simp [hσ1],
    by simp [hσ1, hko], by simp [hσ1, hhd], by simp [hσ1, hop], by simp [hσ1, hsn]⟩
  have hdis : ∀ B, B = a + 1004 ∨ B = a + 1006 ∨ B = a + 1007 ∨ B = a + 1013 ∨ B = a + 1014 ∨
      B = a + 1015 ∨ B = a + 1100 ∨ B = a + 1101 → ¬ (scatP t a).Writes B := by
    intro B hB
    simp only [scatP, forLoop, Stmt.Writes, not_or, not_false_eq_true, true_and, and_true]
    omega
  have hdisv : ∀ x, x = t ∨ x = t + 4 ∨ x = t + 1000 ∨ x = t + 1400 ∨ x = t + 1700 ∨
      x = t + 1716 ∨ x = t + 1701 ∨ x = t + 1702 → ¬ (scatP t a).Assigns x := by
    intro x hx
    simp only [scatP, forLoop, Stmt.Assigns, not_or, not_false_eq_true, and_true]
    omega
  refine (scat_wp hN (by simp [hσ1, h0]) (by simp [hσ1, h4]) (by simp [hσ1, hsn])
    (by simp [hσ1, replicate_eq_tab]) (by omega)).frame'.mono
    fun c1 σ2 ⟨⟨hc1, hpos⟩, hfr1⟩ => ?_
  have hE2 : Env t a n A S R hd op sn ko σ2 := hE1.of_eq
    (hfr1.var _ (hdisv _ (by omega))) (hfr1.var _ (hdisv _ (by omega)))
    (hfr1.var _ (hdisv _ (by omega))) (hfr1.var _ (hdisv _ (by omega)))
    (hfr1.var _ (hdisv _ (by omega))) (hfr1.var _ (hdisv _ (by omega)))
    (hfr1.arr _ (hdis _ (by omega))) (hfr1.arr _ (hdis _ (by omega)))
    (hfr1.arr _ (hdis _ (by omega))) (hfr1.arr _ (hdis _ (by omega)))
  have hS0 : SeedAt t a n A S R tl hd op sn ko 0 σ2 := by
    refine ⟨hE2, hpos, ?_, ?_, ?_⟩
    · rw [hfr1.arr _ (hdis _ (by omega))]
      simp [hσ1, hlen, initSt, seedQ]
    · rw [hfr1.arr _ (hdis _ (by omega))]
      simp [hσ1, hnm, initSt, seedQ]
    · refine QueueAt.empty ?_ ?_ ?_
      · rw [hfr1.arr _ (hdis _ (by omega))]
        simp [hσ1]
      · rw [hfr1.var _ (hdisv _ (by omega))]
        simp [hσ1]
      · rw [hfr1.var _ (hdisv _ (by omega))]
        simp [hσ1]
  have hfa2 : σ2.arr (a + 1101) = tab n fun _ => 0 := by
    rw [hfr1.arr _ (hdis _ (by omega))]
    simp [hσ1, replicate_eq_tab]
  refine (seeds_wp hN hS0 (by omega)).frame'.mono fun c2 σ3 ⟨⟨hc2, hS⟩, hfr2⟩ => ?_
  have hfa3 : σ3.arr (a + 1101) = tab n (initSt ko sn tl n S).fa := by
    rw [hfr2.arr _ (by simp only [seedsP, blockP, fwdP, forLoop, enq, Stmt.Writes, not_or,
      not_false_eq_true, true_and, and_true]; omega), hfa2]
    rfl
  refine (main_wp hN hS.env hS.arr_len hS.arr_nm hfa3 hS.queue (good_init hN) hw hR).mono
    fun c3 σ4 ⟨hc3, s', hG', hlen', hnm'⟩ => ⟨by omega, s', hG', hlen', hnm'⟩

end GraphLinear.KernelMachine.MsgProg
