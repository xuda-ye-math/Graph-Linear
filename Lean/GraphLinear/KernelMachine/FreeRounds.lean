import GraphLinear.KernelMachine.FreeData

/-!
# The block of the free trees: the rounds of leaf removal on rows

Simultaneous leaf removal on the free vertices (`freeAlive`, `freeRnd`) for rows whose free
vertices span a forest (`FreeRows`, `kernel prop::completion` step 4, `records lem::forest`).

* Every round removes a vertex of every nonempty set of survivors, so nothing survives `n`
  rounds (`FreeRounds.alive_n`), a free vertex survives exactly the rounds up to its round
  (`FreeRounds.alive_iff`), and every round is below `n` (`FreeRounds.rnd_lt`).
* A free vertex with at most one neighbour has round `0`; of two neighbours of a free vertex one
  has a smaller round (`FreeRounds.lt_or_lt_of_mem`); a free vertex with two neighbours `x`, `z`
  of rounds `s ≤ rnd z`, all other neighbours of round at most `s`, has round `s + 1`
  (`FreeRounds.rnd_eq_succ`).
* `FreeRounds.FGood n R kd d l` is the invariant of the queue that computes the rounds, after the
  removal of `d` with the queue `l`: the history has no repetitions and consists of free vertices,
  a free vertex is in the history exactly when at most one of its neighbours remains, and the
  rounds are nondecreasing along the history and differ by at most one in the queue. It holds
  for the initial leaves (`FGood.init`), one removal preserves it and enqueues exactly the
  neighbours with two remaining neighbours, of the round of the removed vertex plus one
  (`FGood.step`, `FGood.rnd_new`), and with an empty queue every free vertex was removed
  (`FGood.complete`).
-/

namespace GraphLinear.KernelMachine

open Finset Routines Routines.Peel

namespace FreeRounds

variable {n : ℕ} {R : ℕ → List ℕ} {kd : ℕ → ℕ}

/-! ### Survival -/

theorem alive_succ_iff {j v : ℕ} : freeAlive R kd (j + 1) v = true ↔
    freeAlive R kd j v = true ∧ 2 ≤ ((R v).filter (freeAlive R kd j)).length := by
  simp [freeAlive]

theorem alive_succ {j v : ℕ} (h : freeAlive R kd (j + 1) v = true) :
    freeAlive R kd j v = true :=
  (alive_succ_iff.1 h).1

theorem alive_mono {i j v : ℕ} (hij : i ≤ j) (h : freeAlive R kd j v = true) :
    freeAlive R kd i v = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih (alive_succ h)

theorem alive_zero {v : ℕ} : freeAlive R kd 0 v = true ↔ kd v = 1 := by
  simp [freeAlive]

theorem kd_of_alive {j v : ℕ} (h : freeAlive R kd j v = true) : kd v = 1 :=
  alive_zero.1 (alive_mono (Nat.zero_le j) h)

theorem length_filter_range_lt (N k : ℕ) :
    ((List.range N).filter fun j => decide (j < k)).length = min N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : N < k
    · simp only [List.filter_cons, List.filter_nil, h, decide_true, ↓reduceIte,
        List.length_singleton]
      omega
    · simp only [List.filter_cons, List.filter_nil, h, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_nil]
      omega

/-- A free vertex that does not survive `n` rounds survives exactly the rounds up to its
round. -/
theorem alive_iff_le {v : ℕ} (hN : freeAlive R kd n v = false) (hv : kd v = 1) (j : ℕ) :
    freeAlive R kd j v = true ↔ j ≤ freeRnd n R kd v := by
  classical
  have hex : ∃ m, freeAlive R kd m v = false := ⟨n, hN⟩
  have hmn : Nat.find hex ≤ n := Nat.find_min' hex hN
  have key : ∀ i, freeAlive R kd i v = true ↔ i < Nat.find hex := by
    intro i
    constructor
    · intro h
      by_contra hc
      have := alive_mono (not_lt.1 hc) h
      rw [Nat.find_spec hex] at this
      exact Bool.false_ne_true this
    · intro h
      simpa using Nat.find_min hex h
  have hm0 : 0 < Nat.find hex := (key 0).1 (alive_zero.2 hv)
  have hr : freeRnd n R kd v = Nat.find hex - 1 := by
    unfold freeRnd
    rw [List.filter_congr (q := fun j => decide (j < Nat.find hex - 1)) fun j _ => by
      rw [Bool.eq_iff_iff, key, decide_eq_true_eq]
      omega, length_filter_range_lt]
    omega
  rw [key, hr]
  omega

theorem rnd_of_not_free {v : ℕ} (hv : kd v ≠ 1) : freeRnd n R kd v = 0 := by
  unfold freeRnd
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j _ h
  exact hv (kd_of_alive h)

/-! ### Rows whose free vertices span a forest -/

/-- Every round removes a vertex of a nonempty set of survivors. -/
theorem card_alive_le (hF : FreeRows n R kd) (j : ℕ) :
    #((range n).filter fun v => freeAlive R kd j v = true) ≤ n - j := by
  induction j with
  | zero => simpa using card_filter_le (range n) _
  | succ j ih =>
    set S := (range n).filter fun v => freeAlive R kd j v = true with hS
    have hsub : (range n).filter (fun v => freeAlive R kd (j + 1) v = true) ⊆ S :=
      fun v hv => by
        simp only [hS, mem_filter] at hv ⊢
        exact ⟨hv.1, alive_succ hv.2⟩
    rcases S.eq_empty_or_nonempty with h0 | hne
    · rw [h0, subset_empty] at hsub
      rw [hsub]
      simp
    · obtain ⟨v, hvS, hv1⟩ := hF.leaf S hne fun v hv => by
        simp only [hS, mem_filter, mem_range] at hv
        exact ⟨hv.1, kd_of_alive hv.2⟩
      have hvS' := hvS
      simp only [hS, mem_filter, mem_range] at hvS'
      have hvn : v ∉ (range n).filter (fun v => freeAlive R kd (j + 1) v = true) := by
        simp only [mem_filter, mem_range, alive_succ_iff, not_and]
        intro _ _ h2
        have e : (R v).filter (freeAlive R kd j) = (R v).filter (fun u => decide (u ∈ S)) :=
          List.filter_congr fun u hu => by
            have := hF.sym.lt v hvS'.1 u hu
            simp [hS, this]
        rw [e] at h2
        omega
      have := card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨v, hvS, hvn⟩)
      omega

/-- No vertex survives `n` rounds. -/
theorem alive_n (hF : FreeRows n R kd) {v : ℕ} (hv : v < n) : freeAlive R kd n v = false := by
  have := card_alive_le hF n
  rw [Nat.sub_self, Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at this
  simpa using this (mem_range.2 hv)

/-- A free vertex survives exactly the rounds up to its round. -/
theorem alive_iff (hF : FreeRows n R kd) {v : ℕ} (hv : v < n) (hk : kd v = 1) (j : ℕ) :
    freeAlive R kd j v = true ↔ j ≤ freeRnd n R kd v :=
  alive_iff_le (alive_n hF hv) hk j

/-- Every round is below `n`. -/
theorem rnd_lt (hF : FreeRows n R kd) {v : ℕ} (hv : v < n) : freeRnd n R kd v < n := by
  by_cases hk : kd v = 1
  · have := (alive_iff hF hv hk n).not.1 (by rw [alive_n hF hv]; exact Bool.false_ne_true)
    omega
  · rw [rnd_of_not_free hk]
    omega

/-- A free vertex with at most one neighbour has round `0`. -/
theorem rnd_eq_zero_of_length (hF : FreeRows n R kd) {v : ℕ} (hv : v < n) (hk : kd v = 1)
    (hl : (R v).length ≤ 1) : freeRnd n R kd v = 0 := by
  have h1 : ¬ freeAlive R kd 1 v = true := by
    rw [alive_succ_iff]
    rintro ⟨-, h2⟩
    have := List.length_filter_le (freeAlive R kd 0) (R v)
    omega
  have := (alive_iff hF hv hk 1).not.1 h1
  omega

/-- Of two neighbours of a free vertex, one has a smaller round. -/
theorem lt_or_lt_of_mem (hF : FreeRows n R kd) {v : ℕ} (hv : v < n) (hk : kd v = 1)
    {y₁ y₂ : ℕ} (hne : y₁ ≠ y₂) (h₁ : y₁ ∈ R v) (h₂ : y₂ ∈ R v) :
    freeRnd n R kd y₁ < freeRnd n R kd v ∨ freeRnd n R kd y₂ < freeRnd n R kd v := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have a₁ := (alive_iff hF (hF.sym.lt v hv y₁ h₁) (hF.closed v hv hk y₁ h₁) _).2 hc.1
  have a₂ := (alive_iff hF (hF.sym.lt v hv y₂ h₂) (hF.closed v hv hk y₂ h₂) _).2 hc.2
  have hal : freeAlive R kd (freeRnd n R kd v + 1) v = true := by
    refine alive_succ_iff.2 ⟨(alive_iff hF hv hk _).2 le_rfl, ?_⟩
    rw [← List.countP_eq_length_filter]
    exact two_le_countP hne h₁ h₂ a₁ a₂
  have := (alive_iff hF hv hk _).1 hal
  omega

/-- A free vertex `u` with two neighbours `x`, `z` of rounds `s ≤ rnd z`, all other neighbours
of round at most `s`, has round `s + 1`. -/
theorem rnd_eq_succ (hF : FreeRows n R kd) {u : ℕ} (hu : u < n) (hk : kd u = 1) {x z s : ℕ}
    (hx : x ∈ R u) (hz : z ∈ R u) (hxz : x ≠ z) (hrx : freeRnd n R kd x = s)
    (hrz : s ≤ freeRnd n R kd z) (hy : ∀ y ∈ R u, y ≠ z → freeRnd n R kd y ≤ s) :
    freeRnd n R kd u = s + 1 := by
  have hxn := hF.sym.lt u hu x hx
  have hxk := hF.closed u hu hk x hx
  have hzn := hF.sym.lt u hu z hz
  have hzk := hF.closed u hu hk z hz
  have hal : ∀ j ≤ s + 1, freeAlive R kd j u = true := by
    intro j hj
    induction j with
    | zero => exact alive_zero.2 hk
    | succ j ih =>
      refine alive_succ_iff.2 ⟨ih (by omega), ?_⟩
      rw [← List.countP_eq_length_filter]
      exact two_le_countP hxz hx hz ((alive_iff hF hxn hxk j).2 (by omega))
        ((alive_iff hF hzn hzk j).2 (by omega))
  have hna : ¬ freeAlive R kd (s + 2) u = true := by
    rw [alive_succ_iff]
    rintro ⟨-, h2⟩
    have hall : ∀ y ∈ (R u).filter (freeAlive R kd (s + 1)), y = z := by
      intro y hym
      rw [List.mem_filter] at hym
      by_contra hyz
      have h1 := hy y hym.1 hyz
      have h2 := (alive_iff hF (hF.sym.lt u hu y hym.1) (hF.closed u hu hk y hym.1) _).1 hym.2
      omega
    have hnd := (hF.sym.nodup u hu).filter (freeAlive R kd (s + 1))
    rw [List.eq_replicate_of_mem hall, List.nodup_replicate] at hnd
    omega
  have h1 := (alive_iff hF hu hk _).1 (hal (s + 1) le_rfl)
  have h2 := (alive_iff hF hu hk (s + 2)).not.1 hna
  omega

/-! ### Remaining neighbours -/

theorem exists_two_of_rdeg {S : List ℕ} {v : ℕ} (hnd : (R v).Nodup) (h : 2 ≤ rdeg R S v) :
    ∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∈ R v ∧ y₂ ∈ R v ∧ y₁ ∉ S ∧ y₂ ∉ S := by
  set L := (R v).filter fun u => decide (u ∉ S) with hL
  have hlen : 2 ≤ L.length := by rwa [rdeg, List.countP_eq_length_filter] at h
  have hndL : L.Nodup := hnd.filter _
  have hmem : ∀ y ∈ L, y ∈ R v ∧ y ∉ S := fun y hy => by simpa [hL] using hy
  have m0 := hmem _ (List.getElem_mem (l := L) (n := 0) (by omega))
  have m1 := hmem _ (List.getElem_mem (l := L) (n := 1) (by omega))
  refine ⟨L[0], L[1], fun e => ?_, m0.1, m1.1, m0.2, m1.2⟩
  have := (hndL.getElem_inj_iff).1 e
  omega

theorem exists_other_of_rdeg {S : List ℕ} {u x : ℕ} (hnd : (R u).Nodup) (h : rdeg R S u = 2)
    (hx : x ∈ R u) (hxS : x ∉ S) :
    ∃ z ∈ R u, z ≠ x ∧ z ∉ S ∧ ∀ y ∈ R u, y ∉ S → y = x ∨ y = z := by
  set L := (R u).filter fun y => decide (y ∉ S) with hL
  have hlen : L.length = 2 := by rwa [rdeg, List.countP_eq_length_filter] at h
  have hndL : L.Nodup := hnd.filter _
  have hmem : ∀ y, y ∈ L ↔ y ∈ R u ∧ y ∉ S := fun y => by simp [hL]
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.1 hlen
  have hne : p ≠ q := by
    rw [hpq] at hndL
    simpa using hndL
  have hxL : x ∈ L := (hmem x).2 ⟨hx, hxS⟩
  rw [hpq, List.mem_cons, List.mem_singleton] at hxL
  have hp := (hmem p).1 (by rw [hpq]; simp)
  have hq := (hmem q).1 (by rw [hpq]; simp)
  have hall : ∀ y ∈ R u, y ∉ S → y = p ∨ y = q := fun y hy hyS => by
    have := (hmem y).2 ⟨hy, hyS⟩
    rw [hpq] at this
    simpa using this
  rcases hxL with rfl | rfl
  · exact ⟨q, hq.1, Ne.symm hne, hq.2, hall⟩
  · exact ⟨p, hp.1, hne, hp.2, fun y hy hyS => (hall y hy hyS).symm⟩

/-! ### The invariant of the queue -/

/-- The initial leaves below `i`: the free vertices with at most one neighbour. -/
def lowF (R : ℕ → List ℕ) (kd : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun v => kd v = 1 ∧ (R v).length < 2

theorem lowF_succ (R : ℕ → List ℕ) (kd : ℕ → ℕ) (i : ℕ) :
    lowF R kd (i + 1) = lowF R kd i ++ if kd i = 1 ∧ (R i).length < 2 then [i] else [] := by
  rw [lowF, List.range_succ, List.filter_append, ← lowF]
  congr 1
  rw [List.filter_singleton]
  split_ifs <;> simp_all

theorem mem_lowF {i v : ℕ} : v ∈ lowF R kd i ↔ v < i ∧ kd v = 1 ∧ (R v).length < 2 := by
  simp [lowF]

theorem length_lowF_le (R : ℕ → List ℕ) (kd : ℕ → ℕ) (i : ℕ) : (lowF R kd i).length ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

/-- The invariant of the queue of leaf removal after the removal of `d`, with the queue `l`. -/
structure FGood (n : ℕ) (R : ℕ → List ℕ) (kd : ℕ → ℕ) (d l : List ℕ) : Prop where
  nodup : (d ++ l).Nodup
  lt : ∀ x ∈ d ++ l, x < n
  free : ∀ x ∈ d ++ l, kd x = 1
  mem : ∀ v < n, kd v = 1 → (v ∈ d ++ l ↔ rdeg R d v ≤ 1)
  sorted : (d ++ l).Pairwise fun x y => freeRnd n R kd x ≤ freeRnd n R kd y
  span : ∀ x ∈ l, ∀ y ∈ l, freeRnd n R kd y ≤ freeRnd n R kd x + 1

variable {d l : List ℕ} {x : ℕ}

/-- The initial leaves satisfy the invariant with nothing removed. -/
theorem FGood.init (hF : FreeRows n R kd) : FGood n R kd [] (lowF R kd n) := by
  have h0 : ∀ v ∈ lowF R kd n, freeRnd n R kd v = 0 := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := mem_lowF.1 hv
    exact rnd_eq_zero_of_length hF h1 h2 (by omega)
  refine ⟨by simpa [lowF] using List.nodup_range.filter _, fun v hv => ?_, fun v hv => ?_,
    fun v hv hk => ?_, ?_, fun x hx y hy => by rw [h0 x hx, h0 y hy]; omega⟩
  · exact (mem_lowF.1 (by simpa using hv)).1
  · exact (mem_lowF.1 (by simpa using hv)).2.1
  · simp only [List.nil_append, mem_lowF, rdeg_nil]
    constructor
    · rintro ⟨-, -, h⟩
      omega
    · intro h
      exact ⟨hv, hk, by omega⟩
  · rw [List.nil_append]
    exact List.pairwise_of_forall_mem_list fun x hx y hy => by rw [h0 x hx, h0 y hy]

theorem FGood.not_mem (h : FGood n R kd d (x :: l)) : x ∉ d := fun hxd =>
  (List.nodup_append.1 h.nodup).2.2 x hxd x (by simp) rfl

theorem FGood.rnd_le_of_mem_d (h : FGood n R kd d (x :: l)) {y : ℕ} (hy : y ∈ d) :
    freeRnd n R kd y ≤ freeRnd n R kd x :=
  (List.pairwise_append.1 h.sorted).2.2 y hy x (by simp)

theorem FGood.rnd_le_of_mem_l (h : FGood n R kd d (x :: l)) {y : ℕ} (hy : y ∈ l) :
    freeRnd n R kd x ≤ freeRnd n R kd y :=
  (List.pairwise_cons.1 (List.pairwise_append.1 h.sorted).2.1).1 y hy

/-- When `x` heads the queue, every free vertex of a smaller round was removed. -/
theorem FGood.before (hF : FreeRows n R kd) (h : FGood n R kd d (x :: l)) :
    ∀ k, ∀ w < n, kd w = 1 → freeRnd n R kd w = k → k < freeRnd n R kd x → w ∈ d := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw hk hrk hlt
    by_contra hwd
    have hwq : w ∉ d ++ x :: l := by
      intro hm
      rcases List.mem_append.1 hm with h1 | h1
      · exact hwd h1
      · rcases List.mem_cons.1 h1 with rfl | h1
        · omega
        · have := h.rnd_le_of_mem_l h1
          omega
    have h2 : 2 ≤ rdeg R d w := by
      have := (h.mem w hw hk).not.1 hwq
      omega
    obtain ⟨y₁, y₂, hne, h₁, h₂, hy₁, hy₂⟩ := exists_two_of_rdeg (hF.sym.nodup w hw) h2
    rcases lt_or_lt_of_mem hF hw hk hne h₁ h₂ with hl | hl
    · exact hy₁ (ih _ (hrk ▸ hl) y₁ (hF.sym.lt w hw y₁ h₁) (hF.closed w hw hk y₁ h₁) rfl
        (by omega))
    · exact hy₂ (ih _ (hrk ▸ hl) y₂ (hF.sym.lt w hw y₂ h₂) (hF.closed w hw hk y₂ h₂) rfl
        (by omega))

/-- A neighbour of the removed vertex `x` with two remaining neighbours has the round of `x`
plus one. -/
theorem FGood.rnd_new (hF : FreeRows n R kd) (h : FGood n R kd d (x :: l)) {u : ℕ}
    (hu : u ∈ R x) (h2 : rdeg R d u = 2) :
    freeRnd n R kd u = freeRnd n R kd x + 1 := by
  have hx : x < n := h.lt x (by simp)
  have hxk : kd x = 1 := h.free x (by simp)
  have hxd := h.not_mem
  have hun := hF.sym.lt x hx u hu
  have huk := hF.closed x hx hxk u hu
  have hxu : x ∈ R u := hF.sym.symm x hx u hu
  obtain ⟨z, hz, hzx, hzd, hall⟩ := exists_other_of_rdeg (hF.sym.nodup u hun) h2 hxu hxd
  refine rnd_eq_succ hF hun huk hxu hz (Ne.symm hzx) rfl ?_ fun y hy hyz => ?_
  · by_contra hlt
    exact hzd (h.before hF _ z (hF.sym.lt u hun z hz) (hF.closed u hun huk z hz) rfl
      (by omega))
  · by_cases hyd : y ∈ d
    · exact h.rnd_le_of_mem_d hyd
    · rcases hall y hy hyd with rfl | rfl
      · exact le_rfl
      · exact absurd rfl hyz

/-- **One removal.** Removing the head `x` of the queue and enqueueing its neighbours with two
remaining neighbours preserves the invariant. -/
theorem FGood.step (hF : FreeRows n R kd) (h : FGood n R kd d (x :: l)) :
    FGood n R kd (d ++ [x]) (l ++ (R x).filter fun u => rdeg R d u = 2) := by
  set F := (R x).filter fun u => decide (rdeg R d u = 2) with hFd
  have hx : x < n := h.lt x (by simp)
  have hxk : kd x = 1 := h.free x (by simp)
  have hxd := h.not_mem
  have hFm : ∀ u ∈ F, u ∈ R x ∧ rdeg R d u = 2 := fun u hu => by
    simpa [hFd] using hu
  have hFn : ∀ u ∈ F, u ∉ d ++ x :: l := fun u hu hm => by
    obtain ⟨h1, h2⟩ := hFm u hu
    have := (h.mem u (hF.sym.lt x hx u h1) (hF.closed x hx hxk u h1)).1 hm
    omega
  have hFr : ∀ u ∈ F, freeRnd n R kd u = freeRnd n R kd x + 1 := fun u hu =>
    h.rnd_new hF (hFm u hu).1 (hFm u hu).2
  have e : d ++ [x] ++ (l ++ F) = (d ++ x :: l) ++ F := by simp
  have hlr : ∀ y ∈ l, freeRnd n R kd x ≤ freeRnd n R kd y ∧
      freeRnd n R kd y ≤ freeRnd n R kd x + 1 := fun y hy =>
    ⟨h.rnd_le_of_mem_l hy, h.span x (by simp) y (by simp [hy])⟩
  refine ⟨?_, ?_, ?_, fun v hv hk => ?_, ?_, ?_⟩
  · rw [e, List.nodup_append]
    exact ⟨h.nodup, (hF.sym.nodup x hx).filter _, fun a ha b hb hab => hFn b hb (hab ▸ ha)⟩
  · rw [e]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.lt y hy
    · exact hF.sym.lt x hx y (hFm y hy).1
  · rw [e]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.free y hy
    · exact hF.closed x hx hxk y (hFm y hy).1
  · rw [e]
    have hr := rdeg_append_singleton (R := R) (S := d) (hF.sym.nodup v hv) hxd
    have hxv : x ∈ R v ↔ v ∈ R x := ⟨hF.sym.symm v hv x, hF.sym.symm x hx v⟩
    by_cases hvq : v ∈ d ++ x :: l
    · have h1 := (h.mem v hv hk).1 hvq
      simp only [List.mem_append, hvq, true_or, true_iff]
      split_ifs at hr <;> omega
    · have h1 : 2 ≤ rdeg R d v := by
        have := (h.mem v hv hk).not.1 hvq
        omega
      simp only [List.mem_append, hvq, false_or]
      constructor
      · intro hvF
        obtain ⟨h3, h4⟩ := hFm v hvF
        simp only [hxv.2 h3, ↓reduceIte] at hr
        omega
      · intro hle
        by_cases hvx : v ∈ R x
        · simp only [hxv.2 hvx, ↓reduceIte] at hr
          simp only [hFd, List.mem_filter, hvx, true_and, decide_eq_true_eq]
          omega
        · simp only [show x ∉ R v from fun h' => hvx (hxv.1 h'), ↓reduceIte] at hr
          omega
  · rw [e, List.pairwise_append]
    refine ⟨h.sorted, List.pairwise_of_forall_mem_list fun a ha b hb => by
      rw [hFr a ha, hFr b hb], fun a ha b hb => ?_⟩
    rw [hFr b hb]
    rcases List.mem_append.1 ha with ha | ha
    · have := h.rnd_le_of_mem_d ha
      omega
    · rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · exact (hlr a ha).2
  · intro a ha b hb
    have ka : freeRnd n R kd x ≤ freeRnd n R kd a ∧
        freeRnd n R kd a ≤ freeRnd n R kd x + 1 := by
      rcases List.mem_append.1 ha with ha | ha
      · exact hlr a ha
      · rw [hFr a ha]; omega
    have kb : freeRnd n R kd x ≤ freeRnd n R kd b ∧
        freeRnd n R kd b ≤ freeRnd n R kd x + 1 := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hlr b hb
      · rw [hFr b hb]; omega
    omega

/-- **Completeness.** With an empty queue every free vertex was removed. -/
theorem FGood.complete (hF : FreeRows n R kd) (h : FGood n R kd d []) :
    ∀ v < n, kd v = 1 → v ∈ d := by
  classical
  by_contra hc
  simp only [not_forall] at hc
  obtain ⟨v₀, hv₀, hk₀, hd₀⟩ := hc
  set S := (range n).filter fun v => kd v = 1 ∧ v ∉ d with hS
  obtain ⟨v, hvS, hv1⟩ := hF.leaf S ⟨v₀, by simp [hS, hv₀, hk₀, hd₀]⟩ fun v hv => by
    simp only [hS, mem_filter, mem_range] at hv
    exact ⟨hv.1, hv.2.1⟩
  simp only [hS, mem_filter, mem_range] at hvS
  have h2 : 2 ≤ rdeg R d v := by
    have := (h.mem v hvS.1 hvS.2.1).not.1 (by simpa using hvS.2.2)
    omega
  have hle : rdeg R d v ≤ ((R v).filter fun u => decide (u ∈ S)).length := by
    rw [rdeg, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun u hu hud => ?_
    simp only [decide_eq_true_eq] at hud ⊢
    simp [hS, hF.sym.lt v hvS.1 u hu, hF.closed v hvS.1 hvS.2.1 u hu, hud]
  omega

end FreeRounds

end GraphLinear.KernelMachine
