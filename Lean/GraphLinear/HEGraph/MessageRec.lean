import GraphLinear.HEGraph.Messages

/-!
# Messages by walks and by recursion

The messages of `kernel def::messages`, least pairs over the nonbacktracking walks from the seeds,
agree with the recursion of `kernel lem::queue` for every length bound `R`. For `R ≥ 1` they satisfy
the fixed-point form of that recursion with the cap at `R`, and they are its only solution.
-/

namespace GraphLinear.HEGraph

open Finset

/-! ### Lengthening and capping messages -/

@[simp] theorem bump_top : bump ⊤ = ⊤ := rfl

@[simp] theorem bump_coe (p : ℕ ×ₗ ℕ) :
    bump (p : Msg) = ((toLex ((ofLex p).1 + 1, (ofLex p).2) : ℕ ×ₗ ℕ) : Msg) := rfl

/-- Lengthening is monotone. -/
theorem bump_mono : Monotone bump := by
  intro m m' hm
  induction m' using WithTop.recTopCoe with
  | top => simp
  | coe q =>
    induction m using WithTop.recTopCoe with
    | top => simp at hm
    | coe p =>
      rw [bump_coe, bump_coe, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
      rw [WithTop.coe_le_coe, Prod.Lex.le_iff] at hm
      dsimp only
      omega

/-- A lengthened message is finite exactly when the message is, one longer. -/
theorem bump_eq_coe {m : Msg} {p : ℕ ×ₗ ℕ} (h : bump m = p) :
    ∃ q : ℕ ×ₗ ℕ, m = q ∧ p = toLex ((ofLex q).1 + 1, (ofLex q).2) := by
  induction m using WithTop.recTopCoe with
  | top => simp at h
  | coe q =>
    rw [bump_coe, WithTop.coe_inj] at h
    exact ⟨q, rfl, h.symm⟩

@[simp] theorem cap_top (R : ℕ) : cap R ⊤ = ⊤ := rfl

theorem cap_coe (R : ℕ) (p : ℕ ×ₗ ℕ) :
    cap R (p : Msg) = if (ofLex p).1 ≤ R then (p : Msg) else ⊤ := rfl

/-- The cap keeps exactly the finite messages of length at most `R`. -/
theorem cap_eq_coe_iff {R : ℕ} {m : Msg} {p : ℕ ×ₗ ℕ} :
    cap R m = p ↔ m = p ∧ (ofLex p).1 ≤ R := by
  induction m using WithTop.recTopCoe with
  | top => simp
  | coe q =>
    rw [cap_coe]
    split_ifs with hq
    · refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rw [WithTop.coe_inj] at h
      exact h ▸ hq
    · simp only [WithTop.top_ne_coe, false_iff, not_and, WithTop.coe_inj]
      rintro rfl
      exact hq

/-- A finite infimum of lengthened messages is attained, at a finite message. -/
theorem inf_bump_eq_coe {ι : Type*} {s : Finset ι} {f : ι → Msg} {p : ℕ ×ₗ ℕ}
    (h : (s.inf fun i => bump (f i)) = p) :
    ∃ i ∈ s, ∃ q : ℕ ×ₗ ℕ, f i = q ∧ p = toLex ((ofLex q).1 + 1, (ofLex q).2) := by
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, inf_empty] at h
    exact absurd h WithTop.top_ne_coe
  · obtain ⟨i, hi, hie⟩ := exists_mem_eq_inf s hne fun i => bump (f i)
    rw [hie] at h
    exact ⟨i, hi, bump_eq_coe h⟩

/-! ### Realized pairs -/

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]
variable (S : Finset V) (nm : V → ℕ)

section Realizes

variable {X S nm}

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Realized pairs have length at least one. -/
theorem Realizes.one_le {h : H} {t a : ℕ} (hr : X.Realizes S nm h t a) : 1 ≤ t := by
  obtain ⟨s, -, -, w, rfl, -, -, hl⟩ := hr
  rcases w with _ | ⟨b, w⟩
  · simp at hl
  · simp

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A pair of length `t + 1` is realized at `h` either by the one-arc walk `[h]` from a seed
(then `t = 0`), or by lengthening a pair of length `t` realized at an arc `h'` into the tail of `h`
with `h' ≠ opp h`. -/
theorem realizes_succ_iff {h : H} {t a : ℕ} :
    X.Realizes S nm h (t + 1) a ↔ (t = 0 ∧ X.vtx h ∈ S ∧ nm (X.vtx h) = a) ∨
      ∃ h', (X.head h' = X.vtx h ∧ h' ≠ X.opp h) ∧ X.Realizes S nm h' t a := by
  unfold Realizes IsNonbacktracking
  constructor
  · rintro ⟨s, hs, rfl, w, hw, hnb, hwalk, hl⟩
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    rw [walkFromTo_concat] at hwalk
    rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hw
    rcases u.eq_nil_or_concat with rfl | ⟨u, h', rfl⟩
    · left
      simp only [walkFromTo_nil, List.length_nil] at hwalk hw
      exact ⟨hw.symm, hwalk.1 ▸ hs, by rw [hwalk.1]⟩
    · right
      rw [List.concat_eq_append] at hw hwalk hnb
      rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hnb
      rw [walkFromTo_concat] at hwalk
      refine ⟨h', ⟨hwalk.1.2, fun e => hnb.2.1 (by rw [e, opp_opp])⟩, s, hs, rfl, u ++ [h'],
        hw, hnb.1, ?_, by simp⟩
      rw [walkFromTo_concat]
      exact ⟨hwalk.1.1, rfl⟩
  · rintro (⟨rfl, hs, rfl⟩ | ⟨h', ⟨hh', hne⟩, s, hs, rfl, w, hw, hnb, hwalk, hl⟩)
    · exact ⟨X.vtx h, hs, rfl, [h], rfl, List.isChain_singleton _, by simp, rfl⟩
    · refine ⟨s, hs, rfl, w ++ [h], by simp [hw], ?_, ?_, by simp⟩
      · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hl
        rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
        exact ⟨hnb, fun e => hne (by rw [e, opp_opp]), List.isChain_singleton _⟩
      · rw [walkFromTo_concat, ← hh']
        exact ⟨hwalk, rfl⟩

end Realizes

/-! ### Messages by walks -/

section Walk

variable {X S nm}

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A realized pair of length at most `R` bounds the message from above. -/
theorem msgWalk_le {R : ℕ} {h : H} {t a : ℕ} (hr : X.Realizes S nm h t a) (ht : t ≤ R) :
    X.msgWalk S nm R h ≤ ((toLex (t, a) : ℕ ×ₗ ℕ) : Msg) := by
  unfold msgWalk
  apply Finset.min_le
  obtain ⟨s, hs, hsa, -⟩ := id hr
  simp only [mem_image, mem_filter, mem_product, mem_range]
  exact ⟨(t, a), ⟨⟨by omega, s, hs, hsa⟩, hr⟩, rfl⟩

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A lower bound for all realized pairs of length at most `R` bounds the message from below. -/
theorem le_msgWalk {R : ℕ} {h : H} {m : Msg}
    (hm : ∀ t a, t ≤ R → X.Realizes S nm h t a → m ≤ ((toLex (t, a) : ℕ ×ₗ ℕ) : Msg)) :
    m ≤ X.msgWalk S nm R h := by
  unfold msgWalk
  refine Finset.le_min fun p hp => ?_
  simp only [mem_image, mem_filter, mem_product, mem_range] at hp
  obtain ⟨q, ⟨⟨hq1, -⟩, hq⟩, rfl⟩ := hp
  exact hm q.1 q.2 (by omega) hq

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A finite message is a realized pair of length at most `R`. -/
theorem realizes_of_msgWalk_eq {R : ℕ} {h : H} {p : ℕ ×ₗ ℕ} (hp : X.msgWalk S nm R h = p) :
    (ofLex p).1 ≤ R ∧ X.Realizes S nm h (ofLex p).1 (ofLex p).2 := by
  unfold msgWalk at hp
  have hmem := Finset.mem_of_min hp
  simp only [mem_image, mem_filter, mem_product, mem_range] at hmem
  obtain ⟨q, ⟨⟨hq1, -⟩, hq⟩, rfl⟩ := hmem
  exact ⟨by simp only [ofLex_toLex]; omega, hq⟩

end Walk

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- No walk of length zero ends with an arc. -/
@[simp] theorem msgWalk_zero (h : H) : X.msgWalk S nm 0 h = ⊤ :=
  top_le_iff.mp (le_msgWalk fun _ _ ht hr => absurd hr.one_le (by omega))

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Messages decrease as the length bound grows. -/
theorem msgWalk_succ_le (R : ℕ) (h : H) : X.msgWalk S nm (R + 1) h ≤ X.msgWalk S nm R h :=
  le_msgWalk fun _ _ ht hr => msgWalk_le hr (by omega)

/-- One step of the recursion for the messages: an arc leaving a seed carries length one and the
seed's name; any other arc carries the least admissible incoming message for the bound `R`,
lengthened by one. -/
theorem msgWalk_succ (R : ℕ) (h : H) :
    X.msgWalk S nm (R + 1) h =
      if X.vtx h ∈ S then ((toLex (1, nm (X.vtx h)) : ℕ ×ₗ ℕ) : Msg)
      else (univ.filter fun h' => X.head h' = X.vtx h ∧ h' ≠ X.opp h).inf
        fun h' => bump (X.msgWalk S nm R h') := by
  split_ifs with hs
  · refine le_antisymm (msgWalk_le (realizes_succ_iff.mpr (Or.inl ⟨rfl, hs, rfl⟩)) (by omega))
      (le_msgWalk fun t a _ hr => ?_)
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hr.one_le; omega⟩
    rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
    rcases realizes_succ_iff.mp hr with ⟨rfl, -, rfl⟩ | ⟨h', -, hr'⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · have := hr'.one_le
      exact Or.inl (by dsimp only; omega)
  · refine le_antisymm (Finset.le_inf fun h' hh' => ?_) (le_msgWalk fun t a ht hr => ?_)
    · rw [mem_filter] at hh'
      by_cases hm : X.msgWalk S nm R h' = ⊤
      · rw [hm, bump_top]
        exact le_top
      · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hm
        rw [← hp, bump_coe]
        obtain ⟨hpR, hr⟩ := realizes_of_msgWalk_eq hp.symm
        exact msgWalk_le (realizes_succ_iff.mpr (Or.inr ⟨h', hh'.2, hr⟩)) (by omega)
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hr.one_le; omega⟩
      rcases realizes_succ_iff.mp hr with ⟨-, hs', -⟩ | ⟨h', hh', hr'⟩
      · exact absurd hs' hs
      · exact (Finset.inf_le (f := fun h' => bump (X.msgWalk S nm R h'))
          (mem_filter.mpr ⟨mem_univ _, hh'⟩)).trans (bump_mono (msgWalk_le hr' (by omega)))

/-- The two definitions of the messages agree. Walks through a seed after their start are never
minimal, since the suffix from that seed is shorter. -/
theorem msgWalk_eq_msgRec (R : ℕ) (h : H) : X.msgWalk S nm R h = X.msgRec S nm R h := by
  induction R generalizing h with
  | zero => rw [msgWalk_zero, msgRec]
  | succ R ih =>
    rw [msgWalk_succ, msgRec]
    simp only [ih]

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- The message with bound `R` is the message with bound `R + 1` with the cap at `R`. -/
theorem msgWalk_eq_cap (R : ℕ) (h : H) :
    X.msgWalk S nm R h = cap R (X.msgWalk S nm (R + 1) h) := by
  by_cases hm : X.msgWalk S nm (R + 1) h = ⊤
  · rw [hm, cap_top]
    exact top_le_iff.mp (hm ▸ X.msgWalk_succ_le S nm R h)
  · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hm
    rw [← hp, cap_coe]
    obtain ⟨hpR, hr⟩ := realizes_of_msgWalk_eq hp.symm
    split_ifs with hle
    · exact le_antisymm (msgWalk_le hr hle) (hp ▸ X.msgWalk_succ_le S nm R h)
    · refine top_le_iff.mp (le_msgWalk fun t a ht hr' => ?_)
      have hle' := msgWalk_le hr' (by omega : t ≤ R + 1)
      rw [← hp, WithTop.coe_le_coe] at hle'
      have := Prod.Lex.monotone_fst _ _ hle'
      simp only [ofLex_toLex] at this
      omega

/-- The messages satisfy the fixed-point form of the recursion, with the cap at `R`. -/
theorem msgWalk_fixed (R : ℕ) (hR : 0 < R) (h : H) :
    X.msgWalk S nm R h =
      if X.vtx h ∈ S then ((toLex (1, nm (X.vtx h)) : ℕ ×ₗ ℕ) : Msg)
      else cap R ((univ.filter fun h' => X.head h' = X.vtx h ∧ h' ≠ X.opp h).inf
        fun h' => bump (X.msgWalk S nm R h')) := by
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  split_ifs with hs
  · rw [msgWalk_succ]
    simp only [hs, ↓reduceIte]
  · rw [X.msgWalk_eq_cap S nm (R + 1) h, X.msgWalk_succ S nm (R + 1) h]
    simp only [hs, ↓reduceIte]

/-! ### Uniqueness of the fixed point -/

/-- The fixed-point form of the recursion of `kernel lem::queue` with the cap at `R`: an arc
leaving a seed carries length one and the seed's name; any other arc carries the least admissible
incoming value lengthened by one, if its length is at most `R`, and `⊤` otherwise. -/
def MsgFixed (R : ℕ) (f : H → Msg) : Prop :=
  ∀ h, f h = if X.vtx h ∈ S then ((toLex (1, nm (X.vtx h)) : ℕ ×ₗ ℕ) : Msg)
    else cap R ((univ.filter fun h' => X.head h' = X.vtx h ∧ h' ≠ X.opp h).inf
      fun h' => bump (f h'))

section Fixed

variable {X S nm} {R : ℕ} {f g : H → Msg}

/-- The finite values of a solution have length at least one. -/
theorem MsgFixed.one_le (hf : X.MsgFixed S nm R f) {h : H} {p : ℕ ×ₗ ℕ} (hp : f h = p) :
    1 ≤ (ofLex p).1 := by
  rw [hf h] at hp
  split_ifs at hp with hs
  · rw [← WithTop.coe_inj.mp hp, ofLex_toLex]
  · obtain ⟨hinf, -⟩ := cap_eq_coe_iff.mp hp
    obtain ⟨_, -, q, -, rfl⟩ := inf_bump_eq_coe hinf
    simp

/-- The inductive step of uniqueness: two solutions that agree wherever either takes a finite
value of length at most `t` agree wherever the first takes a finite value of length `t + 1`. -/
theorem MsgFixed.eq_of_le (hf : X.MsgFixed S nm R f) (hg : X.MsgFixed S nm R g) {t : ℕ}
    (ih : ∀ h (p : ℕ ×ₗ ℕ), (f h = p ∨ g h = p) → (ofLex p).1 ≤ t → f h = g h)
    {h : H} {p : ℕ ×ₗ ℕ} (hp : f h = p) (ht : (ofLex p).1 ≤ t + 1) : f h = g h := by
  rw [hf h] at hp
  rw [hf h, hg h]
  split_ifs at hp ⊢ with hs
  · rfl
  obtain ⟨hinf, hpR⟩ := cap_eq_coe_iff.mp hp
  rw [hp]
  refine (cap_eq_coe_iff.mpr ⟨?_, hpR⟩).symm
  obtain ⟨h0, hh0, q, hq, rfl⟩ := inf_bump_eq_coe hinf
  simp only [ofLex_toLex] at ht
  have hg0 : f h0 = g h0 := ih h0 q (Or.inl hq) (by omega)
  refine le_antisymm ?_ (Finset.le_inf fun h' hh' => ?_)
  · exact (Finset.inf_le (f := fun h' => bump (g h')) hh0).trans_eq
      (by rw [← hg0, hq, bump_coe])
  · by_contra hlt
    rw [not_le] at hlt
    have hne : g h' ≠ ⊤ := fun e => by
      rw [e, bump_top] at hlt
      exact not_top_lt hlt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hr, bump_coe, WithTop.coe_lt_coe] at hlt
    have hr1 := Prod.Lex.monotone_fst _ _ hlt.le
    simp only [ofLex_toLex] at hr1
    have hfg : f h' = g h' := ih h' r (Or.inr hr.symm) (by omega)
    have hle := Finset.inf_le (f := fun h' => bump (f h')) hh'
    rw [hinf, hfg, ← hr, bump_coe, WithTop.coe_le_coe] at hle
    exact absurd hlt (not_lt.mpr hle)

/-- Two solutions of the fixed-point form agree. -/
theorem MsgFixed.unique (hf : X.MsgFixed S nm R f) (hg : X.MsgFixed S nm R g) : f = g := by
  have key : ∀ t h (p : ℕ ×ₗ ℕ), (f h = p ∨ g h = p) → (ofLex p).1 ≤ t → f h = g h := by
    intro t
    induction t with
    | zero =>
      rintro h p (hp | hp) ht
      · exact absurd (hf.one_le hp) (by omega)
      · exact absurd (hg.one_le hp) (by omega)
    | succ t ih =>
      rintro h p (hp | hp) ht
      · exact hf.eq_of_le hg ih hp ht
      · exact (hg.eq_of_le hf (fun h p hp ht => (ih h p hp.symm ht).symm) hp ht).symm
  funext h
  by_cases hfh : f h = ⊤
  · by_cases hgh : g h = ⊤
    · rw [hfh, hgh]
    · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hgh
      exact key _ h p (Or.inr hp.symm) le_rfl
  · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hfh
    exact key _ h p (Or.inl hp.symm) le_rfl

end Fixed

/-- For `R ≥ 1` the messages are a solution of the fixed-point form. -/
theorem msgFixed_msgWalk (R : ℕ) (hR : 0 < R) : X.MsgFixed S nm R (X.msgWalk S nm R) :=
  X.msgWalk_fixed S nm R hR

/-- The fixed-point form determines the messages: any function satisfying it is `msgWalk`. -/
theorem msgWalk_unique (R : ℕ) (hR : 0 < R) (f : H → Msg)
    (hf : ∀ h, f h = if X.vtx h ∈ S then ((toLex (1, nm (X.vtx h)) : ℕ ×ₗ ℕ) : Msg)
      else cap R ((univ.filter fun h' => X.head h' = X.vtx h ∧ h' ≠ X.opp h).inf
        fun h' => bump (f h'))) :
    f = X.msgWalk S nm R :=
  MsgFixed.unique hf (X.msgFixed_msgWalk S nm R hR)

end GraphLinear.HEGraph
