import GraphLinear.HEGraph.TreeBall
import GraphLinear.Seeds.Locate

/-!
# Unique colours at the centres of tree balls (`seeds lem::reach`, locating steps)

The two locating steps of `seeds lem::reach`. At a non-seed `v` of degree at least two whose
incoming messages are all finite, the colour is the sorted pair of the messages on two distinct
arcs into `v`, and in a tree ball of radius `4R` at `v` these come from distinct seeds
(`colour_eq_pair`). A vertex `w` with the colour of `v` has two distinct incoming arcs with the
same two pairs; the walks realizing them form a nonbacktracking walk between the same two seeds
through `w`, which in the tree ball is the walk through `v`, so `w = v` (`eq_of_colour_eq`).
Together they give the step structure `LocateSteps`.
-/

namespace GraphLinear

open Finset

/-! ### Sorted values on a finite set -/

/-- If the sorted list of the values of `f` on a finite set starts with `a` and `b`, these are the
values at two distinct points of the set. -/
theorem exists_ne_of_sort_map_eq {α β : Type*} [DecidableEq α] [LinearOrder β] {s : Finset α}
    {f : α → β} {a b : β} {l : List β} (h : (s.val.map f).sort (· ≤ ·) = a :: b :: l) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = a ∧ f y = b := by
  have hm : s.val.map f = a ::ₘ b ::ₘ (l : Multiset β) := by
    rw [← Multiset.sort_eq (s.val.map f) (· ≤ ·), h]
    rfl
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (hm ▸ Multiset.mem_cons_self _ _)
  have hx' : x ∈ s.val := hx
  rw [← Multiset.cons_erase hx', Multiset.map_cons, Multiset.cons_inj_right] at hm
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (hm ▸ Multiset.mem_cons_self _ _)
  rw [← Finset.erase_val, Finset.mem_val, Finset.mem_erase] at hy
  exact ⟨x, hx, y, hy.2, hy.1.symm, rfl, rfl⟩

namespace HEGraph

variable {V H : Type*} (X : HEGraph V H)

/-! ### Walks into the centre of a ball -/

/-- The arcs of a walk of length at most `a` ending at `v` have both ends in the ball of radius
`a` at `v`. -/
theorem mem_ball_of_mem_walk_to [DecidableEq V] [Fintype H] {s v : V} {w : List H} {a : ℕ}
    (hw : X.WalkFromTo s w v) (hlen : w.length ≤ a) {h : H} (hh : h ∈ w) :
    X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a := by
  have hmem : X.opp h ∈ w.reverse.map X.opp := List.mem_map_of_mem (List.mem_reverse.mpr hh)
  have := X.mem_ball_of_mem_walk hw.reverse (by simpa using hlen) hmem
  rw [head_opp] at this
  exact ⟨this.2, this.1⟩

/-- A walk ending with the arc `h` followed by the reverse of a walk ending with another arc
`h'` into the same vertex is nonbacktracking when both walks are. -/
theorem IsNonbacktracking.append_reverse {u u' : List H} {h h' : H} (hnb : X.IsNonbacktracking u)
    (hnb' : X.IsNonbacktracking u') (hl : u.getLast? = some h) (hl' : u'.getLast? = some h')
    (hne : h ≠ h') : X.IsNonbacktracking (u ++ u'.reverse.map X.opp) := by
  refine List.IsChain.append hnb hnb'.reverse fun p hp q hq => ?_
  simp only [List.head?_map, List.head?_reverse, hl, hl', Option.map_some, Option.mem_def,
    Option.some.injEq] at hp hq
  subst hp hq
  exact fun e => hne (X.opp_injective e).symm

/-! ### Finite messages -/

variable [DecidableEq V] [Fintype H] [DecidableEq H] (S : Finset V) (nm : V → ℕ)

omit [DecidableEq H] in
/-- The finite incoming messages at `v` are the messages on the arcs into `v` that carry a finite
message. -/
theorem inMsgs_eq (R : ℕ) (v : V) :
    X.inMsgs S nm R v =
      (univ.filter fun h => X.head h = v ∧ X.msgWalk S nm R h ≠ ⊤).val.map (X.msgWalk S nm R) := by
  unfold inMsgs
  rw [Multiset.filter_map, ← Finset.filter_val, Finset.filter_filter]
  rfl

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A finite message is realized with its own pair, at length at most `R`. -/
theorem realizes_msgVal {R : ℕ} {h : H} (hf : X.msgWalk S nm R h ≠ ⊤) :
    (msgVal (X.msgWalk S nm R h)).1 ≤ R ∧
      X.Realizes S nm h (msgVal (X.msgWalk S nm R h)).1 (msgVal (X.msgWalk S nm R h)).2 := by
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hf
  rw [← hp]
  exact realizes_of_msgWalk_eq hp.symm

/-- If the colour of a vertex `w` is a list of two pairs, `w` is not a seed and two distinct arcs
into `w` carry finite messages with these two pairs. -/
theorem exists_arcs_of_colour_eq {R : ℕ} {w : V} {x y : ℕ × ℕ}
    (hc : X.colour S nm R w = Sum.inr [x, y]) :
    w ∉ S ∧ ∃ k₁ k₂ : H, k₁ ≠ k₂ ∧ X.head k₁ = w ∧ X.head k₂ = w ∧
      X.msgWalk S nm R k₁ ≠ ⊤ ∧ X.msgWalk S nm R k₂ ≠ ⊤ ∧
      msgVal (X.msgWalk S nm R k₁) = x ∧ msgVal (X.msgWalk S nm R k₂) = y := by
  unfold colour at hc
  split_ifs at hc with hw
  refine ⟨hw, ?_⟩
  rw [Sum.inr.injEq, inMsgs_eq] at hc
  rcases hl : ((univ.filter fun h => X.head h = w ∧ X.msgWalk S nm R h ≠ ⊤).val.map
      (X.msgWalk S nm R)).sort (· ≤ ·) with _ | ⟨m₁, _ | ⟨m₂, l⟩⟩ <;> rw [hl] at hc
  · simp at hc
  · simp at hc
  · simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hc
    obtain ⟨k₁, hk₁, k₂, hk₂, hne, rfl, rfl⟩ := exists_ne_of_sort_map_eq hl
    rw [mem_filter] at hk₁ hk₂
    exact ⟨k₁, k₂, hne, hk₁.2.1, hk₂.2.1, hk₁.2.2, hk₂.2.2, hc.1, hc.2⟩

end HEGraph

namespace Seeds

open HEGraph

/-- `seeds lem::reach`, locating step (b): at a non-seed whose incoming arcs all carry finite
messages, the colour is the sorted pair of the messages on two distinct arcs `h₁ ≠ h₂`, with
distinct seed names. The two least finite incoming messages come from distinct arcs (there are at
least two arcs into `v`); equal names would mean the same seed, hence two nonbacktracking walks of
length at most `R` from that seed to `v`, equal in the tree ball (`IsTreeBall.walk_unique`), so
`h₁ = h₂`. -/
theorem colour_eq_pair : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (S : Finset V) (nm : V → ℕ) {R : ℕ} {v : V}, v ∉ S →
    X.IsTreeBall v (4 * R) → Set.InjOn nm S → 2 ≤ X.degree v →
    (∀ h, X.head h = v → X.msgWalk S nm R h ≠ ⊤) →
    ∃ h₁ h₂ : H, h₁ ≠ h₂ ∧ X.head h₁ = v ∧ X.head h₂ = v ∧
      X.colour S nm R v =
        Sum.inr [msgVal (X.msgWalk S nm R h₁), msgVal (X.msgWalk S nm R h₂)] ∧
      (msgVal (X.msgWalk S nm R h₁)).2 ≠ (msgVal (X.msgWalk S nm R h₂)).2 := by
  intro V H _ _ _ _ X S nm R v hvS hv hnm hdeg hfin
  set s := univ.filter fun h => X.head h = v ∧ X.msgWalk S nm R h ≠ ⊤ with hs
  have hcard : 2 ≤ #s := by
    refine hdeg.trans (card_le_card_of_injOn X.opp (fun h hh => ?_)
      (X.opp_injective.injOn))
    have hh' : X.vtx h = v := (mem_filter.mp hh).2
    have hhead : X.head (X.opp h) = v := by rw [head_opp, hh']
    exact mem_filter.mpr ⟨mem_univ _, hhead, hfin _ hhead⟩
  have hlen : 2 ≤ ((s.val.map (X.msgWalk S nm R)).sort (· ≤ ·)).length := by
    rw [Multiset.length_sort, Multiset.card_map]
    exact hcard
  rcases hl : (s.val.map (X.msgWalk S nm R)).sort (· ≤ ·) with _ | ⟨m₁, _ | ⟨m₂, l⟩⟩ <;>
    rw [hl] at hlen
  · simp at hlen
  · simp at hlen
  obtain ⟨h₁, hh₁, h₂, hh₂, h12, rfl, rfl⟩ := exists_ne_of_sort_map_eq hl
  rw [mem_filter] at hh₁ hh₂
  refine ⟨h₁, h₂, h12, hh₁.2.1, hh₂.2.1, ?_, fun hname => h12 ?_⟩
  · unfold colour
    rw [ite_eq_right hvS, inMsgs_eq, ← hs, hl]
    rfl
  -- equal names: the same seed, two walks from it to `v`, equal in the tree ball
  obtain ⟨hR₁, s₁, hs₁, hn₁, u₁, hu₁, hnb₁, hw₁, hl₁⟩ := X.realizes_msgVal S nm hh₁.2.2
  obtain ⟨hR₂, s₂, hs₂, hn₂, u₂, hu₂, hnb₂, hw₂, hl₂⟩ := X.realizes_msgVal S nm hh₂.2.2
  have hs12 : s₁ = s₂ := hnm hs₁ hs₂ (by rw [hn₁, hn₂, hname])
  subst hs12
  rw [hh₁.2.1] at hw₁
  rw [hh₂.2.1] at hw₂
  have hin : ∀ {u : List H}, X.WalkFromTo s₁ u v → u.length ≤ R →
      ∀ h ∈ u, X.vtx h ∈ X.ball v (4 * R) ∧ X.head h ∈ X.ball v (4 * R) := by
    intro u hu hlenu h hh
    have := X.mem_ball_of_mem_walk_to hu hlenu hh
    exact ⟨X.ball_mono v (by omega) this.1, X.ball_mono v (by omega) this.2⟩
  have hu := hv.walk_unique X hw₁ hw₂ hnb₁ hnb₂ (hin hw₁ (hu₁ ▸ hR₁)) (hin hw₂ (hu₂ ▸ hR₂))
  rw [hu, hl₂, Option.some.injEq] at hl₁
  exact hl₁.symm

/-- `seeds lem::reach`, locating step (c): a vertex `w` with the colour of `v` has two distinct
incoming arcs carrying the same two pairs; the walks realizing them, the first followed by the
reverse of the second, form a nonbacktracking walk between the same two seeds of total length at
most `2R`, inside the ball of radius `2R ≤ 4R` at `v`; by `IsTreeBall.walk_unique` it is the walk
through `v`, and the first `t₁` arcs end at `w` and at `v`, so `w = v`. A seed `w` has an `inl`
colour, so `w ∉ S`. -/
theorem eq_of_colour_eq : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (S : Finset V) (nm : V → ℕ) {R : ℕ} {v w : V}, v ∉ S →
    X.IsTreeBall v (4 * R) → Set.InjOn nm S → ∀ {h₁ h₂ : H}, h₁ ≠ h₂ → X.head h₁ = v →
    X.head h₂ = v →
    X.colour S nm R v = Sum.inr [msgVal (X.msgWalk S nm R h₁), msgVal (X.msgWalk S nm R h₂)] →
    X.msgWalk S nm R h₁ ≠ ⊤ → X.msgWalk S nm R h₂ ≠ ⊤ →
    (msgVal (X.msgWalk S nm R h₁)).2 ≠ (msgVal (X.msgWalk S nm R h₂)).2 →
    X.colour S nm R w = X.colour S nm R v → w = v := by
  intro V H _ _ _ _ X S nm R v w _ hv hnm h₁ h₂ h12 hh₁ hh₂ hcol hf₁ hf₂ _ hcw
  rw [hcol] at hcw
  obtain ⟨-, k₁, k₂, hk12, hk₁, hk₂, hg₁, hg₂, hv₁, hv₂⟩ := X.exists_arcs_of_colour_eq S nm hcw
  -- the walks realizing the four messages
  obtain ⟨hR₁, s₁, hs₁, hn₁, u₁, hu₁, hnb₁, hw₁, hl₁⟩ := X.realizes_msgVal S nm hf₁
  obtain ⟨hR₂, s₂, hs₂, hn₂, u₂, hu₂, hnb₂, hw₂, hl₂⟩ := X.realizes_msgVal S nm hf₂
  obtain ⟨-, s₁', hs₁', hn₁', u₁', hu₁', hnb₁', hw₁', hl₁'⟩ := X.realizes_msgVal S nm hg₁
  obtain ⟨-, s₂', hs₂', hn₂', u₂', hu₂', hnb₂', hw₂', hl₂'⟩ := X.realizes_msgVal S nm hg₂
  rw [hv₁] at hu₁' hn₁'
  rw [hv₂] at hu₂' hn₂'
  obtain rfl : s₁' = s₁ := hnm hs₁' hs₁ (hn₁'.trans hn₁.symm)
  obtain rfl : s₂' = s₂ := hnm hs₂' hs₂ (hn₂'.trans hn₂.symm)
  rw [hh₁] at hw₁
  rw [hh₂] at hw₂
  rw [hk₁] at hw₁'
  rw [hk₂] at hw₂'
  -- arcs near `v`, and arcs near a seed within distance `R` of `v`
  have hopp : ∀ {a : ℕ} {h : H}, X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a →
      X.vtx (X.opp h) ∈ X.ball v a ∧ X.head (X.opp h) ∈ X.ball v a := by
    intro a h hh
    rw [head_opp]
    exact ⟨hh.2, hh.1⟩
  have hnear : ∀ {s x : V} {u u' : List H}, X.WalkFromTo s u v → u.length ≤ R →
      X.WalkFromTo s u' x → u'.length ≤ R →
      ∀ h ∈ u', X.vtx h ∈ X.ball v (4 * R) ∧ X.head h ∈ X.ball v (4 * R) := by
    intro s x u u' hu hlu hu' hlu' h hh
    have hsv : s ∈ X.ball v R := X.mem_ball.mpr ⟨u.reverse.map X.opp, by simpa using hlu,
      hu.reverse⟩
    have hb := X.mem_ball_of_mem_walk hu' hlu' hh
    have hsub : X.ball s R ⊆ X.ball v (4 * R) :=
      (X.ball_subset_ball hsv).trans (X.ball_mono v (by omega))
    exact ⟨hsub hb.1, hsub hb.2⟩
  have hjoin : ∀ {u u' : List H}, (∀ h ∈ u, X.vtx h ∈ X.ball v (4 * R) ∧
      X.head h ∈ X.ball v (4 * R)) → (∀ h ∈ u', X.vtx h ∈ X.ball v (4 * R) ∧
      X.head h ∈ X.ball v (4 * R)) → ∀ h ∈ u ++ u'.reverse.map X.opp,
      X.vtx h ∈ X.ball v (4 * R) ∧ X.head h ∈ X.ball v (4 * R) := by
    intro u u' hu hu' h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact hu h hh
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
      exact hopp (hu' k (List.mem_reverse.mp hk))
  have hP := X.walkFromTo_append.mpr ⟨v, hw₁, hw₂.reverse⟩
  have hQ := X.walkFromTo_append.mpr ⟨w, hw₁', hw₂'.reverse⟩
  have hR₁' : u₁.length ≤ R := hu₁ ▸ hR₁
  have hR₂' : u₂.length ≤ R := hu₂ ▸ hR₂
  have heq := hv.walk_unique X hP hQ (hnb₁.append_reverse X hnb₂ hl₁ hl₂ h12)
    (hnb₁'.append_reverse X hnb₂' hl₁' hl₂' hk12)
    (hjoin (hnear hw₁ hR₁' hw₁ hR₁') (hnear hw₂ hR₂' hw₂ hR₂'))
    (hjoin (hnear hw₁ hR₁' hw₁' (hu₁' ▸ hR₁)) (hnear hw₂ hR₂' hw₂' (hu₂' ▸ hR₂)))
  obtain ⟨rfl, -⟩ := List.append_inj heq (hu₁.trans hu₁'.symm)
  rw [hl₁, Option.some.injEq] at hl₁'
  rw [← hk₁, ← hl₁', hh₁]

/-- The locating steps of `seeds lem::reach`. -/
theorem locateSteps : LocateSteps := ⟨colour_eq_pair, eq_of_colour_eq⟩

end Seeds

end GraphLinear
