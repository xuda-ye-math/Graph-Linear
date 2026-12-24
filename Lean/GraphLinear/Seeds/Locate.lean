import GraphLinear.HEGraph.MessageRec
import GraphLinear.Seeds.Events

/-!
# Unique propagated colours (`seeds lem::reach`, deterministic part)

If names are injective on the seeds and every branch at the centre `v` of a tree ball of radius
`4R` has a seed within distance `R`, then the colour of `v` is unique in the whole half-edge
multigraph: every incoming message at `v` is finite, the colour is the sorted pair of the
messages on two distinct arcs coming from distinct seeds, and a vertex `w` with the same colour
gives a nonbacktracking walk between the same two seeds through `w`, which in the tree ball is the
path through `v`, so `w = v`. With distinct types and candidates in every branch at distance `R`,
the candidates found are seeds, so every centre of a tree ball of radius `4R` is outside `Q`; if
moreover at most `U*` vertices have no tree ball of radius `4R`, the kernel procedure accepts for
every naming injective on the seeds (`seeds thm::sparse`, deterministic assembly).

The two locating steps are the open steps of `LocateSteps`.
-/

namespace GraphLinear.Seeds

open Finset Scales Decomp Kernel HEGraph

/-- `seeds lem::reach`, locating step (a): a seed at the end of a nonbacktracking walk of length
`t ≤ R` from `v` starting with the arc `a` realizes the pair `(t, nm s)` on the reverse arc into
`v`, so this incoming message is finite (`msgWalk_le`). -/
theorem msgWalk_ne_top_of_walk {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (S : Finset V) (nm : V → ℕ) {R : ℕ} {v s : V} {a : H} {w : List H}
    (hs : s ∈ S) (hlen : w.length ≤ R) (hhead : w.head? = some a)
    (hnb : X.IsNonbacktracking w) (hw : X.WalkFromTo v w s) : X.msgWalk S nm R (X.opp a) ≠ ⊤ := by
  obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  have hr : X.Realizes S nm (X.opp b) (b :: w').length (nm s) := by
    refine ⟨s, hs, rfl, (b :: w').reverse.map X.opp, by simp, hnb.reverse, ?_, ?_⟩
    · rw [head_opp, hw.1]
      exact hw.reverse
    · simp
  intro htop
  have h := msgWalk_le hr hlen
  rw [htop, top_le_iff] at h
  exact WithTop.coe_ne_top h

/-- The open steps of `seeds lem::reach` (locating part). -/
structure LocateSteps : Prop where
  /-- `seeds lem::reach`, locating step (b): at a non-seed whose incoming arcs all carry finite
  messages, the colour is the sorted pair of the messages on two DISTINCT arcs `h₁ ≠ h₂`, with
  distinct seed names. Proof: the two least finite incoming messages come from distinct arcs
  (equal values have multiplicity two over a duplicate-free arc set, degree at least two); equal
  names would mean the same seed (`hnm`), hence two nonbacktracking walks of length at most `R`
  from that seed to `v`, equal by `IsTreeBall.walk_unique`, so `h₁ = h₂`. -/
  colour_eq_pair : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (S : Finset V) (nm : V → ℕ) {R : ℕ} {v : V}, v ∉ S →
    X.IsTreeBall v (4 * R) → Set.InjOn nm S → 2 ≤ X.degree v →
    (∀ h, X.head h = v → X.msgWalk S nm R h ≠ ⊤) →
    ∃ h₁ h₂ : H, h₁ ≠ h₂ ∧ X.head h₁ = v ∧ X.head h₂ = v ∧
      X.colour S nm R v =
        Sum.inr [msgVal (X.msgWalk S nm R h₁), msgVal (X.msgWalk S nm R h₂)] ∧
      (msgVal (X.msgWalk S nm R h₁)).2 ≠ (msgVal (X.msgWalk S nm R h₂)).2
  /-- `seeds lem::reach`, locating step (c): a vertex `w` with the colour of `v` has two distinct
  incoming arcs carrying the same two pairs; the walks realizing them, the first followed by the
  reverse of the second, form a nonbacktracking walk between the same two seeds of total length
  at most `2R`, inside the tree ball of radius `3R ≤ 4R` at `v`; by `IsTreeBall.walk_unique` it is
  the path through `v`, and the length from the first seed gives `w = v`. A seed `w` has an `inl`
  colour, so `w ∉ S`. -/
  eq_of_colour_eq : ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (X : HEGraph V H) (S : Finset V) (nm : V → ℕ) {R : ℕ} {v w : V}, v ∉ S →
    X.IsTreeBall v (4 * R) → Set.InjOn nm S → ∀ {h₁ h₂ : H}, h₁ ≠ h₂ → X.head h₁ = v →
    X.head h₂ = v →
    X.colour S nm R v = Sum.inr [msgVal (X.msgWalk S nm R h₁), msgVal (X.msgWalk S nm R h₂)] →
    X.msgWalk S nm R h₁ ≠ ⊤ → X.msgWalk S nm R h₂ ≠ ⊤ →
    (msgVal (X.msgWalk S nm R h₁)).2 ≠ (msgVal (X.msgWalk S nm R h₂)).2 →
    X.colour S nm R w = X.colour S nm R v → w = v

namespace LocateSteps

variable (hL : LocateSteps) {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
  [DecidableEq H] (X : HEGraph V H)
include hL

/-- `seeds lem::reach`, locating (deterministic): if names are injective on the seeds and every
branch at the centre `v` of a tree ball of radius `4R` has a seed within distance `R`, then the
colour of `v` is unique in the whole kernel. -/
theorem not_mem_ambiguous (S : Finset V) (nm : V → ℕ) (hnm : Set.InjOn nm S) {R : ℕ} {v : V}
    (hv : X.IsTreeBall v (4 * R)) (hdeg : 2 ≤ X.degree v)
    (hS : ∀ a, X.vtx a = v → ∃ (w : List H) (s : V), w.length ≤ R ∧ w.head? = some a ∧
      X.IsNonbacktracking w ∧ X.WalkFromTo v w s ∧ s ∈ S) :
    v ∉ X.ambiguous S nm R := by
  by_cases hvS : v ∈ S
  · exact Finset.disjoint_left.mp (X.disjoint_ambiguous S nm R hnm) hvS
  have hfin : ∀ h, X.head h = v → X.msgWalk S nm R h ≠ ⊤ := by
    intro h hh
    obtain ⟨w, s, hlen, hhead, hnb, hw, hs⟩ := hS (X.opp h) (by rw [← hh]; rfl)
    have := msgWalk_ne_top_of_walk X S nm hs hlen hhead hnb hw
    rwa [X.opp_opp] at this
  obtain ⟨h₁, h₂, h12, hh₁, hh₂, hcol, hne⟩ := hL.colour_eq_pair X S nm hvS hv hnm hdeg hfin
  rw [mem_ambiguous]
  rintro ⟨w, hwv, hc⟩
  exact hwv (hL.eq_of_colour_eq X S nm hvS hv hnm h12 hh₁ hh₂ hcol (hfin h₁ hh₁) (hfin h₂ hh₂)
    hne hc)

/-- `seeds lem::reach`, deterministic assembly on a half-edge multigraph of minimum degree three:
with distinct types and a candidate in every branch at distance `R` around every centre of a tree
ball of radius `4R`, every such centre has a unique colour, for every naming injective on the
seeds. Candidates found at distance `R` have tree balls of radius `3r` (`R + 3r ≤ 4R`), so they
are retained, hence seeds (`seedsOf_eq_of_typesDistinct`); then `not_mem_ambiguous`. -/
theorem not_mem_ambiguous_of_good (hdeg : ∀ v, 3 ≤ X.degree v) (d : V → ℕ) (ℓ' : ℕ)
    (nm : V → ℕ) (hnm : Set.InjOn nm (X.seedsOf d ℓ'))
    (h2 : TypesDistinct X (markOf d) (seedRadius ℓ') (3 * seedRadius ℓ'))
    (h3 : ReachBits X (bitsOf (leafThreshold ℓ') d) (messageRadius ℓ')) {v : V}
    (htree : X.IsTreeBall v (4 * messageRadius ℓ')) :
    v ∉ X.ambiguous (X.seedsOf d ℓ') nm (messageRadius ℓ') := by
  have hseeds := seedsOf_eq_of_typesDistinct X d ℓ' h2
  refine hL.not_mem_ambiguous X _ nm hnm htree (le_trans (by norm_num) (hdeg v)) fun a ha => ?_
  obtain ⟨w, x, hlen, hhead, hnb, hw, hx⟩ := h3 v htree a ha
  refine ⟨w, x, hlen.le, hhead, hnb, hw, ?_⟩
  rw [hseeds, mem_retainedOf, mem_candidatesOf]
  refine ⟨by simpa [bitsOf] using hx, IsTreeBall.of_mem_ball X htree
    (X.mem_ball.mpr ⟨w, hlen.le, hw⟩) ?_⟩
  unfold seedRadius messageRadius
  rcases Nat.eq_zero_or_pos ℓ' with h | h
  · subst h; simp
  · have h8 : ℓ' ^ 2 ≤ ℓ' ^ 8 := Nat.pow_le_pow_right h (by norm_num)
    nlinarith

/-- `seeds thm::sparse`, deterministic assembly on a half-edge multigraph of minimum degree three:
the first test, distinct types, candidates in every branch at distance `R` around every centre of
a tree ball of radius `4R`, and at most `U*` centres without such a tree ball give acceptance for
every naming injective on the seeds (`Q` lies inside the non-tree centres). -/
theorem acceptsWithOf_of_good (hdeg : ∀ v, 3 ≤ X.degree v) (d : V → ℕ) (n ℓ' : ℕ)
    (nm : V → ℕ) (hnm : Set.InjOn nm (X.seedsOf d ℓ')) (h1 : X.FirstTestOf d n ℓ')
    (h2 : TypesDistinct X (markOf d) (seedRadius ℓ') (3 * seedRadius ℓ'))
    (h3 : ReachBits X (bitsOf (leafThreshold ℓ') d) (messageRadius ℓ'))
    (h4 : X.badCount (4 * messageRadius ℓ') ≤ ambiguityCap ℓ') :
    X.AcceptsWithOf d n ℓ' nm := by
  classical
  refine ⟨h1, le_trans (card_le_card fun v hv => ?_) h4⟩
  rw [mem_filter]
  exact ⟨mem_univ v, fun htree => hL.not_mem_ambiguous_of_good X hdeg d ℓ' nm hnm h2 h3 htree hv⟩

end LocateSteps

end GraphLinear.Seeds
