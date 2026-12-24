import GraphLinear.HEGraph.Transport

/-!
# On tree balls the unfolding code decides marked ball isomorphism

In a tree ball every vertex is the end of a nonbacktracking walk from the centre of length at most
the radius, unique among the nonbacktracking walks inside the ball, and every induced arc is the
last arc of the walk to one of its ends. Transporting these walks along matchings of continuations
with equal codes embeds one marked ball into the other and carries induced arcs to induced arcs.
Embeddings in both directions give equal numbers of vertices and of induced arcs, hence a marked
ball isomorphism. With `MarkedBallIso.rootCode_eq` this proves `rootCode_eq_iff`
(`kernel def::seeds`, the type of a candidate).
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H)

/-- A walk determines its end. -/
theorem WalkFromTo.end_unique {y x₁ x₂ : V} {w : List H} (h₁ : X.WalkFromTo y w x₁)
    (h₂ : X.WalkFromTo y w x₂) : x₁ = x₂ := by
  induction w generalizing y with
  | nil => exact h₁.symm.trans h₂
  | cons a w ih => exact ih h₁.2 h₂.2

variable [DecidableEq V] [Fintype H]

/-- In a tree ball an induced arc is determined by its two ends: there are no loops and no
parallel edges. -/
theorem IsTreeBall.arc_unique {v : V} {a : ℕ} (hv : X.IsTreeBall v a) {h₁ h₂ : H}
    (hh₁ : h₁ ∈ X.ballArcs v a) (hh₂ : h₂ ∈ X.ballArcs v a) (hvtx : X.vtx h₁ = X.vtx h₂)
    (hhead : X.head h₁ = X.head h₂) : h₁ = h₂ := by
  have h := hv.walk_unique X (y := X.vtx h₁) (x := X.head h₁) (w := [h₁]) (w' := [h₂])
    ⟨rfl, rfl⟩ ⟨hvtx.symm, hhead.symm⟩ (List.isChain_singleton _) (List.isChain_singleton _)
    (by simpa using X.mem_ballArcs.mp hh₁) (by simpa using X.mem_ballArcs.mp hh₂)
  simpa using h

variable [DecidableEq H]

/-- Equal codes of tree balls give an embedding of the marked balls: an injection of the ball
vertices into the other ball that sends the centre to the centre, keeps the marks and carries the
ends of every induced arc to the ends of an induced arc. -/
theorem exists_ballEmbedding (mark : V → Bool) {v w : V} {a : ℕ} (hv : X.IsTreeBall v a)
    (hw : X.IsTreeBall w a) (hcode : X.rootCode mark a v = X.rootCode mark a w) :
    ∃ φ : V → V, Set.MapsTo φ (X.ball v a) (X.ball w a) ∧ Set.InjOn φ (X.ball v a) ∧
      φ v = w ∧ (∀ x ∈ X.ball v a, mark (φ x) = mark x) ∧
      ∀ h ∈ X.ballArcs v a, ∃ k ∈ X.ballArcs w a, X.vtx k = φ (X.vtx h) ∧
        X.head k = φ (X.head h) := by
  have hmark := X.mark_eq_of_rootCode_eq mark hcode
  cases a with
  | zero =>
    have hb : ∀ u : V, X.ball u 0 = {u} := fun _ => rfl
    refine ⟨fun _ => w, fun x _ => X.mem_ball_self w 0, fun x hx y hy _ => ?_, rfl,
      fun x hx => ?_, fun h hh => ?_⟩
    · rw [hb, coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
    · rw [hb, mem_singleton] at hx
      rw [hx, hmark]
    · rw [mem_ballArcs, hb, mem_singleton, mem_singleton] at hh
      have h1 := hv.walk_unique X (w := [h]) (w' := []) ⟨hh.1, hh.2⟩ rfl
        (List.isChain_singleton _) List.isChain_nil
        (by simpa [hb] using hh) (by simp)
      exact absurd h1 (List.cons_ne_nil _ _)
  | succ d =>
    obtain ⟨β, hβ⟩ := X.exists_isCodeMatching mark
    obtain ⟨β₀, hβ₀m, hβ₀i, hβ₀c⟩ :=
      Finset.exists_injOn_of_map_val_eq ((X.rootCode_succ_eq_iff mark).mp hcode).2
    have hβ₀ : ∀ k, X.vtx k = v →
        X.vtx (β₀ k) = w ∧ X.arcCode mark d (β₀ k) = X.arcCode mark d k := fun k hk => by
      have hk' : k ∈ univ.filter fun h => X.vtx h = v := by simpa using hk
      exact ⟨by simpa using hβ₀m hk', hβ₀c k hk'⟩
    have hinj₀ : ∀ k₁ k₂, X.vtx k₁ = v → X.vtx k₂ = v → β₀ k₁ = β₀ k₂ → k₁ = k₂ :=
      fun k₁ k₂ h₁ h₂ heq => hβ₀i (by simpa using h₁) (by simpa using h₂) heq
    have hP : ∀ x, ∃ p : List H, x ∈ X.ball v (d + 1) →
        X.IsNonbacktracking p ∧ X.WalkFromTo v p x ∧ p.length ≤ d + 1 := fun x => by
      by_cases hx : x ∈ X.ball v (d + 1)
      · obtain ⟨p, h1, h2, h3⟩ := X.mem_ball_iff_nonbacktracking.mp hx
        exact ⟨p, fun _ => ⟨h2, h3, h1⟩⟩
      · exact ⟨[], fun h => absurd h hx⟩
    choose P hP using hP
    have hE : ∀ x, ∃ y, x ∈ X.ball v (d + 1) →
        X.WalkFromTo w (rootTransport β₀ β d (P x)) y ∧
          X.IsNonbacktracking (rootTransport β₀ β d (P x)) ∧ mark y = mark x := fun x => by
      by_cases hx : x ∈ X.ball v (d + 1)
      · obtain ⟨hnb, hwk, hlen⟩ := hP x hx
        obtain ⟨y, h1, h2, h3⟩ := hβ.rootTransport_spec hβ₀ hmark.symm hwk hnb hlen
        exact ⟨y, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨w, fun h => absurd h hx⟩
    choose E hE using hE
    have hin : ∀ {u : V} {p : List H} {x : V}, X.WalkFromTo u p x → p.length ≤ d + 1 →
        ∀ k ∈ p, X.vtx k ∈ X.ball u (d + 1) ∧ X.head k ∈ X.ball u (d + 1) :=
      fun hp hl k hk => X.mem_ball_of_mem_walk hp hl hk
    have hmaps : Set.MapsTo E (X.ball v (d + 1)) (X.ball w (d + 1)) := fun x hx =>
      X.mem_ball.mpr ⟨_, by rw [length_rootTransport]; exact (hP x hx).2.2, (hE x hx).1⟩
    refine ⟨E, hmaps, fun x hx y hy hxy => ?_, ?_, fun x hx => (hE x hx).2.2, ?_⟩
    · have hlx : (rootTransport β₀ β d (P x)).length ≤ d + 1 := by
        rw [length_rootTransport]
        exact (hP x hx).2.2
      have hly : (rootTransport β₀ β d (P y)).length ≤ d + 1 := by
        rw [length_rootTransport]
        exact (hP y hy).2.2
      have hEy := (hE y hy).1
      rw [← hxy] at hEy
      have hT := hw.walk_unique X (hE x hx).1 hEy (hE x hx).2.1 (hE y hy).2.1
        (hin (hE x hx).1 hlx) (hin hEy hly)
      have hPxy := hβ.rootTransport_injective hβ₀ hinj₀ (hP x hx).2.1 (hP y hy).2.1
        (hP x hx).1 (hP y hy).1 (hP x hx).2.2 hT
      have hPy := (hP y hy).2.1
      rw [← hPxy] at hPy
      exact WalkFromTo.end_unique X (hP x hx).2.1 hPy
    · have hv' := X.mem_ball_self v (d + 1)
      have hPv : P v = [] := hv.walk_unique X (hP v hv').2.1 (rfl : X.WalkFromTo v [] v)
        (hP v hv').1 List.isChain_nil (hin (hP v hv').2.1 (hP v hv').2.2) (by simp)
      have h1 := (hE v hv').1
      rw [hPv] at h1
      exact h1.symm
    · have hout : ∀ g ∈ X.ballArcs v (d + 1), P (X.head g) = P (X.vtx g) ++ [g] →
          ∃ k ∈ X.ballArcs w (d + 1), X.vtx k = E (X.vtx g) ∧ X.head k = E (X.head g) := by
        intro g hg hPg
        obtain ⟨hg1, hg2⟩ := X.mem_ballArcs.mp hg
        obtain ⟨k, hk⟩ := rootTransport_append_singleton β₀ β d (P (X.vtx g)) g
        have h1 := (hE _ hg2).1
        rw [hPg, hk, X.walkFromTo_concat] at h1
        have h2 := WalkFromTo.end_unique X h1.1 (hE _ hg1).1
        refine ⟨k, X.mem_ballArcs.mpr ⟨?_, ?_⟩, h2, h1.2⟩
        · rw [h2]
          exact hmaps hg1
        · rw [h1.2]
          exact hmaps hg2
      intro h hh
      obtain ⟨hh1, hh2⟩ := X.mem_ballArcs.mp hh
      obtain ⟨hnb1, hw1, hl1⟩ := hP _ hh1
      by_cases hl : (P (X.vtx h)).getLast? = some (X.opp h)
      · obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp hl
        rw [hr] at hnb1 hw1 hl1
        have hw1' := X.walkFromTo_concat.mp hw1
        have hlr : r.length ≤ d + 1 := by
          simp only [List.length_append, List.length_singleton] at hl1
          omega
        have hr' : r = P (X.head h) := hv.walk_unique X hw1'.1 (hP _ hh2).2.1
          (List.IsChain.left_of_append hnb1) (hP _ hh2).1 (hin hw1'.1 hlr)
          (hin (hP _ hh2).2.1 (hP _ hh2).2.2)
        obtain ⟨k, hk, hk1, hk2⟩ := hout (X.opp h) (X.opp_mem_ballArcs hh)
          (by rw [head_opp, hr, hr']; rfl)
        refine ⟨X.opp k, X.opp_mem_ballArcs hk, ?_, ?_⟩
        · change X.head k = _
          rw [hk2, head_opp]
        · rw [head_opp, hk1]
          rfl
      · have hnb : X.IsNonbacktracking (P (X.vtx h) ++ [h]) := by
          refine List.IsChain.append hnb1 (List.isChain_singleton _) fun p hp q hq => ?_
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hq
          subst hq
          intro heq
          exact hl (by rw [hp, heq, X.opp_opp])
        have hwk : X.WalkFromTo v (P (X.vtx h) ++ [h]) (X.head h) :=
          X.walkFromTo_concat.mpr ⟨hw1, rfl⟩
        have heq : P (X.vtx h) ++ [h] = P (X.head h) := by
          refine hv.walk_unique X hwk (hP _ hh2).2.1 hnb (hP _ hh2).1 (fun k hk => ?_)
            (hin (hP _ hh2).2.1 (hP _ hh2).2.2)
          rcases List.mem_append.mp hk with hk | hk
          · exact hin hw1 hl1 k hk
          · rw [List.mem_singleton.mp hk]
            exact ⟨hh1, hh2⟩
        exact hout h hh heq.symm

/-- On tree balls the unfolding code decides marked ball isomorphism. -/
theorem rootCode_eq_iff (mark : V → Bool) {v w : V} {a : ℕ} (hv : X.IsTreeBall v a)
    (hw : X.IsTreeBall w a) :
    X.rootCode mark a v = X.rootCode mark a w ↔ X.MarkedBallIso mark v w a := by
  refine ⟨fun hcode => ?_, fun hiso => (MarkedBallIso.rootCode_eq X hiso).symm⟩
  obtain ⟨φ, hφm, hφi, hφv, hφmark, hφadj⟩ := X.exists_ballEmbedding mark hv hw hcode
  obtain ⟨φ', hφ'm, hφ'i, -, -, hφ'adj⟩ := X.exists_ballEmbedding mark hw hv hcode.symm
  have hbij : Set.BijOn φ (X.ball v a) (X.ball w a) :=
    ⟨hφm, hφi, surjOn_of_injOn_of_card_le φ hφm hφi (card_le_card_of_injOn φ' hφ'm hφ'i)⟩
  have hψex : ∀ h, ∃ k, h ∈ X.ballArcs v a →
      k ∈ X.ballArcs w a ∧ X.vtx k = φ (X.vtx h) ∧ X.head k = φ (X.head h) := fun h => by
    by_cases hh : h ∈ X.ballArcs v a
    · obtain ⟨k, hk⟩ := hφadj h hh
      exact ⟨k, fun _ => hk⟩
    · exact ⟨h, fun h' => absurd h' hh⟩
  have hψex' : ∀ k, ∃ h, k ∈ X.ballArcs w a →
      h ∈ X.ballArcs v a ∧ X.vtx h = φ' (X.vtx k) ∧ X.head h = φ' (X.head k) := fun k => by
    by_cases hk : k ∈ X.ballArcs w a
    · obtain ⟨h, hh⟩ := hφ'adj k hk
      exact ⟨h, fun _ => hh⟩
    · exact ⟨k, fun k' => absurd k' hk⟩
  choose ψ hψ using hψex
  choose ψ' hψ' using hψex'
  have hψm : Set.MapsTo ψ (X.ballArcs v a) (X.ballArcs w a) := fun h hh => (hψ h hh).1
  have hψi : Set.InjOn ψ (X.ballArcs v a) := fun h₁ hh₁ h₂ hh₂ heq => by
    obtain ⟨-, a1, b1⟩ := hψ h₁ hh₁
    obtain ⟨-, a2, b2⟩ := hψ h₂ hh₂
    obtain ⟨hv₁, hh₁'⟩ := X.mem_ballArcs.mp hh₁
    obtain ⟨hv₂, hh₂'⟩ := X.mem_ballArcs.mp hh₂
    refine hv.arc_unique X hh₁ hh₂ (hφi hv₁ hv₂ ?_) (hφi hh₁' hh₂' ?_)
    · rw [← a1, ← a2, heq]
    · rw [← b1, ← b2, heq]
  have hψ'm : Set.MapsTo ψ' (X.ballArcs w a) (X.ballArcs v a) := fun k hk => (hψ' k hk).1
  have hψ'i : Set.InjOn ψ' (X.ballArcs w a) := fun k₁ hk₁ k₂ hk₂ heq => by
    obtain ⟨-, a1, b1⟩ := hψ' k₁ hk₁
    obtain ⟨-, a2, b2⟩ := hψ' k₂ hk₂
    obtain ⟨hv₁, hh₁'⟩ := X.mem_ballArcs.mp hk₁
    obtain ⟨hv₂, hh₂'⟩ := X.mem_ballArcs.mp hk₂
    refine hw.arc_unique X hk₁ hk₂ (hφ'i hv₁ hv₂ ?_) (hφ'i hh₁' hh₂' ?_)
    · rw [← a1, ← a2, heq]
    · rw [← b1, ← b2, heq]
  refine ⟨φ, ψ, hbij, ⟨hψm, hψi, surjOn_of_injOn_of_card_le ψ hψm hψi
    (card_le_card_of_injOn ψ' hψ'm hψ'i)⟩, hφv, hφmark, fun h hh => ⟨(hψ h hh).2.1, ?_⟩⟩
  obtain ⟨hk, hk1, hk2⟩ := hψ h hh
  obtain ⟨hk', hk1', hk2'⟩ := hψ (X.opp h) (X.opp_mem_ballArcs hh)
  refine hw.arc_unique X hk' (X.opp_mem_ballArcs hk) ?_ ?_
  · rw [hk1']
    exact hk2.symm
  · rw [hk2', head_opp, head_opp, hk1]

end GraphLinear.HEGraph
