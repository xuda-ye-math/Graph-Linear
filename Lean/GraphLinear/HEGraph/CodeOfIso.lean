import GraphLinear.HEGraph.Codes
import GraphLinear.HEGraph.TreeBall

/-!
# Marked ball isomorphisms preserve the unfolding codes

A marked ball isomorphism of radius `a` carries the walks of length at most `a` from one centre
to the walks from the other centre, so it carries the continuations of an arc to the continuations
of its image and preserves the code of the marked unfolding of depth `a`. This direction of
`rootCode_eq_iff` needs no tree hypothesis.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The continuations of the arc `h`: the arcs leaving its head other than its reverse. -/
def nextArcs (h : H) : Finset H := univ.filter fun k => X.vtx k = X.head h ∧ k ≠ X.opp h

@[simp] theorem mem_nextArcs {h k : H} :
    k ∈ X.nextArcs h ↔ X.vtx k = X.head h ∧ k ≠ X.opp h := by
  simp [nextArcs]

/-- One step of the arc codes, through the continuations. -/
theorem arcCode_succ_eq_iff_nextArcs (mark : V → Bool) {d : ℕ} {h h' : H} :
    X.arcCode mark (d + 1) h = X.arcCode mark (d + 1) h' ↔
      mark (X.head h) = mark (X.head h') ∧
        (X.nextArcs h).val.map (X.arcCode mark d) = (X.nextArcs h').val.map (X.arcCode mark d) :=
  X.arcCode_succ_eq_iff mark

/-- Arcs with equal codes have heads with equal marks. -/
theorem mark_head_eq_of_arcCode_eq (mark : V → Bool) {d : ℕ} {h h' : H}
    (heq : X.arcCode mark d h = X.arcCode mark d h') : mark (X.head h) = mark (X.head h') := by
  cases d with
  | zero =>
    simp only [arcCode, Encodable.encode_inj, Prod.mk.injEq, and_true] at heq
    exact heq
  | succ d => exact ((X.arcCode_succ_eq_iff mark).mp heq).1

/-- Vertices with equal codes have equal marks. -/
theorem mark_eq_of_rootCode_eq (mark : V → Bool) {a : ℕ} {v w : V}
    (heq : X.rootCode mark a v = X.rootCode mark a w) : mark v = mark w := by
  cases a with
  | zero =>
    simp only [rootCode, Encodable.encode_inj, Prod.mk.injEq, and_true] at heq
    exact heq
  | succ d => exact ((X.rootCode_succ_eq_iff mark).mp heq).1

omit [DecidableEq H] in
/-- The head of an arc leaving the ball of radius `b` lies in the ball of radius `b + 1`. -/
theorem head_mem_ball_succ {u : V} {b : ℕ} {k : H} (hk : X.vtx k ∈ X.ball u b) :
    X.head k ∈ X.ball u (b + 1) :=
  X.mem_ball_trans hk (X.mem_ball.mpr ⟨[k], le_refl _, ⟨rfl, rfl⟩⟩)

/-- A marked ball isomorphism of radius `a` preserves the code of the marked unfolding of depth
`a`. -/
theorem MarkedBallIso.rootCode_eq {mark : V → Bool} {v w : V} {a : ℕ}
    (hiso : X.MarkedBallIso mark v w a) : X.rootCode mark a w = X.rootCode mark a v := by
  obtain ⟨φ, ψ, hφ, hψ, hvw, hm, hc⟩ := hiso
  have hhead : ∀ h ∈ X.ballArcs v a, X.head (ψ h) = φ (X.head h) := fun h hh => by
    have h1 := (hc _ (X.opp_mem_ballArcs hh)).1
    rw [(hc h hh).2] at h1
    exact h1
  have hwalk : ∀ (p : List H) (y x : V), X.WalkFromTo y p x →
      (∀ k ∈ p, k ∈ X.ballArcs v a) → X.WalkFromTo (φ y) (p.map ψ) (φ x) := by
    intro p
    induction p with
    | nil =>
      intro y x hp _
      rw [walkFromTo_nil] at hp
      rw [hp]
      rfl
    | cons k p ih =>
      intro y x hp hin
      have hk := hin k List.mem_cons_self
      refine ⟨by rw [(hc k hk).1, hp.1], ?_⟩
      rw [hhead k hk]
      exact ih _ _ hp.2 fun j hj => hin j (List.mem_cons_of_mem _ hj)
  have hlevel : ∀ b ≤ a, ∀ x ∈ X.ball v b, φ x ∈ X.ball w b := by
    intro b hb x hx
    obtain ⟨p, hp, hpx⟩ := X.mem_ball.mp hx
    have h1 := hwalk p v x hpx fun k hk =>
      X.mem_ballArcs.mpr (X.mem_ball_of_mem_walk hpx (hp.trans hb) hk)
    rw [hvw] at h1
    exact X.mem_ball.mpr ⟨p.map ψ, by simpa using hp, h1⟩
  have hnext : ∀ b, b + 1 ≤ a → ∀ h ∈ X.ballArcs v a, X.head h ∈ X.ball v b →
      X.nextArcs (ψ h) = (X.nextArcs h).image ψ := by
    intro b hb h hh hhb
    have hvb : X.ball v b ⊆ X.ball v a := X.ball_mono v (by omega)
    ext k'
    simp only [mem_nextArcs, mem_image]
    constructor
    · rintro ⟨hk1, hk2⟩
      have h1 : X.vtx k' ∈ X.ball w b := by
        rw [hk1, hhead h hh]
        exact hlevel b (by omega) _ hhb
      have hk' : k' ∈ X.ballArcs w a := X.mem_ballArcs.mpr
        ⟨X.ball_mono w (by omega) h1, X.ball_mono w hb (X.head_mem_ball_succ h1)⟩
      obtain ⟨k, hk, rfl⟩ := hψ.surjOn hk'
      refine ⟨k, ⟨hφ.injOn (X.mem_ballArcs.mp hk).1 (hvb hhb) ?_, fun heq => ?_⟩, rfl⟩
      · rw [← (hc k hk).1, hk1, hhead h hh]
      · subst heq
        exact hk2 (hc h hh).2
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hk : k ∈ X.ballArcs v a := X.mem_ballArcs.mpr ⟨hk1 ▸ hvb hhb,
        X.ball_mono v hb (X.head_mem_ball_succ (hk1 ▸ hhb))⟩
      refine ⟨by rw [(hc k hk).1, hk1, hhead h hh], fun heq => hk2 ?_⟩
      rw [← (hc h hh).2] at heq
      exact hψ.injOn hk (X.opp_mem_ballArcs hh) heq
  have harc : ∀ d b, b + d ≤ a → ∀ h ∈ X.ballArcs v a, X.head h ∈ X.ball v b →
      X.arcCode mark d (ψ h) = X.arcCode mark d h := by
    intro d
    induction d with
    | zero =>
      intro b hb h hh hhb
      simp only [arcCode, hhead h hh, hm _ (X.mem_ballArcs.mp hh).2]
    | succ d ih =>
      intro b hb h hh hhb
      rw [arcCode_succ_eq_iff_nextArcs, hhead h hh, hm _ (X.mem_ballArcs.mp hh).2,
        hnext b (by omega) h hh hhb, image_val_of_injOn (hψ.injOn.mono fun k hk => ?_),
        Multiset.map_map]
      · refine ⟨rfl, Multiset.map_congr rfl fun k hk => ?_⟩
        rw [Finset.mem_val, mem_nextArcs] at hk
        refine ih (b + 1) (by omega) k (X.mem_ballArcs.mpr ⟨?_, ?_⟩) ?_
        · exact hk.1 ▸ X.ball_mono v (by omega) hhb
        · exact X.ball_mono v (by omega) (X.head_mem_ball_succ (hk.1 ▸ hhb))
        · exact X.head_mem_ball_succ (hk.1 ▸ hhb)
      · rw [mem_coe, mem_nextArcs] at hk
        exact X.mem_ballArcs.mpr ⟨hk.1 ▸ X.ball_mono v (by omega) hhb,
          X.ball_mono v (by omega) (X.head_mem_ball_succ (hk.1 ▸ hhb))⟩
  cases a with
  | zero =>
    simp only [rootCode]
    rw [← hvw, hm v (X.mem_ball_self v 0)]
  | succ d =>
    have hat : ∀ u k, X.vtx k = u → k ∈ X.ballArcs u (d + 1) := fun u k hk => by
      have h0 : X.vtx k ∈ X.ball u 0 := by
        rw [hk]
        exact X.mem_ball_self u 0
      exact X.mem_ballArcs.mpr ⟨X.ball_mono u (by omega) h0,
        X.ball_mono u (by omega) (X.head_mem_ball_succ h0)⟩
    rw [rootCode_succ_eq_iff, ← hvw, hm v (X.mem_ball_self v _)]
    have hroot : (univ.filter fun k => X.vtx k = φ v) =
        (univ.filter fun k => X.vtx k = v).image ψ := by
      ext k'
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hk'
        obtain ⟨k, hk, rfl⟩ := hψ.surjOn (hat w k' (hk'.trans hvw))
        refine ⟨k, hφ.injOn (X.mem_ballArcs.mp hk).1 (X.mem_ball_self v _) ?_, rfl⟩
        rw [← (hc k hk).1, hk']
      · rintro ⟨k, hk, rfl⟩
        rw [(hc k (hat v k hk)).1, hk]
    rw [hroot, image_val_of_injOn (hψ.injOn.mono fun k hk => hat v k (by simpa using hk)),
      Multiset.map_map]
    refine ⟨rfl, Multiset.map_congr rfl fun k hk => ?_⟩
    simp only [Finset.mem_val, mem_filter, mem_univ, true_and] at hk
    have h0 : X.vtx k ∈ X.ball v 0 := by
      rw [hk]
      exact X.mem_ball_self v 0
    exact harc d 1 (by omega) k (hat v k hk) (X.head_mem_ball_succ h0)

end GraphLinear.HEGraph
