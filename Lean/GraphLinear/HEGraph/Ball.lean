import GraphLinear.HEGraph.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Logic.Encodable.Basic

/-!
# Balls and tree balls in half-edge multigraphs

The ball of radius `a` at `v` is computed by rounds of breadth-first search; its vertices are the
ends of the walks of length at most `a` from `v`. The ball is read as the induced sub-multigraph,
boundary edges included (`kernel def::seeds`). A tree ball has no cycle with all its vertices in
the ball, so in particular no loop and no pair of parallel edges. Marked rooted balls are compared
by isomorphisms of their vertices and induced arcs, and by the codes of their marked unfoldings.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The ball of radius `a` at `v`, by rounds of breadth-first search: the centre, then the heads of
the arcs leaving the previous ball. Its vertices are the ends of the walks of length at most `a`
from `v` (`mem_ball`). -/
def ball (v : V) : ℕ → Finset V
  | 0 => {v}
  | a + 1 => ball v a ∪ (univ.filter fun h => X.vtx h ∈ ball v a).image X.head

omit [DecidableEq H] in
/-- The ball consists of the ends of the walks of length at most its radius. -/
theorem mem_ball {v x : V} {a : ℕ} :
    x ∈ X.ball v a ↔ ∃ w : List H, w.length ≤ a ∧ X.WalkFromTo v w x := by
  induction a generalizing x with
  | zero =>
    simp only [ball, mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨[], rfl, h.symm⟩, fun ⟨w, hw, h⟩ => (hw ▸ h).symm⟩
  | succ a ih =>
    simp only [ball, mem_union, mem_image, mem_filter, mem_univ, true_and, ih]
    constructor
    · rintro (⟨w, hw, h⟩ | ⟨h, ⟨w, hw, hwh⟩, rfl⟩)
      · exact ⟨w, by omega, h⟩
      · exact ⟨w ++ [h], by simp; omega, (X.walkFromTo_concat).mpr ⟨hwh, rfl⟩⟩
    · rintro ⟨w, hw, h⟩
      rcases w.eq_nil_or_concat with rfl | ⟨w', b, rfl⟩
      · exact Or.inl ⟨[], Nat.zero_le _, h⟩
      · rw [List.concat_eq_append, X.walkFromTo_concat] at h
        simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw
        exact Or.inr ⟨b, ⟨w', by omega, h.1⟩, h.2⟩

omit [DecidableEq H] in
/-- The centre lies in its ball. -/
theorem mem_ball_self (v : V) (a : ℕ) : v ∈ X.ball v a :=
  X.mem_ball.mpr ⟨[], Nat.zero_le a, rfl⟩

omit [DecidableEq H] in
/-- Balls grow with the radius. -/
theorem ball_mono (v : V) {a b : ℕ} (hab : a ≤ b) : X.ball v a ⊆ X.ball v b := fun x hx => by
  obtain ⟨w, hw, h⟩ := X.mem_ball.mp hx
  exact X.mem_ball.mpr ⟨w, hw.trans hab, h⟩

omit [DecidableEq H] in
/-- Balls are symmetric: `x` is within distance `a` of `v` exactly when `v` is within distance `a`
of `x`. -/
theorem mem_ball_comm {v x : V} {a : ℕ} : x ∈ X.ball v a ↔ v ∈ X.ball x a := by
  have key : ∀ {v x : V}, x ∈ X.ball v a → v ∈ X.ball x a := fun hx => by
    obtain ⟨w, hw, h⟩ := X.mem_ball.mp hx
    exact X.mem_ball.mpr ⟨w.reverse.map X.opp, by simpa using hw, h.reverse⟩
  exact ⟨key, key⟩

omit [DecidableEq H] in
/-- The triangle inequality for balls. -/
theorem mem_ball_trans {v y x : V} {a b : ℕ} (hy : y ∈ X.ball v a) (hx : x ∈ X.ball y b) :
    x ∈ X.ball v (a + b) := by
  obtain ⟨w₁, hw₁, h₁⟩ := X.mem_ball.mp hy
  obtain ⟨w₂, hw₂, h₂⟩ := X.mem_ball.mp hx
  exact X.mem_ball.mpr ⟨w₁ ++ w₂, by simp; omega, X.walkFromTo_append.mpr ⟨y, h₁, h₂⟩⟩

omit [DecidableEq H] in
/-- A ball around a point of a ball lies in the ball of the summed radius. -/
theorem ball_subset_ball {v y : V} {a b : ℕ} (hy : y ∈ X.ball v a) :
    X.ball y b ⊆ X.ball v (a + b) := fun _ hx => X.mem_ball_trans hy hx

/-- The arcs of the sub-multigraph induced by the ball: both ends in the ball (edges between
boundary vertices included). -/
def ballArcs (v : V) (a : ℕ) : Finset H :=
  univ.filter fun h => X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a

omit [DecidableEq H] in
@[simp] theorem mem_ballArcs {v : V} {a : ℕ} {h : H} :
    h ∈ X.ballArcs v a ↔ X.vtx h ∈ X.ball v a ∧ X.head h ∈ X.ball v a := by
  simp [ballArcs]

omit [DecidableEq H] in
/-- The induced arcs are closed under reversal. -/
theorem opp_mem_ballArcs {v : V} {a : ℕ} {h : H} (hh : h ∈ X.ballArcs v a) :
    X.opp h ∈ X.ballArcs v a := by
  rw [mem_ballArcs] at hh ⊢
  exact ⟨hh.2, by rw [head_opp]; exact hh.1⟩

/-- The distance from `v` to `x`: the least length of a walk (zero if there is none). -/
noncomputable def dist (v x : V) : ℕ := sInf {k | ∃ w : List H, w.length = k ∧ X.WalkFromTo v w x}

omit [DecidableEq H] in
/-- The ball consists of the vertices reachable from its centre at distance at most its radius. -/
theorem mem_ball_iff_dist {v x : V} {a : ℕ} :
    x ∈ X.ball v a ↔ (∃ w : List H, X.WalkFromTo v w x) ∧ X.dist v x ≤ a := by
  rw [mem_ball]
  constructor
  · rintro ⟨w, hw, h⟩
    have hmem : w.length ∈ {k | ∃ w : List H, w.length = k ∧ X.WalkFromTo v w x} := ⟨w, rfl, h⟩
    exact ⟨⟨w, h⟩, (Nat.sInf_le hmem).trans hw⟩
  · rintro ⟨⟨w, h⟩, hd⟩
    have hne : {k | ∃ w : List H, w.length = k ∧ X.WalkFromTo v w x}.Nonempty :=
      ⟨w.length, w, rfl, h⟩
    obtain ⟨w', hw', h'⟩ := Nat.sInf_mem hne
    exact ⟨w', hw'.trans_le hd, h'⟩

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Deleting a backtracking pair of arcs from a walk gives a walk between the same ends. -/
theorem walkFromTo_of_backtrack {v x : V} {l₁ l₂ : List H} {a : H}
    (hw : X.WalkFromTo v (l₁ ++ a :: X.opp a :: l₂) x) : X.WalkFromTo v (l₁ ++ l₂) x := by
  obtain ⟨y, h1, h2⟩ := X.walkFromTo_append.mp hw
  simp only [walkFromTo_cons, head_opp] at h2
  exact X.walkFromTo_append.mpr ⟨y, h1, h2.1 ▸ h2.2.2⟩

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Every walk can be shortened to a nonbacktracking walk between the same ends. -/
theorem exists_nonbacktracking_of_walkFromTo {v x : V} {w : List H}
    (hw : X.WalkFromTo v w x) :
    ∃ w' : List H, w'.length ≤ w.length ∧ X.IsNonbacktracking w' ∧ X.WalkFromTo v w' x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hnb : X.IsNonbacktracking w
    · exact ⟨w, hn.le, hnb, hw⟩
    · unfold IsNonbacktracking at hnb
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hnb
      push Not at hnb
      obtain ⟨a, b, l₁, l₂, rfl, hab⟩ := hnb
      subst hab
      have hw' := X.walkFromTo_of_backtrack hw
      have hlen : (l₁ ++ l₂).length < n := by
        rw [← hn]
        simp
      obtain ⟨w', hw'len, hw'nb, hw'w⟩ := ih _ hlen hw' rfl
      exact ⟨w', hw'len.trans hlen.le, hw'nb, hw'w⟩

omit [DecidableEq H] in
/-- A shortest walk is nonbacktracking; hence the ball is also the set of ends of nonbacktracking
walks of length at most its radius. -/
theorem mem_ball_iff_nonbacktracking {v x : V} {a : ℕ} :
    x ∈ X.ball v a ↔
      ∃ w : List H, w.length ≤ a ∧ X.IsNonbacktracking w ∧ X.WalkFromTo v w x := by
  rw [mem_ball]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨w', hlen, hnb, h'⟩ := X.exists_nonbacktracking_of_walkFromTo h
    exact ⟨w', hlen.trans hw, hnb, h'⟩
  · rintro ⟨w, hw, -, h⟩
    exact ⟨w, hw, h⟩

/-- A tree ball: no cycle has all its vertices in the ball. Equivalently the sub-multigraph
induced by the ball (boundary edges included) is a tree; in particular it has no loop and no pair
of parallel edges. -/
def IsTreeBall (v : V) (a : ℕ) : Prop :=
  ∀ c, X.IsCycle c → ¬ ∀ h ∈ c, X.vtx h ∈ X.ball v a

omit [DecidableEq H] in
/-- Tree balls are monotone in the radius. -/
theorem IsTreeBall.mono {v : V} {a b : ℕ} (h : X.IsTreeBall v b) (hab : a ≤ b) :
    X.IsTreeBall v a :=
  fun c hc hin => h c hc fun x hx => X.ball_mono v hab (hin x hx)

/-- A rooted isomorphism of the marked radius-`a` balls at `v` and `w`: bijections of the ball
vertices and of the induced arcs that send `v` to `w`, commute with `vtx` and `opp`, and keep the
marks. -/
def MarkedBallIso (mark : V → Bool) (v w : V) (a : ℕ) : Prop :=
  ∃ (φ : V → V) (ψ : H → H),
    Set.BijOn φ (X.ball v a : Set V) (X.ball w a : Set V) ∧
    Set.BijOn ψ (X.ballArcs v a : Set H) (X.ballArcs w a : Set H) ∧ φ v = w ∧
    (∀ x ∈ X.ball v a, mark (φ x) = mark x) ∧
    ∀ h ∈ X.ballArcs v a, X.vtx (ψ h) = φ (X.vtx h) ∧ ψ (X.opp h) = X.opp (ψ h)

/-- A bijection between two subsets of one type has an inverse bijection. -/
theorem _root_.Set.BijOn.exists_invOn_self {α : Type*} {f : α → α} {s t : Set α}
    (hf : Set.BijOn f s t) : ∃ g, Set.InvOn g f s t ∧ Set.BijOn g t s := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨id, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  · exact ⟨Function.invFunOn f s, hf.invOn_invFunOn, hf.symm hf.invOn_invFunOn.symm⟩

omit [DecidableEq H] in
/-- Marked ball isomorphism is an equivalence relation on centres, for each radius. -/
theorem markedBallIso_equivalence (mark : V → Bool) (a : ℕ) :
    Equivalence fun v w => X.MarkedBallIso mark v w a := by
  refine ⟨fun v => ⟨id, id, Set.bijOn_id _, Set.bijOn_id _, rfl, fun _ _ => rfl,
    fun _ _ => ⟨rfl, rfl⟩⟩, fun {v w} ⟨φ, ψ, hφ, hψ, hv, hm, hc⟩ => ?_,
    fun {u v w} ⟨φ, ψ, hφ, hψ, hv, hm, hc⟩ ⟨φ', ψ', hφ', hψ', hv', hm', hc'⟩ => ?_⟩
  · obtain ⟨φ', hinv, hbij⟩ := hφ.exists_invOn_self
    obtain ⟨ψ', hinv', hbij'⟩ := hψ.exists_invOn_self
    refine ⟨φ', ψ', hbij, hbij', ?_, fun y hy => ?_, fun k hk => ?_⟩
    · rw [← hv]
      exact hinv.1 (X.mem_ball_self v a)
    · conv_rhs => rw [← hinv.2 (mem_coe.mpr hy)]
      exact (hm _ (hbij.mapsTo (mem_coe.mpr hy))).symm
    · have hh : ψ' k ∈ X.ballArcs v a := hbij'.mapsTo (mem_coe.mpr hk)
      have hk' : ψ (ψ' k) = k := hinv'.2 (mem_coe.mpr hk)
      have h1 := hc _ hh
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [← hk', h1.1]
        exact (hinv.1 (mem_coe.mpr ((X.mem_ballArcs).mp hh).1)).symm
      · conv_lhs => rw [← hk', ← h1.2]
        exact hinv'.1 (mem_coe.mpr (X.opp_mem_ballArcs hh))
  · refine ⟨φ' ∘ φ, ψ' ∘ ψ, hφ'.comp hφ, hψ'.comp hψ, by simp [hv, hv'], fun x hx => ?_,
      fun h hh => ?_⟩
    · rw [Function.comp_apply, hm' _ (hφ.mapsTo hx), hm x hx]
    · have h1 := hc h hh
      have h2 := hc' _ (hψ.mapsTo hh)
      exact ⟨by rw [Function.comp_apply, h2.1, h1.1]; rfl,
        by rw [Function.comp_apply, Function.comp_apply, h1.2, h2.2]⟩

omit [DecidableEq H] in
/-- The half-edges at the vertices of a set `S` number at most `|S| Δ`. -/
theorem card_filter_vtx_mem_le [Fintype V] (S : Finset V) :
    #(univ.filter fun h => X.vtx h ∈ S) ≤ #S * X.maxDegree := by
  rw [card_eq_sum_card_fiberwise (f := X.vtx) (s := univ.filter fun h => X.vtx h ∈ S) (t := S)
    (fun h hh => (mem_filter.mp hh).2)]
  refine (sum_le_sum fun y _ => ?_).trans (by rw [sum_const, smul_eq_mul])
  refine (card_le_card fun h hh => ?_).trans (X.degree_le_maxDegree y)
  simp only [mem_filter, mem_univ, true_and] at hh ⊢
  exact hh.2

omit [DecidableEq H] in
/-- A ball of radius `a` has at most `(1 + Δ)^a` vertices. -/
theorem card_ball_le [Fintype V] (v : V) (a : ℕ) : #(X.ball v a) ≤ (1 + X.maxDegree) ^ a := by
  induction a with
  | zero => simp [ball]
  | succ a ih =>
    have h1 : #((univ.filter fun h => X.vtx h ∈ X.ball v a).image X.head) ≤
        #(X.ball v a) * X.maxDegree :=
      card_image_le.trans (X.card_filter_vtx_mem_le _)
    calc #(X.ball v (a + 1))
        ≤ #(X.ball v a) + #((univ.filter fun h => X.vtx h ∈ X.ball v a).image X.head) :=
          card_union_le _ _
      _ ≤ #(X.ball v a) * (1 + X.maxDegree) := by rw [mul_add, mul_one]; omega
      _ ≤ (1 + X.maxDegree) ^ a * (1 + X.maxDegree) := Nat.mul_le_mul_right _ ih
      _ = (1 + X.maxDegree) ^ (a + 1) := (pow_succ _ _).symm

omit [DecidableEq H] in
/-- The induced arcs of a ball number at most `|ball| Δ` (the cost of scanning a ball). -/
theorem card_ballArcs_le [Fintype V] (v : V) (a : ℕ) :
    #(X.ballArcs v a) ≤ #(X.ball v a) * X.maxDegree :=
  (card_le_card fun h hh => mem_filter.mpr ⟨mem_univ h, ((X.mem_ballArcs).mp hh).1⟩).trans
    (X.card_filter_vtx_mem_le _)

/-! ### Invariance under isomorphisms -/

section Iso

variable {X} {W K : Type*} [DecidableEq W] [Fintype K] {Y : HEGraph W K} (φ : X.Iso Y)
include φ

omit [DecidableEq H] in
/-- Isomorphisms carry balls to balls. -/
theorem Iso.mem_ball {v x : V} {a : ℕ} : φ.vmap x ∈ Y.ball (φ.vmap v) a ↔ x ∈ X.ball v a := by
  rw [HEGraph.mem_ball, HEGraph.mem_ball]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w.map φ.hmap.symm, by simpa using hw, ?_⟩
    rw [← φ.walkFromTo_map_iff, List.map_map]
    simpa [Function.comp_def] using h
  · rintro ⟨w, hw, h⟩
    exact ⟨w.map φ.hmap, by simpa using hw, φ.walkFromTo_map_iff.mpr h⟩

omit [DecidableEq H] in
/-- Isomorphisms carry induced arcs to induced arcs. -/
theorem Iso.mem_ballArcs {v : V} {a : ℕ} {h : H} :
    φ.hmap h ∈ Y.ballArcs (φ.vmap v) a ↔ h ∈ X.ballArcs v a := by
  rw [HEGraph.mem_ballArcs, HEGraph.mem_ballArcs, φ.vtx_hmap, φ.head_hmap, φ.mem_ball,
    φ.mem_ball]

omit [DecidableEq H] in
/-- Isomorphisms preserve tree balls. -/
theorem Iso.isTreeBall_iff {v : V} {a : ℕ} : Y.IsTreeBall (φ.vmap v) a ↔ X.IsTreeBall v a := by
  constructor
  · intro hY c hc hin
    refine hY (c.map φ.hmap) (φ.isCycle_map_iff.mpr hc) fun k hk => ?_
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hk
    rw [φ.vtx_hmap, φ.mem_ball]
    exact hin h hh
  · intro hX c hc hin
    refine hX (c.map φ.hmap.symm) ?_ fun h hh => ?_
    · rw [← φ.isCycle_map_iff, List.map_map]
      simpa [Function.comp_def] using hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
      rw [← φ.mem_ball, ← φ.vtx_hmap, Equiv.apply_symm_apply]
      exact hin k hk

omit [DecidableEq H] in
/-- An isomorphism restricts to a bijection of balls. -/
theorem Iso.bijOn_ball (v : V) (a : ℕ) :
    Set.BijOn φ.vmap (X.ball v a : Set V) (Y.ball (φ.vmap v) a : Set W) :=
  φ.vmap.bijOn' (fun _ hx => φ.mem_ball.mpr hx)
    (fun y hy => by rw [mem_coe, ← φ.mem_ball, Equiv.apply_symm_apply]; exact hy)

omit [DecidableEq H] in
/-- An isomorphism restricts to a bijection of induced arcs. -/
theorem Iso.bijOn_ballArcs (v : V) (a : ℕ) :
    Set.BijOn φ.hmap (X.ballArcs v a : Set H) (Y.ballArcs (φ.vmap v) a : Set K) :=
  φ.hmap.bijOn' (fun _ hx => φ.mem_ballArcs.mpr hx)
    (fun y hy => by rw [mem_coe, ← φ.mem_ballArcs, Equiv.apply_symm_apply]; exact hy)

omit [DecidableEq H] in
/-- Isomorphisms carry marked ball isomorphisms to marked ball isomorphisms. -/
theorem MarkedBallIso.of_iso {mark : V → Bool} {mark' : W → Bool}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) {v w : V} {a : ℕ}
    (h : X.MarkedBallIso mark v w a) : Y.MarkedBallIso mark' (φ.vmap v) (φ.vmap w) a := by
  obtain ⟨α, β, hα, hβ, hv, hm, hc⟩ := h
  have hsv : Set.BijOn φ.vmap.symm (Y.ball (φ.vmap v) a : Set W) (X.ball v a : Set V) :=
    (φ.bijOn_ball v a).symm ⟨fun x _ => φ.vmap.apply_symm_apply x,
      fun y _ => φ.vmap.symm_apply_apply y⟩
  have hsh : Set.BijOn φ.hmap.symm (Y.ballArcs (φ.vmap v) a : Set K) (X.ballArcs v a : Set H) :=
    (φ.bijOn_ballArcs v a).symm ⟨fun x _ => φ.hmap.apply_symm_apply x,
      fun y _ => φ.hmap.symm_apply_apply y⟩
  refine ⟨φ.vmap ∘ α ∘ φ.vmap.symm, φ.hmap ∘ β ∘ φ.hmap.symm,
    hv ▸ (φ.bijOn_ball w a).comp (hα.comp hsv), hv ▸ (φ.bijOn_ballArcs w a).comp (hβ.comp hsh),
    by simp [hv], fun y hy => ?_, fun k hk => ?_⟩
  · have hy' := hsv.mapsTo (mem_coe.mpr hy)
    simp only [Function.comp_apply, hmark, hm _ hy']
    conv_rhs => rw [← φ.vmap.apply_symm_apply y]
    rw [hmark]
  · have hk' : φ.hmap.symm k ∈ X.ballArcs v a := hsh.mapsTo (mem_coe.mpr hk)
    obtain ⟨h1, h2⟩ := hc _ hk'
    have hopp : φ.hmap.symm (Y.opp k) = X.opp (φ.hmap.symm k) := (φ.symm.opp_hmap k).symm
    have hvtx : φ.vmap.symm (Y.vtx k) = X.vtx (φ.hmap.symm k) := (φ.symm.vtx_hmap k).symm
    simp only [Function.comp_apply]
    rw [φ.vtx_hmap, h1, hvtx, hopp, h2, φ.opp_hmap]
    exact ⟨rfl, rfl⟩

omit [DecidableEq H] in
/-- Isomorphisms preserve marked ball isomorphism when they preserve the marks. -/
theorem Iso.markedBallIso_iff {mark : V → Bool} {mark' : W → Bool}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) {v w : V} {a : ℕ} :
    Y.MarkedBallIso mark' (φ.vmap v) (φ.vmap w) a ↔ X.MarkedBallIso mark v w a := by
  refine ⟨fun h => ?_, MarkedBallIso.of_iso φ hmark⟩
  have hmark' : ∀ y, mark (φ.symm.vmap y) = mark' y := fun y => by
    rw [← hmark]
    exact congrArg mark' (φ.vmap.apply_symm_apply y)
  have := MarkedBallIso.of_iso φ.symm hmark' h
  simpa [Iso.symm] using this

end Iso

end GraphLinear.HEGraph
