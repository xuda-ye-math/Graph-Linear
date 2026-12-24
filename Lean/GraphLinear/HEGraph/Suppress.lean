import GraphLinear.HEGraph.Basic
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Nat.Find

/-!
# Suppression of degree-two vertices

The suppression of a half-edge multigraph keeps the vertices of degree neither zero nor two and the
half-edges at them; two kept half-edges become opposite when the path through vertices of degree
two that starts with one of them ends with the other (`kernel def::core`, `pairing lem::cycles`).
The traversal from a kept half-edge always reaches a kept vertex, and the new pairing is a
fixed-point-free involution: read backwards, a suppressed path is the suppressed path of its other
end.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The vertices kept by the suppression: degree neither zero nor two. -/
def Kept (v : V) : Prop := X.degree v ≠ 0 ∧ X.degree v ≠ 2

instance : DecidablePred X.Kept := fun v => by unfold Kept; infer_instance

/-- At a vertex of degree two every half-edge has exactly one other half-edge at its vertex. -/
theorem existsUnique_other {h : H} (hd : X.degree (X.vtx h) = 2) :
    ∃! h', X.vtx h' = X.vtx h ∧ h' ≠ h := by
  have hs : #((univ.filter fun h' => X.vtx h' = X.vtx h).erase h) = 1 := by
    rw [card_erase_of_mem (by simp : h ∈ univ.filter fun h' => X.vtx h' = X.vtx h)]
    rw [degree] at hd
    omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hs
  have hmem : ∀ h', h' ∈ (univ.filter fun h' => X.vtx h' = X.vtx h).erase h ↔
      X.vtx h' = X.vtx h ∧ h' ≠ h := by
    intro h'
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact and_comm
  refine ⟨a, (hmem a).mp (ha ▸ mem_singleton_self a), fun h' hh' => ?_⟩
  have := (hmem h').mpr hh'
  rwa [ha, mem_singleton] at this

/-- The other half-edge at the vertex of `h` when that vertex has degree two, and `h` itself
otherwise. -/
def other (h : H) : H :=
  if hd : X.degree (X.vtx h) = 2 then
    Fintype.choose (fun h' => X.vtx h' = X.vtx h ∧ h' ≠ h) (X.existsUnique_other hd)
  else h

/-- At a vertex of degree two, `other h` is the half-edge at the same vertex different from `h`. -/
theorem other_eq_iff {h h' : H} (hd : X.degree (X.vtx h) = 2) :
    X.other h = h' ↔ X.vtx h' = X.vtx h ∧ h' ≠ h := by
  have hc := Fintype.choose_spec (fun h' => X.vtx h' = X.vtx h ∧ h' ≠ h) (X.existsUnique_other hd)
  rw [other, dite_eq_left hd]
  exact ⟨fun e => e ▸ hc, fun hh' => (X.existsUnique_other hd).unique hc hh'⟩

/-- Away from vertices of degree two, `other` is the identity. -/
theorem other_of_degree_ne {h : H} (hd : X.degree (X.vtx h) ≠ 2) : X.other h = h := by
  rw [other, dite_eq_right hd]

/-- `other` stays at the same vertex. -/
@[simp] theorem vtx_other (h : H) : X.vtx (X.other h) = X.vtx h := by
  by_cases hd : X.degree (X.vtx h) = 2
  · exact ((X.other_eq_iff hd).mp rfl).1
  · rw [X.other_of_degree_ne hd]

/-- At a vertex of degree two, `other h` differs from `h`. -/
theorem other_ne {h : H} (hd : X.degree (X.vtx h) = 2) : X.other h ≠ h :=
  ((X.other_eq_iff hd).mp rfl).2

/-- `other` is an involution. -/
@[simp] theorem other_other (h : H) : X.other (X.other h) = h := by
  by_cases hd : X.degree (X.vtx h) = 2
  · have hd' : X.degree (X.vtx (X.other h)) = 2 := by rw [vtx_other]; exact hd
    exact (X.other_eq_iff hd').mpr ⟨(X.vtx_other h).symm, (X.other_ne hd).symm⟩
  · rw [X.other_of_degree_ne hd, X.other_of_degree_ne hd]

/-- `other` is injective. -/
theorem other_injective : Function.Injective X.other := fun a b h => by
  rw [← X.other_other a, h, X.other_other]

omit [DecidableEq H] in
/-- A vertex at the head of an arc that is not kept has degree two. -/
theorem degree_head_eq_two {h : H} (hk : ¬ X.Kept (X.head h)) : X.degree (X.head h) = 2 := by
  have := X.degree_vtx_pos (X.opp h)
  unfold Kept head at *
  omega

/-- The arcs traversed from `x` through vertices of degree two: `arcSeq x 0 = x`, and each next
arc leaves the head of the previous arc by its other half-edge. -/
def arcSeq (x : H) : ℕ → H
  | 0 => x
  | k + 1 => X.other (X.opp (arcSeq x k))

@[simp] theorem arcSeq_zero (x : H) : X.arcSeq x 0 = x := rfl

theorem arcSeq_succ (x : H) (k : ℕ) : X.arcSeq x (k + 1) = X.other (X.opp (X.arcSeq x k)) := rfl

/-- Each arc of the traversal leaves the head of the previous one. -/
theorem vtx_arcSeq_succ (x : H) (k : ℕ) : X.vtx (X.arcSeq x (k + 1)) = X.head (X.arcSeq x k) := by
  rw [arcSeq_succ, vtx_other]
  rfl

/-- Consecutive arcs of the traversal determine each other. -/
theorem arcSeq_succ_injective (x : H) {i j : ℕ} (h : X.arcSeq x (i + 1) = X.arcSeq x (j + 1)) :
    X.arcSeq x i = X.arcSeq x j :=
  X.opp_injective (X.other_injective h)

/-- The traversal from `x` reaches a kept vertex. -/
def Reaches (x : H) : Prop := ∃ k, X.Kept (X.head (X.arcSeq x k))

open scoped Classical in
/-- The number of internal (degree-two) vertices of the suppressed path that starts with `x`. -/
noncomputable def suppressLen (x : H) : ℕ := if hx : X.Reaches x then Nat.find hx else 0

/-- The suppressed matching: the half-edge at which the path starting with `x` ends (the reverse
of its last arc). -/
noncomputable def suppressOpp (x : H) : H := X.opp (X.arcSeq x (X.suppressLen x))

/-- The arcs of the suppressed path that starts with `x`, in order. -/
noncomputable def suppressArcs (x : H) : List H :=
  (List.range (X.suppressLen x + 1)).map (X.arcSeq x)

/-- The internal vertices of the suppressed path that starts with `x`, in order. -/
noncomputable def suppressInterior (x : H) : List V :=
  (List.range (X.suppressLen x)).map fun i => X.head (X.arcSeq x i)

/-- From a half-edge at a kept vertex the traversal reaches a kept vertex: the visited half-edges
are distinct because `other` is injective. -/
theorem reaches_of_kept {x : H} (hx : X.Kept (X.vtx x)) : X.Reaches x := by
  by_contra hn
  have hn' : ∀ k, ¬ X.Kept (X.head (X.arcSeq x k)) := fun k hk => hn ⟨k, hk⟩
  refine not_injective_infinite_finite (X.arcSeq x) fun i j hij => ?_
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have h1 : X.Kept (X.vtx (X.arcSeq x (j + 1))) := hij ▸ hx
      rw [vtx_arcSeq_succ] at h1
      exact absurd h1 (hn' j)
  | succ i ih =>
    cases j with
    | zero =>
      have h1 : X.Kept (X.vtx (X.arcSeq x (i + 1))) := hij ▸ hx
      rw [vtx_arcSeq_succ] at h1
      exact absurd h1 (hn' i)
    | succ j => exact congrArg (· + 1) (ih j (X.arcSeq_succ_injective x hij))

/-- The defining property of `suppressLen`: the path ends at the first kept head. -/
theorem suppressLen_spec {x : H} (hx : X.Reaches x) :
    X.Kept (X.head (X.arcSeq x (X.suppressLen x))) ∧
      ∀ k < X.suppressLen x, ¬ X.Kept (X.head (X.arcSeq x k)) := by
  classical
  rw [suppressLen, dite_eq_left hx]
  exact ⟨Nat.find_spec hx, fun k hk => Nat.find_min hx hk⟩

/-- `suppressLen` is the first index with a kept head. -/
theorem suppressLen_eq {x : H} {N : ℕ} (h1 : X.Kept (X.head (X.arcSeq x N)))
    (h2 : ∀ k < N, ¬ X.Kept (X.head (X.arcSeq x k))) : X.suppressLen x = N := by
  classical
  have hx : X.Reaches x := ⟨N, h1⟩
  rw [suppressLen, dite_eq_left hx]
  exact (Nat.find_eq_iff hx).mpr ⟨h1, h2⟩

/-- The suppressed path from a kept half-edge ends at a kept vertex. -/
theorem kept_suppressOpp {x : H} (hx : X.Kept (X.vtx x)) : X.Kept (X.vtx (X.suppressOpp x)) :=
  (X.suppressLen_spec (X.reaches_of_kept hx)).1

/-- The path from the far end retraces the path from `x` backwards. -/
theorem arcSeq_suppressOpp {x : H} {k : ℕ} (hk : k ≤ X.suppressLen x) :
    X.arcSeq (X.suppressOpp x) k = X.opp (X.arcSeq x (X.suppressLen x - k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [arcSeq_succ, ih (by omega), X.opp_opp]
    obtain ⟨m, hm⟩ : ∃ m, X.suppressLen x - k = m + 1 := ⟨X.suppressLen x - k - 1, by omega⟩
    rw [hm, arcSeq_succ, other_other, show X.suppressLen x - (k + 1) = m by omega]

/-- The path from the far end has the same number of internal vertices. -/
theorem suppressLen_suppressOpp {x : H} (hx : X.Kept (X.vtx x)) :
    X.suppressLen (X.suppressOpp x) = X.suppressLen x := by
  have hs := X.suppressLen_spec (X.reaches_of_kept hx)
  refine X.suppressLen_eq ?_ fun k hk => ?_
  · rw [X.arcSeq_suppressOpp le_rfl, Nat.sub_self, head_opp]
    exact hx
  · rw [X.arcSeq_suppressOpp hk.le, head_opp]
    obtain ⟨m, hm⟩ : ∃ m, X.suppressLen x - k = m + 1 := ⟨X.suppressLen x - k - 1, by omega⟩
    rw [hm, vtx_arcSeq_succ]
    exact hs.2 m (by omega)

/-- The suppressed matching is an involution on kept half-edges (the path read backwards). -/
theorem suppressOpp_suppressOpp {x : H} (hx : X.Kept (X.vtx x)) :
    X.suppressOpp (X.suppressOpp x) = x := by
  rw [suppressOpp, X.suppressLen_suppressOpp hx, X.arcSeq_suppressOpp le_rfl, Nat.sub_self,
    X.opp_opp, arcSeq_zero]

/-- The suppressed matching has no fixed point. -/
theorem suppressOpp_ne {x : H} (hx : X.Kept (X.vtx x)) : X.suppressOpp x ≠ x := by
  intro hfix
  have hs := X.suppressLen_spec (X.reaches_of_kept hx)
  set N := X.suppressLen x
  have hrev : ∀ k ≤ N, X.arcSeq x k = X.opp (X.arcSeq x (N - k)) := fun k hk => by
    rw [← X.arcSeq_suppressOpp hk, hfix]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' N
  · have := hrev m (by omega)
    rw [show N - m = m by omega] at this
    exact X.opp_ne _ this.symm
  · have := hrev (m + 1) (by omega)
    rw [show N - (m + 1) = m by omega, arcSeq_succ] at this
    have hd : X.degree (X.vtx (X.opp (X.arcSeq x m))) = 2 :=
      X.degree_head_eq_two (hs.2 m (by omega))
    exact X.other_ne hd this

/-- Reading a suppressed path from its other end reverses its internal vertices. -/
theorem suppressInterior_suppressOpp {x : H} (hx : X.Kept (X.vtx x)) :
    X.suppressInterior (X.suppressOpp x) = (X.suppressInterior x).reverse := by
  have hs := X.suppressLen_spec (X.reaches_of_kept hx)
  apply List.ext_getElem
  · simp [suppressInterior, X.suppressLen_suppressOpp hx]
  · intro i h1 h2
    simp only [suppressInterior, List.length_map, List.length_range,
      X.suppressLen_suppressOpp hx] at h1 h2
    simp only [suppressInterior, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range]
    rw [X.arcSeq_suppressOpp h1.le, head_opp]
    obtain ⟨m, hm⟩ : ∃ m, X.suppressLen x - i = m + 1 := ⟨X.suppressLen x - i - 1, by omega⟩
    rw [hm, vtx_arcSeq_succ, show X.suppressLen x - 1 - i = m by omega]

/-- The suppression of `X`: vertices are the kept vertices, half-edges the half-edges at kept
vertices, and two half-edges are opposite when the path of degree-two vertices starting at one
ends at the other (`kernel def::core`; `pairing lem::cycles`). -/
noncomputable def suppress : HEGraph {v // X.Kept v} {h // X.Kept (X.vtx h)} where
  vtx h := ⟨X.vtx h.1, h.2⟩
  opp h := ⟨X.suppressOpp h.1, X.kept_suppressOpp h.2⟩
  opp_opp h := Subtype.ext (X.suppressOpp_suppressOpp h.2)
  opp_ne h := fun e => X.suppressOpp_ne h.2 (congrArg Subtype.val e)

@[simp] theorem suppress_vtx (h : {h // X.Kept (X.vtx h)}) :
    (X.suppress.vtx h).1 = X.vtx h.1 := rfl

@[simp] theorem suppress_opp (h : {h // X.Kept (X.vtx h)}) :
    (X.suppress.opp h).1 = X.suppressOpp h.1 := rfl

/-- The degree of a kept vertex is the same after the suppression. -/
theorem suppress_degree (v : {v // X.Kept v}) : X.suppress.degree v = X.degree v.1 := by
  unfold degree
  refine card_bij (fun h _ => h.1) (fun h hh => ?_) (fun a _ b _ hab => Subtype.ext hab)
    (fun h hh => ?_)
  · rw [mem_filter] at hh ⊢
    exact ⟨mem_univ _, congrArg Subtype.val hh.2⟩
  · rw [mem_filter] at hh
    have hk : X.Kept (X.vtx h) := hh.2 ▸ v.2
    refine ⟨⟨h, hk⟩, mem_filter.mpr ⟨mem_univ _, Subtype.ext hh.2⟩, rfl⟩

/-- Intrinsic description of the suppressed matching: `suppressOpp x = y` exactly when `y` is the
reverse of an arc of the traversal from `x` that reaches a kept vertex for the first time. -/
theorem suppressOpp_eq_iff {x y : H} (hx : X.Kept (X.vtx x)) :
    X.suppressOpp x = y ↔ ∃ N, X.opp (X.arcSeq x N) = y ∧ X.Kept (X.vtx y) ∧
      ∀ k < N, ¬ X.Kept (X.head (X.arcSeq x k)) := by
  have hs := X.suppressLen_spec (X.reaches_of_kept hx)
  constructor
  · rintro rfl
    exact ⟨_, rfl, hs.1, hs.2⟩
  · rintro ⟨N, rfl, h1, h2⟩
    rw [suppressOpp, X.suppressLen_eq h1 h2]

end GraphLinear.HEGraph
