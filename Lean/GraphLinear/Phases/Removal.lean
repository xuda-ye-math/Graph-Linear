import GraphLinear.Phases.Basic
import GraphLinear.Blocks.Transport

/-!
# The phases of the second procedure: termination and equivariance

components def::phases. A phase that leaves a survivor had more than `2 t` active vertices, so
there are at most `b n` phases with an active vertex (`actAt_eq_empty`); the removed sets are
disjoint and cover the first active set. components lem::order, "in each phase the removed set
is invariant": the phases of a relabelled copy are the relabelled phases (`IsCopy.stateAt_copy`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-! ### Termination and the removed sets -/

/-- A phase that leaves a survivor has more than `2 t` active vertices. -/
theorem lt_card_actAt (A : Mat n) (s₀ : State n) (i : ℕ) (h : (actAt A s₀ (i + 1)).Nonempty) :
    2 * 2 ^ i < #(actAt A s₀ i) := by
  obtain ⟨v, hv⟩ := h
  rw [actAt_succ, mem_sdiff] at hv
  exact Pieces.lt_card_of_not_mem_small hv.1 hv.2

/-- **components def::phases, termination** ("the recursion ends for `2 t ≥ u`"): a phase
`i ≥ 1` with `n ≤ 2 ^ i` has no active vertex. -/
theorem actAt_eq_empty_of_le (A : Mat n) (s₀ : State n) {i : ℕ} (hi : 1 ≤ i) (hn : n ≤ 2 ^ i) :
    actAt A s₀ i = ∅ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  by_contra hne
  have h1 := lt_card_actAt A s₀ k (nonempty_iff_ne_empty.2 hne)
  have h2 : #(actAt A s₀ k) ≤ n := (card_le_univ _).trans (by simp)
  rw [pow_succ] at hn
  omega

/-- **components def::phases, termination**: there are at most `b n` phases. -/
theorem actAt_eq_empty (A : Mat n) (s₀ : State n) {i : ℕ} (hi : b n ≤ i) :
    actAt A s₀ i = ∅ := by
  have h1 : 1 ≤ i := (one_le_b n).trans hi
  have h2 : n ≤ 2 ^ i :=
    calc n ≤ n + 2 := by omega
      _ ≤ 2 ^ b n := add_two_le_two_pow_b n
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  exact actAt_eq_empty_of_le A s₀ h1 h2

/-- No vertex is removed in a phase `i ≥ b n`. -/
theorem removedAt_eq_empty (A : Mat n) (s₀ : State n) {i : ℕ} (hi : b n ≤ i) :
    removedAt A s₀ i = ∅ :=
  subset_empty.1 ((removedAt_subset A s₀ i).trans (actAt_eq_empty A s₀ hi).subset)

/-- The sets removed in different phases are disjoint. -/
theorem disjoint_removedAt (A : Mat n) (s₀ : State n) {i i' : ℕ} (h : i < i') :
    Disjoint (removedAt A s₀ i) (removedAt A s₀ i') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  have h1 : v ∈ actAt A s₀ (i + 1) := actAt_antitone A s₀ h (removedAt_subset A s₀ i' hv')
  rw [actAt_succ, mem_sdiff] at h1
  exact h1.2 hv

/-- The vertices removed before phase `i`. -/
theorem sdiff_actAt (A : Mat n) (s₀ : State n) (i : ℕ) :
    s₀.act \ actAt A s₀ i = (range i).biUnion (removedAt A s₀) := by
  induction i with
  | zero => simp [actAt_zero]
  | succ i ih =>
    rw [Finset.range_add_one, biUnion_insert, ← ih, actAt_succ]
    ext v
    have := removedAt_subset A s₀ i
    have h2 := actAt_subset A s₀ i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hv, hn⟩
      by_cases hr : v ∈ removedAt A s₀ i
      · exact Or.inl hr
      · exact Or.inr ⟨hv, fun ha => hn ⟨ha, hr⟩⟩
    · rintro (hr | ⟨hv, hn⟩)
      · exact ⟨h2 (this hr), fun ha => ha.2 hr⟩
      · exact ⟨hv, fun ha => hn ha.1⟩

/-- Every vertex is removed in exactly one of the phases `0, …, b n - 1`. -/
theorem biUnion_removedAt (A : Mat n) (s₀ : State n) :
    (range (b n)).biUnion (removedAt A s₀) = s₀.act := by
  rw [← sdiff_actAt, actAt_eq_empty A s₀ le_rfl, sdiff_empty]

/-- The number of vertices removed before phase `i`. -/
theorem card_sdiff_actAt (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(s₀.act \ actAt A s₀ i) = ∑ i' ∈ range i, #(removedAt A s₀ i') := by
  rw [sdiff_actAt]
  refine card_biUnion fun a _ b _ hab => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact disjoint_removedAt A s₀ h
  · exact (disjoint_removedAt A s₀ h).symm

/-! ### Equivariance of the phases (components lem::order, "in each phase the removed set is
invariant": all of `S_i`, `R_i`, `q_i`, `E_i` are equivariant) -/

/-- The rounds of a copy. -/
theorem IsCopy.roundsAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s s' : State n}
    (h : IsCopy σ A A' s s') (k : ℕ) {x : Fin n} (hx : x ∈ s.act) :
    roundsAt A' s' k (σ x) = roundsAt A s k x := by
  refine (roundsOn_map (M' := A) (S' := s.act) (c' := s.col) σ σ.injective.injOn ?_ ?_ ?_ k hx).symm
  · rw [h.act, map_eq_image]
    rfl
  · exact fun x hx y hy => (h.mat x hx y hy).symm
  · exact fun x hx => (h.col x hx).symm

/-- The cut matrix of a copy. -/
theorem IsCopy.cutMat_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s s' : State n}
    (h : IsCopy σ A A' s s') (t : ℕ) {x y : Fin n} (hx : x ∈ s.act) (hy : y ∈ s.act) :
    cutMat A' s' t (σ x) (σ y) = cutMat A s t x y := by
  refine (cut_map (M' := A) (S' := s.act) (c' := s.col) σ σ.injective.injOn ?_ ?_ ?_ t hx hy).symm
  · rw [h.act, map_eq_image]
    rfl
  · exact fun x hx y hy => (h.mat x hx y hy).symm
  · exact fun x hx => (h.col x hx).symm

/-- The removed set of a copy. -/
theorem IsCopy.removed_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s s' : State n}
    (h : IsCopy σ A A' s s') (t : ℕ) :
    removed A' s' t = (removed A s t).map σ.toEmbedding := by
  rw [removed, removed, h.act]
  exact Pieces.small_copy (fun x hx y hy => h.cutMat_eq t hx hy) _

/-- The next state of a copy is a copy. -/
theorem IsCopy.next_copy {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s s' : State n}
    (h : IsCopy σ A A' s s') (t : ℕ) : IsCopy σ A A' (next A s t) (next A' s' t) := by
  refine ⟨?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · show s'.act \ removed A' s' t = (s.act \ removed A s t).map σ.toEmbedding
    rw [h.removed_eq, h.act, map_sdiff]
  · exact h.roundsAt_eq _ (sdiff_subset hx)
  · exact h.mat x (sdiff_subset hx) y (sdiff_subset hy)

/-- **Equivariance of the phases**: every state of a copy is a copy. -/
theorem IsCopy.stateAt_copy {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) : IsCopy σ A A' (stateAt A s₀ i) (stateAt A' s₀' i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.next_copy _

theorem IsCopy.actAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) : actAt A' s₀' i = (actAt A s₀ i).map σ.toEmbedding :=
  (h.stateAt_copy i).act

theorem IsCopy.colAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) {x : Fin n} (hx : x ∈ actAt A s₀ i) :
    colAt A' s₀' i (σ x) = colAt A s₀ i x :=
  (h.stateAt_copy i).col x hx

theorem IsCopy.lastAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) {x : Fin n} (hx : x ∈ actAt A s₀ i) :
    lastAt A' s₀' i (σ x) = lastAt A s₀ i x :=
  (h.stateAt_copy i).roundsAt_eq _ hx

theorem IsCopy.cutAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) {x y : Fin n} (hx : x ∈ actAt A s₀ i)
    (hy : y ∈ actAt A s₀ i) : cutAt A' s₀' i (σ x) (σ y) = cutAt A s₀ i x y :=
  (h.stateAt_copy i).cutMat_eq _ hx hy

theorem IsCopy.removedAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) :
    removedAt A' s₀' i = (removedAt A s₀ i).map σ.toEmbedding :=
  (h.stateAt_copy i).removed_eq _

/-- The histograms of a copy. -/
theorem IsCopy.histAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) : histAt A' s₀' i = histAt A s₀ i := by
  rw [histAt, histAt, h.actAt_eq]
  exact Pieces.hist_copy fun x hx y hy => h.cutAt_eq i hx hy

end GraphLinear.Phases
