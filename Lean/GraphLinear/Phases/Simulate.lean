import GraphLinear.Phases.Removal

/-!
# Rounds on the remaining vertices

components lem::simulate: "at every point during the phases, the active colors refine the
restriction of the colors from the same cumulative number of counting rounds on all of `A` from
`P⁺⁺`." Just after a removal every survivor colour has constant adjacency in `A` to each
removed point, since `E` is zero across the boundary and the change is constant on last colours;
this persists under restriction and splitting; so a round on the active set simulates a round
on the whole first active set (`simulate`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-- The cumulative number of counting rounds before phase `i`:
`∑_{i' < i} (5 · 2^{i'} + 1) = 5 (2^i - 1) + i`. -/
def cumRounds : ℕ → ℕ
  | 0 => 0
  | i + 1 => cumRounds i + (5 * 2 ^ i + 1)

/-- The closed form of the cumulative number of rounds. -/
theorem cumRounds_eq (i : ℕ) : cumRounds i + 5 = 5 * 2 ^ i + i := by
  induction i with
  | zero => norm_num [cumRounds]
  | succ i ih =>
    rw [cumRounds, pow_succ]
    omega

/-- **lem::simulate, after a removal** ("just after a removal, every active colour has constant
adjacency in `A` to each removed point. Indeed `E` is zero across the boundary, and the change is
constant on last colours"): two survivors of phase `i` with the same last colour have the same
entry of `A` at every vertex removed in phase `i`. -/
theorem adj_removedAt_eq {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i : ℕ)
    {x y r : Fin n} (hx : x ∈ actAt A s₀ (i + 1)) (hy : y ∈ actAt A s₀ (i + 1))
    (hxy : lastAt A s₀ i x = lastAt A s₀ i y) (hr : r ∈ removedAt A s₀ i) : A x r = A y r := by
  have hx' := actAt_succ_subset A s₀ i hx
  have hy' := actAt_succ_subset A s₀ i hy
  have hr' := removedAt_subset A s₀ i hr
  have h := cutAt_blockChange hA i x hx' y hy' r hr' r hr' hxy rfl
  rw [(cutAt_eq_false_of_removed A s₀ i hr hx).2, (cutAt_eq_false_of_removed A s₀ i hr hy).2] at h
  simpa using h

/-- **lem::simulate, after all removals** ("restricting and splitting the active cells preserves
this assertion for all previously removed points"): two active vertices of phase `i` with the
same current colour have the same entry of `A` at every vertex removed before phase `i`. -/
theorem adj_removed_eq {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i : ℕ)
    {x y r : Fin n} (hx : x ∈ actAt A s₀ i) (hy : y ∈ actAt A s₀ i)
    (hxy : colAt A s₀ i x = colAt A s₀ i y) (hr : r ∈ s₀.act \ actAt A s₀ i) : A x r = A y r := by
  rw [sdiff_actAt, mem_biUnion] at hr
  obtain ⟨i', hi', hr'⟩ := hr
  rw [mem_range] at hi'
  have hsub : actAt A s₀ i ⊆ actAt A s₀ (i' + 1) := actAt_antitone A s₀ (Nat.succ_le_of_lt hi')
  exact adj_removedAt_eq hA i' (hsub hx) (hsub hy)
    (colAt_refinesOn_lastAt A s₀ hi' x hx y hy hxy) hr'

/-- **lem::simulate, one round** ("for any full colour class the active part is a union
of current cells and the omitted contribution is fixed within each current cell. The next counts
thus simulate the full round by monotone"): let `S ⊆ V`, let the colouring `c` of `S` refine the
restriction of the colouring `F` of `V`, and let every cell of `c` have constant entries of `A`
at every point of `V \ S`. Then a round on `A | S` from `c` refines the restriction of a round on
`A | V` from `F`. No symmetry is needed. -/
theorem round_simulate (A : Mat n) {S V : Finset (Fin n)} (hSV : S ⊆ V) {c F : Fin n → ℕ}
    (hcF : RefinesOn S c F)
    (hadj : ∀ x ∈ S, ∀ y ∈ S, c x = c y → ∀ r ∈ V \ S, A x r = A y r) :
    RefinesOn S (round A S c) (round A V F) := by
  intro x hx y hy hxy
  have hc : c x = c y := ((round_eq_iff A c hx hy).1 hxy).1
  obtain ⟨hF, hcnt⟩ := (round_eq_iff A F hx hy).1 (round_mono A hcF x hx y hy hxy)
  refine (round_eq_iff A F (hSV hx) (hSV hy)).2 ⟨hF, fun a => ?_⟩
  have hsplit : ∀ z, rowOn A V z = rowOn A S z ∪ rowOn A (V \ S) z := fun z => by
    unfold rowOn
    rw [← filter_union, union_sdiff_of_subset hSV]
  have hdisj : ∀ z, Disjoint ((rowOn A S z).filter (F · = a))
      ((rowOn A (V \ S) z).filter (F · = a)) := fun z =>
    Disjoint.mono ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _)) (disjoint_sdiff (s := S) (t := V))
  have hrest : rowOn A (V \ S) x = rowOn A (V \ S) y := by
    unfold rowOn
    exact filter_congr fun r hr => by rw [hadj x hx y hy hc r hr]
  rw [hsplit x, hsplit y, filter_union, filter_union, card_union_of_disjoint (hdisj x),
    card_union_of_disjoint (hdisj y), hcnt a, hrest]

/-- lem::simulate, the step of the induction inside a phase. -/
theorem simulate_succ {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i k : ℕ)
    (h : RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) k)
      (roundsOn A s₀.act s₀.col (cumRounds i + k))) :
    RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) (k + 1))
      (roundsOn A s₀.act s₀.col (cumRounds i + (k + 1))) := by
  show RefinesOn (actAt A s₀ i) (round A (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) k))
    (round A s₀.act (roundsOn A s₀.act s₀.col (cumRounds i + k)))
  refine round_simulate A (actAt_subset A s₀ i) h fun x hx y hy hxy r hr => ?_
  exact adj_removed_eq hA i hx hy
    (roundsOn_refinesOn A (actAt A s₀ i) (colAt A s₀ i) (Nat.zero_le k) x hx y hy hxy) hr

/-- **components lem::simulate**, for every number `k` of rounds (the phase uses
`k ≤ 5 · 2^i + 1`): for a matrix `A` symmetric on the first active set, the colours after `k`
rounds of phase `i` (on the active restriction of `A` from the colours `c_i`) refine the
restriction to the active set of the colours after `cumRounds i + k` rounds on the whole first
active set from the first colours. -/
theorem simulate {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i k : ℕ) :
    RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) k)
      (roundsOn A s₀.act s₀.col (cumRounds i + k)) := by
  induction i generalizing k with
  | zero =>
    induction k with
    | zero =>
      show RefinesOn s₀.act s₀.col s₀.col
      exact RefinesOn.refl _ _
    | succ k ihk => exact simulate_succ hA 0 k ihk
  | succ i ih =>
    induction k with
    | zero =>
      show RefinesOn (actAt A s₀ (i + 1)) (roundsAt A (stateAt A s₀ i) (5 * 2 ^ i + 1))
        (roundsOn A s₀.act s₀.col (cumRounds i + (5 * 2 ^ i + 1)))
      exact (ih (5 * 2 ^ i + 1)).mono (actAt_succ_subset A s₀ i)
    | succ k ihk => exact simulate_succ hA (i + 1) k ihk

/-- lem::simulate with fewer rounds on the whole matrix (later colours refine earlier ones). -/
theorem simulate_le {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i k : ℕ) {m : ℕ}
    (hm : m ≤ cumRounds i + k) :
    RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) k) (roundsOn A s₀.act s₀.col m) :=
  (simulate hA i k).trans ((roundsOn_refinesOn A s₀.act s₀.col hm).mono (actAt_subset A s₀ i))

/-- The form used by components lem::active (the cumulative number of rounds at the first
snapshot is at least `t`): the first snapshot of `Cut` in the phase with parameter `t = 2 ^ i` (the
colours after `t` rounds on the active restriction) refines the restriction of `t` rounds on the
whole matrix from the first colours. -/
theorem simulate_first_snapshot {A : Mat n} {s₀ : State n} (hA : IsSymmOn A s₀.act) (i : ℕ) :
    RefinesOn (actAt A s₀ i) (roundsAt A (stateAt A s₀ i) (2 ^ i))
      (roundsOn A s₀.act s₀.col (2 ^ i)) :=
  simulate_le hA i (2 ^ i) (Nat.le_add_left _ _)

end GraphLinear.Phases
