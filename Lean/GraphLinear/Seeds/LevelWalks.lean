import GraphLinear.Seeds.Bits
import GraphLinear.Seeds.RegionWalks

/-!
# Ends of continuation walks (`seeds lem::type`, `seeds lem::reach`)

The continuation walks of depth `d` below an arc `h` are the nonbacktracking walks of length
`d + 1` that start with `h`; their ends form the finite set `levelEnds X d h`. In a tree region
distinct continuations have disjoint continuation trees, so the marked level count is the number
of marked vertices of `levelEnds X d h`, and under independent marks it is binomial with
`#(levelEnds X d h)` trials (`seeds lem::type`, base step (b)). With minimum degree three an arc
at the centre of a tree ball of radius `R ≥ 1` has at least `2^(R-1)` ends at depth `R - 1`, each
reached by a nonbacktracking walk of length `R` (`seeds lem::reach`, step 1).
-/

namespace GraphLinear.Seeds

open Finset HEGraph

section Ends

variable {V H : Type*} [DecidableEq V] [Fintype H] [DecidableEq H] (X : HEGraph V H)

/-- The ends of the continuation walks of depth `d` below `h`: the head of `h` at depth `0`, and
at depth `d + 1` the ends of depth `d` below the continuations of `h`. -/
def levelEnds : ℕ → H → Finset V
  | 0, h => {X.head h}
  | d + 1, h => (X.nextArcs h).biUnion fun k => levelEnds d k

/-- The ends of depth `d` lie in the continuation tree of depth `d`. -/
theorem levelEnds_subset_subtreeVerts (d : ℕ) (h : H) :
    levelEnds X d h ⊆ subtreeVerts X d h := by
  induction d generalizing h with
  | zero => exact subset_refl _
  | succ d ih =>
    intro x hx
    rw [levelEnds, mem_biUnion] at hx
    obtain ⟨k, hk, hx⟩ := hx
    rw [subtreeVerts, mem_insert, mem_biUnion]
    exact Or.inr ⟨k, hk, ih k hx⟩

/-- The ends of depth `d` below `h` are the ends of the nonbacktracking walks of length `d + 1`
that start with `h` (no tree hypothesis). -/
theorem mem_levelEnds {d : ℕ} {h : H} {x : V} :
    x ∈ levelEnds X d h ↔ ∃ w : List H, w.length = d + 1 ∧ w.head? = some h ∧
      X.IsNonbacktracking w ∧ X.WalkFromTo (X.vtx h) w x := by
  induction d generalizing h x with
  | zero =>
    simp only [levelEnds, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[h], rfl, rfl, List.isChain_singleton _, by simp⟩
    · rintro ⟨w, hlen, hhead, -, hw⟩
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain rfl : w' = [] := by simpa using hlen
      exact ((walkFromTo_nil X).mp hw.2).symm
  | succ d ih =>
    simp only [levelEnds, mem_biUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      obtain ⟨w, hlen, hhead, hnb, hw⟩ := ih.mp hx
      obtain ⟨b, w', rfl⟩ :=
        List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hk' := X.mem_nextArcs.mp hk
      refine ⟨h :: b :: w', by simp at hlen ⊢; omega, rfl, ?_, ?_⟩
      · rw [IsNonbacktracking, List.isChain_cons_cons]
        exact ⟨hk'.2, hnb⟩
      · rw [walkFromTo_cons]
        exact ⟨rfl, by rw [← hk'.1]; exact hw⟩
    · rintro ⟨w, hlen, hhead, hnb, hw⟩
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro rfl; simp at hhead)
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rcases w' with _ | ⟨k, w''⟩
      · simp at hlen
      · rw [IsNonbacktracking, List.isChain_cons_cons] at hnb
        have hw2 := hw.2
        rw [walkFromTo_cons] at hw2
        refine ⟨k, X.mem_nextArcs.mpr ⟨hw2.1, hnb.1⟩, ih.mpr ⟨k :: w'', ?_, rfl, hnb.2, ?_⟩⟩
        · simp at hlen ⊢
          omega
        · rw [walkFromTo_cons]
          exact ⟨rfl, hw2.2⟩

/-- In a tree region the marked level count is the number of marked ends: the continuation trees
of distinct continuations are disjoint (`disjoint_subtreeVerts_of_ne`), so no end is counted
twice. -/
theorem levelCount_eq_card_filter (σ : V → Bool) {d : ℕ} {h : H} (hh : InTreeRegion X h d) :
    levelCount X σ d h = #((levelEnds X d h).filter fun x => σ x = true) := by
  induction d generalizing h with
  | zero =>
    simp only [levelCount, levelEnds]
    rw [filter_singleton]
    cases σ (X.head h) <;> simp
  | succ d ih =>
    rw [levelCount, levelEnds, filter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => ih (InTreeRegion.next X hh hk)
    · intro k₁ hk₁ k₂ hk₂ hne
      exact disjoint_filter_filter ((disjoint_subtreeVerts_of_ne X hh hk₁ hk₂ hne).mono
        (levelEnds_subset_subtreeVerts X d k₁) (levelEnds_subset_subtreeVerts X d k₂))

/-- In a tree region the number of continuation walks of depth `d` is the number of their
ends. -/
theorem levelCount_true_eq_card {d : ℕ} {h : H} (hh : InTreeRegion X h d) :
    levelCount X (fun _ => true) d h = #(levelEnds X d h) := by
  rw [levelCount_eq_card_filter X _ hh, filter_true_of_mem fun _ _ => rfl]

end Ends

section Laws

variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
  (X : HEGraph V H)

/-- `seeds lem::type`, base step (b): on a tree region the marked level count is binomial, with as
many trials as there are continuation walks of depth `d`. The continuation walks have distinct
ends, and the level count is the number of `true` bits on the set of these ends
(`bernProd_card_filter_eq`). -/
theorem bernProd_levelCount_eq (θ : ℝ) {d : ℕ} {h : H} (hh : InTreeRegion X h d) (k : ℕ) :
    bernProd θ {σ : V → Bool | levelCount X σ d h = k} =
      Atom.binomWeight (levelCount X (fun _ => true) d h) θ k := by
  have hset : {σ : V → Bool | levelCount X σ d h = k} =
      {σ | #((levelEnds X d h).filter fun x => σ x = true) = k} := by
    ext σ
    simp only [Set.mem_ofPred_eq, levelCount_eq_card_filter X σ hh]
  rw [hset, levelCount_true_eq_card X hh, bernProd_card_filter_eq]

omit [Fintype V] in
/-- `seeds lem::reach`, step 1 (geometry): in a tree ball of radius `4R ≥ R` with minimum degree
three, an arc at the centre has at least `2^(R-1)` distinct vertices at distance `R` below it,
each the end of a nonbacktracking walk of length `R` that starts with the arc. The set is the set
of ends of the continuation walks of depth `R - 1`; there are at least `2^(R-1)` such walks
(`two_pow_le_levelCount`) and their ends are distinct (`levelCount_true_eq_card`). -/
theorem exists_ends (hdeg : ∀ v, 3 ≤ X.degree v) {R : ℕ} (hR : 1 ≤ R) {v : V}
    (hv : X.IsTreeBall v (4 * R)) {a : H} (ha : X.vtx a = v) :
    ∃ T : Finset V, 2 ^ (R - 1) ≤ #T ∧ ∀ x ∈ T, ∃ w : List H, w.length = R ∧
      w.head? = some a ∧ X.IsNonbacktracking w ∧ X.WalkFromTo v w x := by
  obtain ⟨d, rfl⟩ : ∃ d, R = d + 1 := ⟨R - 1, by omega⟩
  subst ha
  have hreg : InTreeRegion X a d :=
    InTreeRegion.of_isTreeBall X (hv.mono X (by omega)) rfl
  refine ⟨levelEnds X d a, ?_, fun x hx => (mem_levelEnds X).mp hx⟩
  rw [Nat.add_sub_cancel, ← levelCount_true_eq_card X hreg]
  exact two_pow_le_levelCount X hdeg d a

end Laws

end GraphLinear.Seeds
