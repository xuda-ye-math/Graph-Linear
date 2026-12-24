import GraphLinear.PhasesMachine.Words

/-!
# The capacity of the log of the phases

components def::phases: the component orders recorded by all phases number at most `2 |S₀|`
(`sum_card_histAt_le`). The components of `E_i` of order at most `2 · 2^i` make up the removed
set `R_i`, so they number at most `|R_i|`, and the sets `R_i` are disjoint; the other components
of phase `i` are disjoint subsets of `S₀` with more than `2^(i+1)` vertices each, so they number
at most `⌊|S₀| / 2^(i+1)⌋`. Hence the phase words, three words per phase and one per component,
fit the log array of `logCap n` cells (`length_phaseWords_le`, `wordLinks`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Components Phases Scales
open scoped Classical

variable {n : ℕ}

namespace LogCap

/-- `∑_{i<B} ⌊N / 2^(i+1)⌋ + ⌊N / 2^B⌋ ≤ N`. -/
theorem sum_div_two_pow_add (N B : ℕ) :
    ∑ i ∈ range B, N / 2 ^ (i + 1) + N / 2 ^ B ≤ N := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ]
    have h : N / 2 ^ (B + 1) = N / 2 ^ B / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 : 2 * (N / 2 ^ B / 2) ≤ N / 2 ^ B := Nat.mul_div_le _ _
    omega

/-- `∑_{i<B} ⌊N / 2^(i+1)⌋ ≤ N`. -/
theorem sum_div_two_pow_le (N B : ℕ) : ∑ i ∈ range B, N / 2 ^ (i + 1) ≤ N :=
  (Nat.le_add_right _ _).trans (sum_div_two_pow_add N B)

/-- The number of recorded component orders of phase `i` is the number of components of
`E_i` on `S_i`. -/
theorem card_histAt (A : Mat n) (s₀ : State n) (i : ℕ) :
    Multiset.card (histAt A s₀ i) = #(comps (offDiag (cutAt A s₀ i)) (actAt A s₀ i)) := by
  rw [histAt, Pieces.hist, Multiset.card_map]
  rfl

/-- The components of order at most `2 · 2^i` are the components of `E_i` on `R_i`, so they
number at most `|R_i|`. -/
theorem card_small_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    #((comps (offDiag (cutAt A s₀ i)) (actAt A s₀ i)).filter fun T => #T ≤ 2 * 2 ^ i) ≤
      #(removedAt A s₀ i) := by
  rw [← Pieces.comps_small, ← removedAt_eq]
  exact card_comps_le _ _

/-- The components of order more than `2 · 2^i` are disjoint subsets of `S_i ⊆ S₀` with at
least `2^(i+1)` vertices each. -/
theorem card_large_mul_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    #((comps (offDiag (cutAt A s₀ i)) (actAt A s₀ i)).filter fun T => ¬#T ≤ 2 * 2 ^ i) *
      2 ^ (i + 1) ≤ #s₀.act := by
  set C := comps (offDiag (cutAt A s₀ i)) (actAt A s₀ i)
  have h1 : #(C.filter fun T => ¬#T ≤ 2 * 2 ^ i) • 2 ^ (i + 1) ≤
      ∑ T ∈ C.filter (fun T => ¬#T ≤ 2 * 2 ^ i), #T := by
    refine card_nsmul_le_sum _ _ _ fun T hT => ?_
    have := (mem_filter.1 hT).2
    rw [pow_succ]
    omega
  have h2 : ∑ T ∈ C.filter (fun T => ¬#T ≤ 2 * 2 ^ i), #T ≤ ∑ T ∈ C, #T :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 : ∑ T ∈ C, #T = #(actAt A s₀ i) :=
    (Pieces.card_eq_sum_card_comps _ _).symm
  have h4 : #(actAt A s₀ i) ≤ #s₀.act := card_le_card (actAt_subset A s₀ i)
  rw [smul_eq_mul] at h1
  omega

/-- The number of components of phase `i`: at most `|R_i| + ⌊|S₀| / 2^(i+1)⌋`. -/
theorem card_histAt_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    Multiset.card (histAt A s₀ i) ≤ #(removedAt A s₀ i) + #s₀.act / 2 ^ (i + 1) := by
  rw [card_histAt, ← card_filter_add_card_filter_not (fun T => #T ≤ 2 * 2 ^ i)]
  have h1 := card_small_le A s₀ i
  have h2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (i + 1))).2 (card_large_mul_le A s₀ i)
  omega

end LogCap

open LogCap in
/-- **The number of components of all phases** (components def::phases): the component orders
recorded by the phases number at most twice the first active order. -/
theorem sum_card_histAt_le (A : Mat n) (s₀ : State n) (B : ℕ) :
    ∑ i ∈ Finset.range B, Multiset.card (histAt A s₀ i) ≤ 2 * #s₀.act := by
  have h1 : ∑ i ∈ range B, Multiset.card (histAt A s₀ i) ≤
      ∑ i ∈ range B, (#(removedAt A s₀ i) + #s₀.act / 2 ^ (i + 1)) :=
    sum_le_sum fun i _ => card_histAt_le A s₀ i
  rw [sum_add_distrib, ← card_sdiff_actAt] at h1
  have h2 : #(s₀.act \ actAt A s₀ B) ≤ #s₀.act := card_le_card sdiff_subset
  have h3 := sum_div_two_pow_le #s₀.act B
  omega

/-- The turn words of phase `i` are three words and one word per component. -/
theorem length_turnWords (D : RunData) (i : ℕ) :
    (turnWords D i).length = Multiset.card (D.hist i) + 3 := by
  simp [turnWords, Multiset.length_sort]

/-- The length of the phase words of `B` phases. -/
theorem length_phaseWords (D : RunData) (B : ℕ) :
    (phaseWords B D).length = ∑ i ∈ range B, (Multiset.card (D.hist i) + 3) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [phaseWords_succ, List.length_append, ih, length_turnWords, sum_range_succ]

/-- **The capacity of the log** (components def::phases): the phase words of a successful
naming fit the log array, at most `3` words per phase and at most `2 n` component orders in
all. -/
theorem length_phaseWords_le (X : Graph n) {D : RunData}
    (hD : dataOf sidesRule X = some D) : (phaseWords (b n) D).length ≤ logCap n := by
  rw [dataOf, Option.map_eq_some_iff] at hD
  obtain ⟨I, -, rfl⟩ := hD
  rw [length_phaseWords, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have h1 := sum_card_histAt_le (matOf X I) (stateOf X I) (b n)
  have h2 : #(stateOf X I).act ≤ n := (card_le_univ _).trans (Fintype.card_fin n).le
  have h3 : ∑ i ∈ range (b n), Multiset.card ((phaseData (#(Residual.rest I),
      Input.edgeCount (Residual.restGraph X I)) (matOf X I) (stateOf X I)).hist i) =
      ∑ i ∈ range (b n), Multiset.card (histAt (matOf X I) (stateOf X I) i) := rfl
  unfold logCap
  omega

/-- The facts about the words of the log. -/
theorem wordLinks : WordLinks :=
  ⟨length_phaseWords_le⟩

end GraphLinear.PhasesMachine
