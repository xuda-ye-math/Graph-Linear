import GraphLinear.Random.Blocks

/-!
# Conditioning on the pairs outside a block

Let `K` be a block of pairs and `φ` a function of the graph determined by the pairs outside `K`.
If for every value `b` the function `ψ b` is determined by `K` and has expectation at most `M`
at every value `b = φ G`, then `E[ψ (φ G) G] ≤ M`: given the pairs outside `K`, the value `φ G`
is fixed and the pairs of `K` are independent of it. This is the form of conditioning used to
expose a part of `G(n, p)` and then bound a probability that depends on the exposed part.

Consequences proved here:
* the atom bound for a sum of two independent parts: if `Z` is determined by `K`, every value of
  `Z` has probability at most `ρ`, and `R` is determined by the pairs outside `K`, then every
  value of `Z + R` has probability at most `ρ`;
* the edge indicator of a pair of distinct vertices takes each value with probability at most
  `max p (1 - p)`.
-/

namespace GraphLinear.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- A function determined by `L` stays determined when it depends only on the adjacency on the
pairs of `L`. -/
theorem determinedBy_of_adj {β : Type*} {L : Graph n} {f : Graph n → β}
    (h : ∀ G H : Graph n, (∀ a b, L.Adj a b → (G.Adj a b ↔ H.Adj a b)) → f G = f H) :
    DeterminedBy L f :=
  fun G H hGH => h G H (inf_eq_inf_iff.mp hGH)

/-- The probability of an event is the expectation of its `0`-`1` indicator. -/
theorem prob_setOf_eq_expect (P : Graph n → Prop) [DecidablePred P] :
    prob n p {G | P G} = expect n p (fun G => if P G then 1 else 0) := by
  rw [prob_def]
  refine expect_congr fun G => ?_
  by_cases h : P G <;> simp [h]

/-- Conditioning on the pairs outside `K`: if `φ` is determined by the pairs outside `K`, each
`ψ b` is determined by `K`, and `E[ψ (φ G)] ≤ M` for every graph `G`, then
`E[ψ (φ G) G] ≤ M`. -/
theorem expect_comp_le {β : Type*} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : Graph n}
    {φ : Graph n → β} (hφ : DeterminedBy Kᶜ φ) {ψ : β → Graph n → ℝ}
    (hψ : ∀ b, DeterminedBy K (ψ b)) {M : ℝ} (hM : ∀ G, expect n p (ψ (φ G)) ≤ M) :
    expect n p (fun G => ψ (φ G) G) ≤ M := by
  classical
  set S := univ.image φ
  set ind : β → Graph n → ℝ := fun b G => if φ G = b then 1 else 0
  have hsplit : ∀ G, ψ (φ G) G = ∑ b ∈ S, ind b G * ψ b G := by
    intro G
    rw [Finset.sum_eq_single (φ G)]
    · simp [ind]
    · intro b _ hb
      simp [ind, Ne.symm hb]
    · intro h
      exact absurd (mem_image_of_mem φ (mem_univ G)) h
  have hind : ∀ b, DeterminedBy Kᶜ (ind b) := fun b =>
    hφ.comp (fun x => if x = b then (1 : ℝ) else 0)
  have hone : ∀ G, ∑ b ∈ S, ind b G = 1 := by
    intro G
    simp only [ind]
    rw [Finset.sum_ite_eq]
    simp [S]
  rw [expect_congr hsplit, expect_sum]
  calc ∑ b ∈ S, expect n p (fun G => ind b G * ψ b G)
      = ∑ b ∈ S, expect n p (ind b) * expect n p (ψ b) :=
        sum_congr rfl fun b _ => expect_mul_of_disjoint disjoint_compl_left (hind b) (hψ b)
    _ ≤ ∑ b ∈ S, expect n p (ind b) * M := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨G, _, rfl⟩ := mem_image.mp hb
        refine mul_le_mul_of_nonneg_left (hM G) (expect_nonneg hp0 hp1 fun H => ?_)
        simp only [ind]
        split_ifs <;> norm_num
    _ = M := by
        rw [← sum_mul, ← expect_sum, expect_congr hone, expect_const, one_mul]

/-- The atom bound for a sum of two independent parts: if `Z` is determined by `K` and takes
every value with probability at most `ρ`, and `R` is determined by the pairs outside `K`, then
`Z + R` takes every value with probability at most `ρ`. -/
theorem prob_add_eq_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : Graph n} {Z R : Graph n → ℤ}
    (hZ : DeterminedBy K Z) (hR : DeterminedBy Kᶜ R) {ρ : ℝ}
    (hρ : ∀ s, prob n p {G | Z G = s} ≤ ρ) (s : ℤ) : prob n p {G | Z G + R G = s} ≤ ρ := by
  have h : ({G | Z G + R G = s} : Set (Graph n)).indicator (1 : Graph n → ℝ) =
      fun G => (fun r : ℤ => ({H | Z H = s - r} : Set (Graph n)).indicator 1) (R G) G := by
    funext G
    have : (Z G + R G = s) ↔ Z G = s - R G := by omega
    by_cases hG : Z G = s - R G
    · simp [Set.indicator, hG]
    · simp [Set.indicator, hG, this]
  rw [prob_def, h]
  refine expect_comp_le (φ := R)
    (ψ := fun r => ({H | Z H = s - r} : Set (Graph n)).indicator 1) hp0 hp1 hR
    (fun r => ?_) (fun G => hρ _)
  intro G H hGH
  simp only [Set.indicator, Set.mem_ofPred_eq, hZ G H hGH, Pi.one_apply]

open Classical in
/-- The edge indicator of a pair of distinct vertices takes every integer value with
probability at most `max p (1 - p)`. -/
theorem prob_edgeInd_eq_le (hp0 : 0 ≤ p) {u v : Fin n} (huv : u ≠ v) (s : ℤ) :
    prob n p {G : Graph n | (if G.Adj u v then 1 else 0 : ℤ) = s} ≤ max p (1 - p) := by
  have hd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact huv
  have hadj : prob n p {G : Graph n | G.Adj u v} = p := by
    exact prob_mem_edgeSet (n := n) (p := p) hd
  by_cases h1 : s = 1
  · subst h1
    have : {G : Graph n | (if G.Adj u v then 1 else 0 : ℤ) = 1} = {G | G.Adj u v} := by
      ext G
      by_cases hG : G.Adj u v <;> simp [hG]
    rw [this, hadj]
    exact le_max_left _ _
  by_cases h0 : s = 0
  · subst h0
    have : {G : Graph n | (if G.Adj u v then 1 else 0 : ℤ) = 0} = {G | G.Adj u v}ᶜ := by
      ext G
      by_cases hG : G.Adj u v <;> simp [hG]
    rw [this, prob_compl, hadj]
    exact le_max_right _ _
  have : {G : Graph n | (if G.Adj u v then 1 else 0 : ℤ) = s} = ∅ := by
    ext G
    by_cases hG : G.Adj u v
    · simp only [hG, ite_true, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => h1 h.symm
    · simp only [hG, ite_false, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => h0 h.symm
  rw [this, prob_empty]
  exact hp0.trans (le_max_left _ _)

end GraphLinear.Random
