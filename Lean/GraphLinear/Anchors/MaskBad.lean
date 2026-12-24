import GraphLinear.Anchors.MaskBound

/-!
# The mask property fails rarely (`anchors lem::tree`, part 1)

A pair of disjoint sets of at least `k` vertices each is a colouring of the vertices with three
colours; the union bound over the at most `3^n` colourings and the probability `(1 - β)^(k k)`
that no pair between the two sets is masked give `mask_bad_le`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- **`lem::tree` part 1, step T1** (union bound over the at most `3^n` pairs of disjoint
sets): the mask property fails with probability at most `3^n (1 - β)^(k²)`. -/
theorem mask_bad_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (k : ℕ) :
    hetProb (fun _ : Sym2 (Fin n) => β) {M | ¬ MaskGood k M} ≤ 3 ^ n * (1 - β) ^ (k * k) := by
  have hpe : IsProbs (fun _ : Sym2 (Fin n) => β) := fun _ _ => ⟨h0, h1⟩
  have hb : 0 ≤ 1 - β := sub_nonneg.2 h1
  -- a pair of disjoint sets is a colouring of the vertices with three colours
  let X : (Fin n → Fin 3) → Finset (Fin n) := fun f => univ.filter fun v => f v = 0
  let Y : (Fin n → Fin 3) → Finset (Fin n) := fun f => univ.filter fun v => f v = 1
  have hXY : ∀ f, Disjoint (X f) (Y f) := by
    intro f
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [X, Y, mem_filter, mem_univ, true_and] at hv hv'
    rw [hv] at hv'
    exact absurd hv' (by decide)
  have hsub : {M : Graph n | ¬ MaskGood k M} ⊆
      ⋃ f ∈ (univ : Finset (Fin n → Fin 3)).filter (fun f => k ≤ #(X f) ∧ k ≤ #(Y f)),
        {M | ∀ x ∈ X f, ∀ y ∈ Y f, ¬ M.Adj x y} := by
    intro M hM
    simp only [MaskGood, not_forall, not_exists, not_and] at hM
    obtain ⟨X₀, Y₀, hd, hX, hY, hno⟩ := hM
    refine Set.mem_iUnion₂.2 ⟨fun v => if v ∈ X₀ then 0 else if v ∈ Y₀ then 1 else 2, ?_, ?_⟩
    · have eX : X (fun v => if v ∈ X₀ then 0 else if v ∈ Y₀ then 1 else 2) = X₀ := by
        ext v
        simp only [X, mem_filter, mem_univ, true_and]
        by_cases h : v ∈ X₀
        · simp [h]
        · by_cases h' : v ∈ Y₀ <;> simp [h, h']
      have eY : Y (fun v => if v ∈ X₀ then 0 else if v ∈ Y₀ then 1 else 2) = Y₀ := by
        ext v
        simp only [Y, mem_filter, mem_univ, true_and]
        by_cases h : v ∈ X₀
        · have h' : v ∉ Y₀ := Finset.disjoint_left.1 hd h
          simp [h, h']
        · by_cases h' : v ∈ Y₀ <;> simp [h, h']
      rw [mem_filter, eX, eY]
      exact ⟨mem_univ _, hX, hY⟩
    · have eX : X (fun v => if v ∈ X₀ then 0 else if v ∈ Y₀ then 1 else 2) = X₀ := by
        ext v
        simp only [X, mem_filter, mem_univ, true_and]
        by_cases h : v ∈ X₀
        · simp [h]
        · by_cases h' : v ∈ Y₀ <;> simp [h, h']
      have eY : Y (fun v => if v ∈ X₀ then 0 else if v ∈ Y₀ then 1 else 2) = Y₀ := by
        ext v
        simp only [Y, mem_filter, mem_univ, true_and]
        by_cases h : v ∈ X₀
        · have h' : v ∉ Y₀ := Finset.disjoint_left.1 hd h
          simp [h, h']
        · by_cases h' : v ∈ Y₀ <;> simp [h, h']
      show ∀ x ∈ X _, ∀ y ∈ Y _, ¬ M.Adj x y
      rw [eX, eY]
      exact hno
  refine (hetProb_mono hpe hsub).trans ((hetProb_biUnion_le hpe _ _).trans ?_)
  have hterm : ∀ f ∈ (univ : Finset (Fin n → Fin 3)).filter
      (fun f => k ≤ #(X f) ∧ k ≤ #(Y f)),
      hetProb (fun _ : Sym2 (Fin n) => β) {M | ∀ x ∈ X f, ∀ y ∈ Y f, ¬ M.Adj x y} ≤
        (1 - β) ^ (k * k) := by
    intro f hf
    rw [mem_filter] at hf
    rw [prob_no_pair β (hXY f)]
    exact pow_le_pow_of_le_one hb (by linarith) (Nat.mul_le_mul hf.2.1 hf.2.2)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb _)
  have hc : #((univ : Finset (Fin n → Fin 3)).filter (fun f => k ≤ #(X f) ∧ k ≤ #(Y f))) ≤
      3 ^ n := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp
  exact_mod_cast hc

end Anchors

end GraphLinear
