import GraphLinear.Pairing.Config

/-!
# The switching of a pairing

The switching of `pairing lem::simple` re-pairs two edges `x σx` and `a σa` of a pairing `σ` into
`x a` and `σx σa`. It is the conjugate of `σ` by the transposition of `σ x` and `a`, so it is again
a pairing, and the original pairing is recovered from the switched one and the two half-edges `x`
and `σ x` (`switch_switch`). Hence if every pairing with between `1` and `k + 1` defects can be
switched to one with fewer defects, the set `S_k` of pairings with at most `k` defects satisfies
`|S_(k+1)| ≤ |S_0| + M² |S_k|`, where `M` is the number of half-edges
(`card_le_succ_of_switch`).
-/

namespace GraphLinear.Pairing

open Finset

section Switch

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- The value of a conjugate pairing. -/
theorem conj_apply (τ : Equiv.Perm α) (σ : Pairing α) (z : α) :
    (conj τ σ).1 z = τ (σ.1 (τ⁻¹ z)) := rfl

omit [DecidableEq α] in
/-- Conjugating twice by an involution gives back the pairing. -/
theorem conj_conj_of_mul_self {τ : Equiv.Perm α} (hτ : τ * τ = 1) (σ : Pairing α) :
    conj τ (conj τ σ) = σ := by
  have hinv : τ⁻¹ = τ := (eq_inv_of_mul_eq_one_left hτ).symm
  refine Subtype.ext (Equiv.ext fun z => ?_)
  simp only [conj_apply, hinv]
  rw [← Equiv.Perm.mul_apply τ τ, hτ, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply τ τ, hτ,
    Equiv.Perm.one_apply]

/-- Conjugating by the transposition of the two half-edges of an edge does not change the
pairing. -/
theorem conj_swap_partner (σ : Pairing α) (x : α) : conj (Equiv.swap (σ.1 x) x) σ = σ := by
  have hxx : σ.1 (σ.1 x) = x := (σ.2 x).1
  have hne : σ.1 x ≠ x := (σ.2 x).2
  refine Subtype.ext (Equiv.ext fun z => ?_)
  rw [conj_apply, Equiv.swap_inv]
  by_cases hz1 : z = x
  · subst hz1
    rw [Equiv.swap_apply_right, hxx, Equiv.swap_apply_right]
  by_cases hz2 : z = σ.1 x
  · subst hz2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, hxx]
  rw [Equiv.swap_apply_of_ne_of_ne hz2 hz1]
  have h1 : σ.1 z ≠ σ.1 x := fun h => hz1 (σ.1.injective h)
  have h2 : σ.1 z ≠ x := fun h => hz2 (by rw [← h, (σ.2 z).1])
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The switching of `σ` at `x` and `a`: the conjugate of `σ` by the transposition of `σ x` and
`a`. When `x`, `σ x`, `a`, `σ a` are distinct it matches `x` with `a` and `σ x` with `σ a`, and it
agrees with `σ` elsewhere. -/
def switch (σ : Pairing α) (x a : α) : Pairing α := conj (Equiv.swap (σ.1 x) a) σ

/-- The switching of `σ` at `x` and `a ≠ x` matches `x` with `a`. -/
theorem switch_apply_self {σ : Pairing α} {x a : α} (hxa : x ≠ a) : (switch σ x a).1 x = a := by
  have hne : x ≠ σ.1 x := fun h => (σ.2 x).2 h.symm
  rw [switch, conj_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hne hxa,
    Equiv.swap_apply_left]

/-- A pairing is recovered from its switching at `x` and `a` and the half-edges `x` and `σ x`. -/
theorem switch_switch (σ : Pairing α) (x a : α) : switch (switch σ x a) x (σ.1 x) = σ := by
  by_cases hxa : x = a
  · subst hxa
    have h1 : switch σ x x = σ := conj_swap_partner σ x
    rw [h1, switch, Equiv.swap_self]
    exact Subtype.ext (Equiv.ext fun z => rfl)
  · rw [switch, switch_apply_self hxa, Equiv.swap_comm, switch]
    exact conj_conj_of_mul_self (Equiv.swap_mul_self _ _) σ

/-- The counting step of the switching: if every pairing `σ` with `0 < f σ ≤ k + 1` has a
switching with a smaller value of `f`, then `|{f ≤ k + 1}| ≤ |{f = 0}| + |α|² |{f ≤ k}|` (the
switched pairing together with `x` and `σ x` determines `σ`). -/
theorem card_le_succ_of_switch [Fintype α] (f : Pairing α → ℕ) {k : ℕ}
    (h : ∀ σ : Pairing α, 0 < f σ → f σ ≤ k + 1 → ∃ x a, f (switch σ x a) < f σ) :
    #(univ.filter fun σ : Pairing α => f σ ≤ k + 1) ≤
      #(univ.filter fun σ : Pairing α => f σ = 0) +
        Fintype.card α ^ 2 * #(univ.filter fun σ : Pairing α => f σ ≤ k) := by
  classical
  set T := univ.filter fun σ : Pairing α => 0 < f σ ∧ f σ ≤ k + 1 with hT
  have hsplit : univ.filter (fun σ : Pairing α => f σ ≤ k + 1) ⊆
      univ.filter (fun σ : Pairing α => f σ = 0) ∪ T := by
    intro σ hσ
    simp only [hT, mem_union, mem_filter, mem_univ, true_and] at hσ ⊢
    omega
  have hTle : #T ≤ Fintype.card α ^ 2 * #(univ.filter fun σ : Pairing α => f σ ≤ k) := by
    rcases isEmpty_or_nonempty α with hα | hα
    · have : T = ∅ := eq_empty_of_forall_notMem fun σ hσ => by
        obtain ⟨x, -⟩ := h σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2
        exact hα.false x
      rw [this, card_empty]
      exact Nat.zero_le _
    have hc : ∀ σ ∈ T, ∃ xa : α × α, f (switch σ xa.1 xa.2) < f σ := fun σ hσ => by
      obtain ⟨x, a, hxa⟩ := h σ (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2
      exact ⟨(x, a), hxa⟩
    choose! g hg using hc
    set F : Pairing α → Pairing α × α × α :=
      fun σ => (switch σ (g σ).1 (g σ).2, (g σ).1, σ.1 (g σ).1) with hF
    have hinj : Set.InjOn F T := by
      intro σ₁ _ σ₂ _ heq
      simp only [hF, Prod.mk.injEq] at heq
      obtain ⟨e1, e2, e3⟩ := heq
      calc σ₁ = switch (switch σ₁ (g σ₁).1 (g σ₁).2) (g σ₁).1 (σ₁.1 (g σ₁).1) :=
            (switch_switch _ _ _).symm
        _ = switch (switch σ₂ (g σ₂).1 (g σ₂).2) (g σ₂).1 (σ₂.1 (g σ₂).1) := by
            rw [e1, e3, e2]
        _ = σ₂ := switch_switch _ _ _
    set S : Finset (Pairing α × α × α) :=
      (univ.filter fun σ : Pairing α => f σ ≤ k) ×ˢ ((univ : Finset α) ×ˢ (univ : Finset α))
      with hS
    have hmaps : Set.MapsTo F T S := by
      intro σ hσ
      have h1 := hg σ hσ
      have h2 := (mem_filter.mp hσ).2.2
      simp only [hS, hF, mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true]
      omega
    have h3 := card_le_card_of_injOn F hmaps hinj
    rw [card_product, card_product, card_univ] at h3
    rw [sq]
    linarith
  calc #(univ.filter fun σ : Pairing α => f σ ≤ k + 1)
      ≤ #(univ.filter (fun σ : Pairing α => f σ = 0) ∪ T) := card_le_card hsplit
    _ ≤ #(univ.filter fun σ : Pairing α => f σ = 0) + #T := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hTle _

end Switch

/-- The switching inequality for the defects of the configuration model on `d`, with
`M = ∑_v d_v` half-edges. -/
theorem card_defects_le_succ_of_switch {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {k : ℕ} (h : ∀ σ : Pairing (Half d), 0 < defects σ → defects σ ≤ k + 1 →
      ∃ x a, defects (switch σ x a) < defects σ) :
    #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k + 1) ≤
      #(univ.filter fun σ : Pairing (Half d) => defects σ = 0) +
        (∑ v, d v) ^ 2 * #(univ.filter fun σ : Pairing (Half d) => defects σ ≤ k) := by
  have hcard : Fintype.card (Half d) = ∑ v, d v := by
    rw [Fintype.card_sigma]
    simp
  rw [← hcard]
  exact card_le_succ_of_switch defects h

end GraphLinear.Pairing
