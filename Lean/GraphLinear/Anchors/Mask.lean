import GraphLinear.Anchors.Layers

/-!
# The mask and the parity events (`anchors lem::tree`)

The mask property `MaskGood k M`: every two disjoint sets of at least `k` vertices have a
masked pair between them; with `β = a / N`, `a k² ≥ 15 N²` and `n ≤ 4 N` the union bound
`3^n (1 - β)^(k²)` is at most `exp (-10 N)` (`mask_bad_exp`). `ConnectedOn H τ`: `H` is
connected with the vertex set `τ`. The parity event `Par S A` of a side (the vertices of `S` of
even degree in `G[S]` are those of `A`), the constraints outside a set `τ` (`ExtEv`), the event
that the pairs of `H` are masked (`MaskEv`), and the number `absorbConst` of the completions of
the fair bits of `H` (`anchors lem::tree`, part 2). The weight of an outcome does not depend on
its fair bits (`weight_fair_eq`).
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random Naming GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-- The mask property: every two disjoint sets of at least `k` vertices have a masked pair
between them. -/
def MaskGood (k : ℕ) (M : Graph n) : Prop :=
  ∀ X Y : Finset (Fin n), Disjoint X Y → k ≤ #X → k ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, M.Adj x y

/-- `H` is connected with the vertex set `τ`: `τ` is not empty, every edge of `H` joins two
vertices of `τ`, and any two vertices of `τ` are joined by a walk in `H`. (A tree is not needed
for the absorption: the whole connected part may be left free.) -/
def ConnectedOn (H : Graph n) (τ : Finset (Fin n)) : Prop :=
  τ.Nonempty ∧ (∀ u v, H.Adj u v → u ∈ τ ∧ v ∈ τ) ∧ ∀ u ∈ τ, ∀ v ∈ τ, H.Reachable u v

/-- The ends of an edge of a graph that is connected on `τ` lie in `τ`. -/
theorem ConnectedOn.mem_of_mem_edgeSet {H : Graph n} {τ : Finset (Fin n)} (hH : ConnectedOn H τ)
    {e : Sym2 (Fin n)} (h : e ∈ H.edgeSet) : ∀ u ∈ e, u ∈ τ := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at h
    intro u hu
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact (hH.2.1 _ _ h).1
    · exact (hH.2.1 _ _ h).2

/-- `lem::tree` part 1, the arithmetic of the mask bound ("`3^n exp (-a ε² s) ≤ exp (-10 s)`", with
`s = N`, `β = a / N`, `k ≥ ε N`, `a ε² ≥ 15 ≥ 10 + 4 ln 3`, `n ≤ 4 N`). -/
theorem mask_bad_exp {a : ℝ} {N k : ℕ} (hN : 1 ≤ N) (hn : n ≤ 4 * N) (ha1 : a ≤ N)
    (hk : 15 * (N : ℝ) ^ 2 ≤ a * (k : ℝ) ^ 2) :
    (3 : ℝ) ^ n * (1 - a / N) ^ (k * k) ≤ Real.exp (-10 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb1 : a / N ≤ 1 := (div_le_one hN0).2 ha1
  have h1 : (1 - a / N) ^ (k * k) ≤ Real.exp (-(15 * N)) := by
    have h2 : (1 - a / N) ^ (k * k) ≤ Real.exp (-(a / N)) ^ (k * k) :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h3 : 15 * (N : ℝ) ≤ a / N * (k : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
      nlinarith
    push_cast
    nlinarith
  have h4 : (3 : ℝ) ^ n ≤ Real.exp (5 * N) := by
    have h5 : (3 : ℝ) ^ n ≤ 3 ^ (4 * N) := pow_le_pow_right₀ (by norm_num) hn
    have h6 : (3 : ℝ) ^ (4 * N) = (81 : ℝ) ^ N := by
      rw [pow_mul]
      norm_num
    have h7 : (81 : ℝ) ≤ Real.exp 5 := by
      have h8 := Real.exp_one_gt_d9
      have h9 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h9]
      calc (81 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (3 : ℝ) ^ n ≤ 81 ^ N := h5.trans_eq h6
      _ ≤ Real.exp 5 ^ N := pow_le_pow_left₀ (by norm_num) h7 N
      _ = Real.exp (5 * N) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  calc (3 : ℝ) ^ n * (1 - a / N) ^ (k * k)
      ≤ Real.exp (5 * N) * Real.exp (-(15 * N)) :=
        mul_le_mul h4 h1 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = Real.exp (-10 * N) := by
      rw [← Real.exp_add]
      congr 1
      ring
/-- The parity event of a side: the vertices of `S` of even degree in `G[S]` are those of `A`
(for `A ⊆ S`: `Naming.sideA G S = A`). -/
def Par (S A : Finset (Fin n)) : Set (Graph n) :=
  {G | ∀ v ∈ S, (Even (nbrCount G S v) ↔ v ∈ A)}

/-- The parity event for the elementary outcomes. -/
def ParEv (S A : Finset (Fin n)) : Set (Bits n) := {y | graphOf y ∈ Par S A}

/-- The parity constraints at the vertices outside `τ`. -/
def ExtEv (S A τ : Finset (Fin n)) : Set (Bits n) :=
  {y | ∀ v ∈ S \ τ, (Even (nbrCount (graphOf y) S v) ↔ v ∈ A)}

/-- The pairs of `H` are masked. -/
def MaskEv (H : Graph n) : Set (Bits n) := {y | H ≤ layerGraph Layer.mask y}

/-- The event that the pairs of `H` are masked depends only on the mask. -/
theorem maskEv_detBy (H : Graph n) {s : Finset (Layer × Pair n)}
    (hs : ∀ z ∈ s, z.1 ≠ Layer.mask) :
    DetBy (↑s : Set (Layer × Pair n))ᶜ ((MaskEv H).indicator (1 : Bits n → ℝ)) := by
  intro x x' h
  have e : layerGraph Layer.mask x = layerGraph Layer.mask x' := by
    unfold layerGraph
    congr 1
    funext e
    exact h (Layer.mask, e) fun hmem => hs _ (Finset.mem_coe.1 hmem) rfl
  rw [show MaskEv H = {y | layerGraph Layer.mask y ∈ {M : Graph n | H ≤ M}} from rfl,
    indicator_preimage, indicator_preimage, e]

/-- The number of completions of the fair bits of `H`: `2^(|E(H)| + 1 - |τ|)` when the
prescription has even weight (`|S ∖ A|` even), and `0` otherwise. -/
noncomputable def absorbConst (H : Graph n) (τ S A : Finset (Fin n)) : ℝ :=
  if Even #(S \ A) then 2 ^ (H.edgeSet.ncard + 1 - #τ) else 0

theorem absorbConst_nonneg (H : Graph n) (τ S A : Finset (Fin n)) :
    0 ≤ absorbConst H τ S A := by
  unfold absorbConst
  split_ifs
  · positivity
  · exact le_rfl

/-- The weight of an elementary outcome does not depend on its fair bits. -/
theorem weight_fair_eq (α β : ℝ) (pe : Sym2 (Fin n) → ℝ) (H : Graph n) :
    DetBy (↑(layerPos Layer.fair H) : Set (Layer × Pair n))ᶜ (Trials.weight (rates α β pe)) := by
  intro x y hxy
  unfold Trials.weight
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : z ∈ layerPos Layer.fair H
  · obtain ⟨l, e⟩ := z
    have hl : l = Layer.fair := (mem_layerPos.1 hz).1
    subst hl
    rw [rates_fair]
    cases x (Layer.fair, e) <;> cases y (Layer.fair, e) <;> norm_num
  · rw [hxy z (by simpa using hz)]

end Anchors

end GraphLinear
