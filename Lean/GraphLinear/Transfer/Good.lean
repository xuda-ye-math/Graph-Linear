import GraphLinear.Anchors.MaskBad
import GraphLinear.Anchors.MaskComponent
import GraphLinear.Transfer.Choice

/-!
# Good choices (`anchors prop::transfer`, steps X2, X3)

The mask property fails with probability at most `3^n e^(-β k²)` (`mask_bound`); under it, the
bipartite mask between the names of the two sides has a connected piece that misses fewer than
`k` names of each side (`exists_component`), so a successful naming gives a good choice
(`good_of_mask`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open Anchors (Bits graphOf layerGraph layerPos graphOf_adj_congr MaskGood)
open scoped Classical

variable {n : ℕ}

/-- `anchors lem::tree`, part 1, for the transfer (the simultaneous mask bound): the mask
property with the threshold `k` fails with probability at most `3^n e^(-β k²)`. -/
theorem mask_bound {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (α : ℝ) (pe : Sym2 (Fin n) → ℝ) (k : ℕ) :
    prob (Anchors.rates α β pe) {y : Bits n | ¬ MaskGood k (layerGraph Layer.mask y)} ≤
      (3 : ℝ) ^ n * exp (-β * (k : ℝ) ^ 2) := by
  rw [show {y : Bits n | ¬ MaskGood k (layerGraph Layer.mask y)} =
    {y : Bits n | layerGraph Layer.mask y ∈ {M : Graph n | ¬ MaskGood k M}} from rfl,
    Anchors.prob_mask]
  refine (Anchors.mask_bad_le h0 h1 k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc (1 - β) ^ (k * k) ≤ exp (-β) ^ (k * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-β)]) _
    _ = exp (-β * (k : ℝ) ^ 2) := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring

/-- `anchors lem::tree`, part 1, for the transfer (deterministic): under the mask property,
between two disjoint sets of at least `4 k` vertices the bipartite mask has a connected piece
missing fewer than `k` vertices of each. (For `k = 0` the mask property is false.) -/
theorem exists_component {k : ℕ} {M : Graph n} (hM : MaskGood k M) {X Y : Finset (Fin n)}
    (hXY : Disjoint X Y) (hX : 4 * k ≤ #X) (hY : 4 * k ≤ #Y) :
    ∃ C ⊆ X ∪ Y, (∀ a ∈ C, ∀ b ∈ C, (treeGraph (bip M X Y) C).Reachable a b) ∧
      #(X \ C) < k ∧ #(Y \ C) < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    obtain ⟨x, hx, -⟩ := hM ∅ ∅ (Finset.disjoint_empty_left _) (Nat.zero_le _) (Nat.zero_le _)
    exact Finset.notMem_empty x hx
  · obtain ⟨H, hH, τ, hτ, hconn, hXτ, hYτ⟩ := Anchors.exists_component hM hk hXY hX hY
    refine ⟨τ, hτ, fun a ha b hb => ?_, hXτ, hYτ⟩
    have hle : H ≤ treeGraph (bip M X Y) τ := by
      intro u v huv
      have h1 := hH huv
      obtain ⟨hu, hv⟩ := hconn.2.1 u v huv
      have h2 := Anchors.crossBlock_adj_iff.1 h1.2
      rw [treeGraph, SimpleGraph.fromRel_adj]
      refine ⟨H.ne_of_adj huv, Or.inl ⟨?_, hu, hv⟩⟩
      rw [bip, SimpleGraph.fromRel_adj]
      refine ⟨H.ne_of_adj huv, ?_⟩
      rcases h2.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨hx, hy, h1.1⟩
      · exact Or.inr ⟨hx, hy, h1.1.symm⟩
    exact (hconn.2.2 a ha b hb).mono hle

/-- Step X3: if the naming succeeds and the mask has the mask property, the choice is good
(each side has at least `η n / 4 ≥ 4 k` names, `Naming.sides_names_card`). -/
theorem good_of_mask {y : Bits n} {I : Residual.Input n}
    (h : Naming.sides (graphOf y) = some I) (hm : MaskGood (kMask n) (layerGraph Layer.mask y)) :
    choice y ∈ Good (kMask n) := by
  have hinp : (choice y).inp = I := by
    show (Naming.sides (graphOf y)).getD _ = I
    rw [h]
    rfl
  have hcard := (Naming.sides_names_card h).2
  have hnames : ∀ i, namesOf (Naming.sideOf (graphOf y)) I i =
      (Naming.sideSet (graphOf y) i).filter (· ∈ I.names) := by
    intro i
    ext v
    simp only [namesOf, Naming.sideSet, mem_filter, mem_univ, true_and]
    exact and_comm
  have hk : ∀ i < 2, 4 * kMask n ≤ #(namesOf (Naming.sideOf (graphOf y)) I i) := by
    intro i hi
    have h1 := hcard i hi
    rw [← hnames i] at h1
    have h2 : kMask n * (16 * Naming.etaInv) ≤ n := Nat.div_mul_le_self _ _
    have he := Naming.etaInv_pos
    by_contra hlt
    have h3 : 4 * Naming.etaInv * (#(namesOf (Naming.sideOf (graphOf y)) I i) + 1) ≤
        4 * Naming.etaInv * (4 * kMask n) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [h1, h2, h3, he]
  have hdisj : Disjoint (namesOf (Naming.sideOf (graphOf y)) I 0)
      (namesOf (Naming.sideOf (graphOf y)) I 1) := by
    rw [disjoint_left]
    intro v h0 h1
    have a := (mem_filter.1 h0).2.2
    have b := (mem_filter.1 h1).2.2
    omega
  obtain ⟨C, hCsub, hconn, hX, hY⟩ :=
    exists_component hm hdisj (hk 0 (by norm_num)) (hk 1 (by norm_num))
  have hmask : (choice y).mask =
      bip (layerGraph Layer.mask y) (namesOf (Naming.sideOf (graphOf y)) I 0)
      (namesOf (Naming.sideOf (graphOf y)) I 1) := by
    show bip (layerGraph Layer.mask y) (namesOf _ ((Naming.sides (graphOf y)).getD _) 0) _ = _
    rw [h]
    rfl
  refine ⟨⟨y, rfl⟩, ?_, C, ?_, ?_, ?_⟩
  · show (Naming.sides (graphOf y)).isSome = true
    rw [h]
    rfl
  · rw [hinp]
    exact hCsub
  · rw [hmask]
    exact hconn
  · intro i hi
    rw [hinp]
    interval_cases i
    · exact hX
    · exact hY

end Transfer

end GraphLinear
