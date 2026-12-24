import GraphLinear.Refine.ClassSize

/-!
# Separating two vertices by their edges to the degree classes

Fix distinct vertices `x`, `y` and a labelling `κ` of the other vertices by natural numbers
(the classes of `κ`). The signed sums `∑_{u ∈ B} (1{xu ∈ E} - 1{yu ∈ E})` of the classes `B` of
`κ` depend on disjoint sets of pairs, so in `G(n, p)` they are independent. Each one vanishes
with probability at most `max p (1 - p)`: fixing every pair but `x u₀` for one `u₀ ∈ B`, the
sum vanishes only if the edge indicator of `x u₀` takes one prescribed value. Hence all of them
vanish with probability at most `max p (1 - p) ^ r`, where `r` is the number of classes.

Exposing the pairs outside `{x, y} × (V - {x, y})` fixes the degree classes of `G - {x, y}`. On
the event that every class has fewer than `t` vertices there are at least `(n - 2) / t` classes,
and by exact cancellation two vertices with equal colours after two rounds make every signed sum
vanish. This bounds the probability that `x` and `y` have the same colour after two rounds
(refinement prop::two_rounds, steps 2 and 3).
-/

namespace GraphLinear.Refine

open Finset GraphLinear.Random

variable {n : ℕ} {p : ℝ} {x y : Fin n}

/-! ### The blocks of pairs at `x` and `y` -/

/-- The block of the pairs from `x` and `y` to the vertices of the class `k` of `κ`. -/
def classBlock (x y : Fin n) (κ : Fin n → ℕ) (k : ℕ) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ u ∈ others x y, κ u = k ∧ (e = s(x, u) ∨ e = s(y, u))}

/-- The block of all pairs from `x` and `y` to the other vertices. -/
def pairBlock (x y : Fin n) : Graph n :=
  SimpleGraph.fromEdgeSet {e | ∃ u ∈ others x y, e = s(x, u) ∨ e = s(y, u)}

theorem classBlock_le_pairBlock (κ : Fin n → ℕ) (k : ℕ) :
    classBlock x y κ k ≤ pairBlock x y :=
  SimpleGraph.fromEdgeSet_mono fun _ ⟨u, hu, _, he⟩ => ⟨u, hu, he⟩

/-- A pair at `x` or `y` determines its other end among the other vertices. -/
theorem eq_of_pair_eq (hxy : x ≠ y) {u u' : Fin n} (hu : u ∈ others x y)
    {e : Sym2 (Fin n)} (he : e = s(x, u) ∨ e = s(y, u))
    (he' : e = s(x, u') ∨ e = s(y, u')) : u = u' := by
  rw [mem_others] at hu
  rcases he with rfl | rfl <;> rcases he' with h | h
  · exact Sym2.congr_right.mp h
  · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 hxy
    · exact absurd h2 hu.2
  · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1.symm hxy
    · exact absurd h2 hu.1
  · exact Sym2.congr_right.mp h

/-- The blocks of different classes are disjoint. -/
theorem disjoint_classBlock (hxy : x ≠ y) (κ : Fin n → ℕ) {k k' : ℕ} (hk : k ≠ k') :
    Disjoint (classBlock x y κ k) (classBlock x y κ k') := by
  rw [← SimpleGraph.disjoint_edgeSet, classBlock, classBlock, SimpleGraph.edgeSet_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet]
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨⟨u, hu, hκ, hue⟩, -⟩ := he
  obtain ⟨⟨u', -, hκ', hue'⟩, -⟩ := he'
  exact hk (hκ ▸ hκ' ▸ congrArg κ (eq_of_pair_eq hxy hu hue hue'))

/-- The pairs among the other vertices lie outside the block at `x` and `y`. -/
theorem compl_pairBlock_adj {u w : Fin n} (hu : u ∈ others x y) (hw : w ∈ others x y)
    (huw : u ≠ w) : (pairBlock x y)ᶜ.Adj u w := by
  rw [SimpleGraph.compl_adj, pairBlock, SimpleGraph.fromEdgeSet_adj]
  rw [mem_others] at hu hw
  refine ⟨huw, fun ⟨⟨v, _, he⟩, _⟩ => ?_⟩
  rcases he with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hu.1 h1
  · exact hw.1 h2
  · exact hu.2 h1
  · exact hw.2 h2

/-- The degree in `G - {x, y}` of a vertex other than `x`, `y` does not depend on the pairs at
`x` and `y`. -/
theorem degOff_inf_compl_pairBlock (G : Graph n) {u : Fin n} (hu : u ∈ others x y) :
    degOff (G ⊓ (pairBlock x y)ᶜ) x y u = degOff G x y u :=
  (determinedBy_nbrCount (fun _ hw huw => compl_pairBlock_adj hu hw huw) id).apply_inf G

/-! ### Independence of the signed sums -/

/-- The edge indicator depends only on the adjacency of the pair. -/
theorem edgeInd_congr {G H : Graph n} {a b : Fin n} (h : G.Adj a b ↔ H.Adj a b) :
    edgeInd G a b = edgeInd H a b := by
  by_cases hG : G.Adj a b
  · simp [edgeInd, hG, h.mp hG]
  · simp [edgeInd, hG, mt h.mpr hG]

/-- The signed sum of a class depends only on the labels of the other vertices. -/
theorem classSum_congr (G : Graph n) {κ κ' : Fin n → ℕ} (h : ∀ u ∈ others x y, κ u = κ' u)
    (k : ℕ) : classSum G x y κ k = classSum G x y κ' k := by
  rw [classSum, classSum, filter_congr fun u hu => by rw [h u hu]]

/-- The signed sum of the class `k` is determined by the block of the class. -/
theorem determinedBy_classSum (κ : Fin n → ℕ) (k : ℕ) :
    DeterminedBy (classBlock x y κ k) (fun G => classSum G x y κ k) := by
  refine determinedBy_of_adj fun G H h => sum_congr rfl fun u hu => ?_
  obtain ⟨hu, hκ⟩ := mem_filter.mp hu
  have hu' := mem_others.mp hu
  rw [edgeInd_congr (h x u ?_), edgeInd_congr (h y u ?_)]
  · rw [classBlock, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨u, hu, hκ, Or.inr rfl⟩, Ne.symm hu'.2⟩
  · rw [classBlock, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨u, hu, hκ, Or.inl rfl⟩, Ne.symm hu'.1⟩

/-- A nonempty class has a vanishing signed sum with probability at most `max p (1 - p)`. -/
theorem prob_classSum_eq_zero_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hxy : x ≠ y) (κ : Fin n → ℕ)
    {u₀ : Fin n} (hu₀ : u₀ ∈ others x y) :
    prob n p {G | classSum G x y κ (κ u₀) = 0} ≤ max p (1 - p) := by
  have hu₀' := mem_others.mp hu₀
  set B := (others x y).filter (κ · = κ u₀)
  have hB : u₀ ∈ B := mem_filter.mpr ⟨hu₀, rfl⟩
  set K : Graph n := SimpleGraph.fromEdgeSet {s(x, u₀)}
  set R : Graph n → ℤ := fun G =>
    -edgeInd G y u₀ + ∑ u ∈ B.erase u₀, (edgeInd G x u - edgeInd G y u)
  have hsum : ∀ G, classSum G x y κ (κ u₀) = edgeInd G x u₀ + R G := by
    intro G
    rw [classSum, ← add_sum_erase _ _ hB]
    ring
  have hK : ∀ {a b : Fin n}, a ≠ b → s(a, b) ≠ s(x, u₀) → Kᶜ.Adj a b := by
    intro a b hab he
    rw [SimpleGraph.compl_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨hab, fun ⟨h, _⟩ => he h⟩
  have hZ : DeterminedBy K (fun G => edgeInd G x u₀) := by
    refine determinedBy_of_adj fun G H h => edgeInd_congr (h x u₀ ?_)
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨rfl, Ne.symm hu₀'.1⟩
  have hR : DeterminedBy Kᶜ R := by
    refine determinedBy_of_adj fun G H h => ?_
    have hy : edgeInd G y u₀ = edgeInd H y u₀ := by
      refine edgeInd_congr (h y u₀ (hK (Ne.symm hu₀'.2) fun he => ?_))
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hxy h1.symm
      · exact hu₀'.2 h1.symm
    simp only [R, hy]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hne, huB⟩ := mem_erase.mp hu
    have hu' := mem_others.mp (mem_filter.mp huB).1
    rw [edgeInd_congr (h x u (hK (Ne.symm hu'.1) fun he => hne (Sym2.congr_right.mp he))),
      edgeInd_congr (h y u (hK (Ne.symm hu'.2) fun he => ?_))]
    rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hxy h1.symm
    · exact hu'.1 h2
  have := prob_add_eq_le hp0 hp1 hZ hR
    (fun s => prob_edgeInd_eq_le hp0 (Ne.symm hu₀'.1) s) 0
  simp only [← hsum] at this
  exact this

/-- The signed sums of all classes of `κ` vanish with probability at most
`max p (1 - p) ^ r`, where `r` is the number of classes. -/
theorem expect_prod_classSum_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hxy : x ≠ y) (κ : Fin n → ℕ) :
    expect n p (fun G => ∏ k ∈ (others x y).image κ,
      if classSum G x y κ k = 0 then (1 : ℝ) else 0) ≤
        max p (1 - p) ^ #((others x y).image κ) := by
  rw [expect_prod_of_disjoint _ (classBlock x y κ)
    (fun k _ k' _ hk => disjoint_classBlock hxy κ hk)
    (fun k G => if classSum G x y κ k = 0 then (1 : ℝ) else 0) fun k _ =>
      (determinedBy_classSum κ k).comp fun z : ℤ => if z = 0 then (1 : ℝ) else 0,
    ← prod_const]
  refine prod_le_prod₀ (fun k _ => expect_nonneg hp0 hp1 fun H => ?_) (fun k hk => ?_)
  · split_ifs <;> norm_num
  · obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hk
    rw [← prob_setOf_eq_expect]
    exact prob_classSum_eq_zero_le hp0 hp1 hxy κ hu₀

/-! ### Two vertices with equal colours after two rounds -/

/-- Every degree class of `G - {x, y}` has fewer than `t` vertices. -/
def SmallClasses (G : Graph n) (x y : Fin n) (t : ℕ) : Prop :=
  ∀ k, #((others x y).filter (degOff G x y · = k)) < t

/-- If every class of a labelling of the other vertices has fewer than `t` vertices, there are
at least `(n - 2) / t` classes. -/
theorem card_others_le_mul_card_image (hxy : x ≠ y) {κ : Fin n → ℕ} {t : ℕ}
    (h : ∀ k, #((others x y).filter (κ · = k)) < t) :
    n - 2 ≤ t * #((others x y).image κ) := by
  rw [← card_others hxy]
  exact card_le_mul_card_image _ t fun k _ => (h k).le

/-- Two distinct vertices have the same colour after two rounds with probability at most
`P(some degree class of G - {x, y} has at least t vertices) + max p (1 - p) ^ r` whenever
`t r ≤ n - 2`; the first term is bounded by `n * choose (n - 2) t * β ^ t` with
`β = 2 / √((n - 2 - t) p (1 - p))`. -/
theorem prob_rounds_two_eq_le (hp0 : 0 < p) (hp1 : p < 1) (hxy : x ≠ y) {t r : ℕ}
    (ht : 1 ≤ t) (htn : t + 3 ≤ n) (hr : t * r ≤ n - 2) :
    prob n p {G | rounds G 2 x = rounds G 2 y} ≤
      n * ((n - 2).choose t * (2 / √((n - 2 - t : ℕ) * p * (1 - p))) ^ t) +
        max p (1 - p) ^ r := by
  classical
  set K := pairBlock x y
  have hρ0 : 0 ≤ max p (1 - p) := le_max_of_le_left hp0.le
  have hρ1 : max p (1 - p) ≤ 1 := max_le hp1.le (by linarith)
  have hsub : {G : Graph n | rounds G 2 x = rounds G 2 y} ⊆
      {G | ∃ k, t ≤ #((others x y).filter (degOff G x y · = k))} ∪
        {G | SmallClasses G x y t ∧ ∀ k, classSum G x y (degOff G x y) k = 0} := by
    intro G hG
    by_cases hB : ∃ k, t ≤ #((others x y).filter (degOff G x y · = k))
    · exact Or.inl hB
    · push Not at hB
      exact Or.inr ⟨hB, classSum_degOff_eq_zero hxy hG⟩
  refine (prob_mono hp0.le hp1.le hsub).trans ((prob_union_le hp0.le hp1.le _ _).trans
    (add_le_add (prob_exists_large_class_le hp0 hp1 hxy ht htn) ?_))
  have hdeg : ∀ G : Graph n, ∀ u ∈ others x y, degOff (G ⊓ Kᶜ) x y u = degOff G x y u :=
    fun G u hu => degOff_inf_compl_pairBlock G hu
  have hsmall : ∀ G : Graph n, SmallClasses (G ⊓ Kᶜ) x y t ↔ SmallClasses G x y t := by
    intro G
    simp only [SmallClasses]
    refine forall_congr' fun k => ?_
    rw [filter_congr fun u hu => by rw [hdeg G u hu]]
  have himage : ∀ G : Graph n,
      (others x y).image (degOff (G ⊓ Kᶜ) x y) = (others x y).image (degOff G x y) :=
    fun G => image_congr fun u hu => hdeg G u hu
  set ψ : Graph n → Graph n → ℝ := fun A G => if SmallClasses A x y t then
    ∏ k ∈ (others x y).image (degOff A x y),
      (if classSum G x y (degOff A x y) k = 0 then 1 else 0) else 0 with hψ
  have hpt : ∀ G : Graph n,
      (if SmallClasses G x y t ∧ ∀ k, classSum G x y (degOff G x y) k = 0 then (1 : ℝ)
        else 0) ≤ ψ (G ⊓ Kᶜ) G := by
    intro G
    rw [hψ]
    beta_reduce
    rw [hsmall G, himage G]
    split_ifs with h1 h2 h2
    · refine le_of_eq (prod_eq_one fun k _ => ?_).symm
      rw [classSum_congr G (fun u hu => hdeg G u hu), ite_eq_left (h1.2 k)]
    · exact absurd h1.1 h2
    · exact prod_nonneg fun k _ => by split_ifs <;> norm_num
    · exact le_rfl
  rw [prob_setOf_eq_expect]
  refine (expect_mono hp0.le hp1.le hpt).trans ?_
  refine expect_comp_le (φ := fun G => G ⊓ Kᶜ) (ψ := ψ) hp0.le hp1.le (fun G H h => h)
    (fun A => ?_) (fun G => ?_)
  · by_cases hA : SmallClasses A x y t
    · have : ψ A = fun G => ∏ k ∈ (others x y).image (degOff A x y),
          (if classSum G x y (degOff A x y) k = 0 then (1 : ℝ) else 0) := by
        rw [hψ]
        simp only [hA, ↓reduceIte]
      rw [this]
      exact determinedBy_prod _ fun k _ =>
        (((determinedBy_classSum (degOff A x y) k).comp
          fun z : ℤ => if z = 0 then (1 : ℝ) else 0)).mono (classBlock_le_pairBlock _ _)
    · have : ψ A = fun _ => 0 := by
        rw [hψ]
        simp only [hA, ↓reduceIte]
      rw [this]
      exact determinedBy_const K 0
  · by_cases hA : SmallClasses (G ⊓ Kᶜ) x y t
    · have : ψ (G ⊓ Kᶜ) = fun H => ∏ k ∈ (others x y).image (degOff (G ⊓ Kᶜ) x y),
          (if classSum H x y (degOff (G ⊓ Kᶜ) x y) k = 0 then (1 : ℝ) else 0) := by
        rw [hψ]
        simp only [hA, ↓reduceIte]
      rw [this]
      refine (expect_prod_classSum_le hp0.le hp1.le hxy _).trans
        (pow_le_pow_of_le_one hρ0 hρ1 ?_)
      exact Nat.le_of_mul_le_mul_left (hr.trans (card_others_le_mul_card_image hxy hA)) ht
    · have : ψ (G ⊓ Kᶜ) = fun _ => 0 := by
        rw [hψ]
        simp only [hA, ↓reduceIte]
      rw [this, expect_const]
      exact pow_nonneg hρ0 _

end GraphLinear.Refine
