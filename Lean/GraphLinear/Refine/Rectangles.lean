import GraphLinear.Refine.Records

/-!
# Many flips together with equality of counts

refinement lem::rectangles. Let `P` be the endpoints of vertex-disjoint pairs and `W` the union
of pairwise disjoint column groups, `P ∩ W = ∅`, with `|P| ≥ γ n`, `|W| ≥ n / (2ℓ)` and group
sizes in `[n/z, 2n/z]` for a scale `ℓ⁶ ≤ z < n`. Uniformly over templates, under the flip law
at rate `q`, the event that all pair–group counts agree while at least `q |P| |W| / 2` pairs
across `P` and `W` are flipped has probability at most `exp(-γ D n log z / 32)` (the paper's
`exp(-δ D n ln z / 128)`).

The pairs across `P` and `W` are partitioned into the rectangles `{x, y} × g`. On one rectangle,
with `v = 2|g| q e^t`, the exponential moment of the flips on the equality event is at most
`e^v - v` when the template counts agree (a single flip breaks the equality) and at most
`e^v - 1` otherwise, both at most `e^{2v²}` for `v ≤ 1/2`. With `t = log z / 4` the product over
the disjoint rectangles and exponential Markov give the bound. The product over the
rectangles is the field of `RectSteps`.
-/

namespace GraphLinear.Refine

open Finset Real Scales GraphLinear.Random
open scoped symmDiff

variable {n : ℕ}

open Classical in
/-- The flips on the rectangle of the pair `(x, y)` and the group `g`: the pairs `{x, u}` and
`{y, u}` with `u ∈ g` on which `G` differs from the template `T`. -/
noncomputable def rectFlips (T G : Graph n) (x y : Fin n) (g : Finset (Fin n)) : ℕ :=
  #(g.filter (fun u => ¬ (G.Adj x u ↔ T.Adj x u))) +
    #(g.filter (fun u => ¬ (G.Adj y u ↔ T.Adj y u)))

/-- The joint event of lem::rectangles for given pairs and groups, with `P` the endpoints and `W`
the union of the groups: all pair–group counts agree and at least `q |P| |W| / 2` pairs across
`P` and `W` are flipped. -/
def RectEvent (T : Graph n) (prs : List (Fin n × Fin n)) (gs : List (Finset (Fin n))) :
    Set (Graph n) :=
  {G | (∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2) ∧
    flipRate n * #(endpoints prs) * #(groupUnion gs) / 2 ≤
      crossFlips T G (endpoints prs) (groupUnion gs)}

/-- lem::rectangles: without flips on the rectangle the counts are the template counts. -/
theorem rect_no_flip {T G : Graph n} {x y : Fin n} {g : Finset (Fin n)}
    (h0 : rectFlips T G x y g = 0) :
    nbrCount G g x = nbrCount T g x ∧ nbrCount G g y = nbrCount T g y := by
  classical
  rw [rectFlips, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff,
    filter_eq_empty_iff] at h0
  refine ⟨?_, ?_⟩
  · rw [nbrCount, nbrCount]
    congr 1
    exact filter_congr fun u hu => not_not.1 (h0.1 hu)
  · rw [nbrCount, nbrCount]
    congr 1
    exact filter_congr fun u hu => not_not.1 (h0.2 hu)

/-- lem::rectangles, the observation: if the template counts agree, a single flip on the
rectangle makes the counts differ. -/
theorem rect_one_flip {T G : Graph n} {x y : Fin n} {g : Finset (Fin n)}
    (hT : nbrCount T g x = nbrCount T g y) (h1 : rectFlips T G x y g = 1) :
    nbrCount G g x ≠ nbrCount G g y := by
  classical
  have key : ∀ a : Fin n, (nbrCount G g a : ℤ) - nbrCount T g a =
      ∑ u ∈ g.filter (fun u => ¬ (G.Adj a u ↔ T.Adj a u)),
        ((if G.Adj a u then 1 else 0) - (if T.Adj a u then 1 else 0)) := by
    intro a
    rw [nbrCount, nbrCount, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum,
      ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hG : G.Adj a u <;> by_cases hT : T.Adj a u <;> simp [hG, hT]
  have hsing : ∀ a : Fin n, #(g.filter (fun u => ¬ (G.Adj a u ↔ T.Adj a u))) = 1 →
      (nbrCount G g a : ℤ) - nbrCount T g a = 1 ∨
        (nbrCount G g a : ℤ) - nbrCount T g a = -1 := by
    intro a ha
    obtain ⟨u, hu⟩ := card_eq_one.1 ha
    rw [key a, hu, sum_singleton]
    have hu' : u ∈ g.filter (fun u => ¬ (G.Adj a u ↔ T.Adj a u)) := by
      rw [hu]
      exact mem_singleton_self u
    have := (mem_filter.1 hu').2
    by_cases hG : G.Adj a u <;> by_cases hT : T.Adj a u <;> simp_all
  have hzero : ∀ a : Fin n, #(g.filter (fun u => ¬ (G.Adj a u ↔ T.Adj a u))) = 0 →
      (nbrCount G g a : ℤ) - nbrCount T g a = 0 := by
    intro a ha
    rw [key a, card_eq_zero.1 ha, sum_empty]
  rw [rectFlips] at h1
  intro h
  have hT' : (nbrCount T g x : ℤ) = nbrCount T g y := by exact_mod_cast hT
  have h' : (nbrCount G g x : ℤ) = nbrCount G g y := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos #(g.filter (fun u => ¬ (G.Adj x u ↔ T.Adj x u))) with h0 | h0
  · have hy1 : #(g.filter (fun u => ¬ (G.Adj y u ↔ T.Adj y u))) = 1 := by omega
    have := hzero x h0
    rcases hsing y hy1 with h2 | h2 <;> omega
  · have hx1 : #(g.filter (fun u => ¬ (G.Adj x u ↔ T.Adj x u))) = 1 := by omega
    have hy0 : #(g.filter (fun u => ¬ (G.Adj y u ↔ T.Adj y u))) = 0 := by omega
    have := hzero y hy0
    rcases hsing x hx1 with h2 | h2 <;> omega

/-- The elementary inequalities `e^v - v ≤ e^{2v²}` and `e^v - 1 ≤ e^{2v²}` for
`0 ≤ v ≤ 1/2`. -/
theorem exp_sub_le_exp_two_mul_sq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) :
    exp v - v ≤ exp (2 * v ^ 2) ∧ exp v - 1 ≤ exp (2 * v ^ 2) := by
  have hv : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h := Real.abs_exp_sub_one_sub_id_le hv
  rw [abs_le] at h
  have e1 : v ^ 2 + 1 ≤ exp (v ^ 2) := Real.add_one_le_exp _
  have e2 : exp (v ^ 2) ≤ exp (2 * v ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  have e3 : 1 ≤ exp (2 * v ^ 2) := Real.one_le_exp (by positivity)
  constructor
  · linarith [h.2]
  · nlinarith [h.2]

/-- The endpoints of a pairing number twice the pairs. -/
theorem card_endpoints {prs : List (Fin n × Fin n)} (hprs : IsPairing prs) :
    #(endpoints prs) = 2 * prs.length := by
  rw [endpoints, List.toFinset_card_of_nodup hprs, length_flatMap_pairs]

/-- The union of a grouping has the total size of its groups. -/
theorem card_groupUnion {gs : List (Finset (Fin n))} (hgs : IsGrouping gs) :
    #(groupUnion gs) = (gs.map Finset.card).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [IsGrouping, List.pairwise_cons] at hgs
    have hd : Disjoint g (groupUnion gs) := by
      rw [Finset.disjoint_right]
      intro v hv hvg
      obtain ⟨g', hg', hvg'⟩ := mem_groupUnion.1 hv
      exact Finset.disjoint_left.1 (hgs.1 g' hg') hvg hvg'
    rw [show groupUnion (g :: gs) = g ∪ groupUnion gs from rfl, card_union_of_disjoint hd,
      ih hgs.2, List.map_cons, List.sum_cons]

/-- Counting a property over the union of a grouping, group by group. -/
theorem card_filter_groupUnion {gs : List (Finset (Fin n))} (hgs : IsGrouping gs)
    (p : Fin n → Prop) [DecidablePred p] :
    #((groupUnion gs).filter p) = (gs.map (fun g => #(g.filter p))).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [IsGrouping, List.pairwise_cons] at hgs
    have hd : Disjoint g (groupUnion gs) := by
      rw [Finset.disjoint_right]
      intro v hv hvg
      obtain ⟨g', hg', hvg'⟩ := mem_groupUnion.1 hv
      exact Finset.disjoint_left.1 (hgs.1 g' hg') hvg hvg'
    rw [show groupUnion (g :: gs) = g ∪ groupUnion gs from rfl, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hd), ih hgs.2, List.map_cons, List.sum_cons]

open Classical in
/-- lem::rectangles: every pair across the endpoints and the groups lies in exactly one
rectangle. -/
theorem crossFlips_eq_sum_rectFlips (T G : Graph n) {prs : List (Fin n × Fin n)}
    (hprs : IsPairing prs) {gs : List (Finset (Fin n))} (hgs : IsGrouping gs) :
    crossFlips T G (endpoints prs) (groupUnion gs) =
      (prs.map (fun xy => (gs.map (fun g => rectFlips T G xy.1 xy.2 g)).sum)).sum := by
  set h : Fin n → ℕ := fun a =>
    (gs.map (fun g => #(g.filter (fun u => ¬ (G.Adj a u ↔ T.Adj a u))))).sum with hh
  have h1 : crossFlips T G (endpoints prs) (groupUnion gs) = ∑ a ∈ endpoints prs, h a := by
    rw [crossFlips, card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter, hh, card_filter_groupUnion hgs]
  rw [h1, endpoints, List.sum_toFinset _ hprs, List.map_flatMap]
  clear h1 hprs
  induction prs with
  | nil => rfl
  | cons xy prs ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hh, rectFlips]
    rw [← List.sum_map_add]

/-- lem::rectangles: the group sizes summed with multiplicity over the pairs give
`|P| |W| / 2`. -/
theorem two_mul_sum_card_groups {prs : List (Fin n × Fin n)} (hprs : IsPairing prs)
    {gs : List (Finset (Fin n))} (hgs : IsGrouping gs) :
    2 * (prs.length * (gs.map Finset.card).sum) = #(endpoints prs) * #(groupUnion gs) := by
  rw [card_endpoints hprs, card_groupUnion hgs]
  ring

open Classical in
/-- lem::rectangles, exponential Markov on the cross flips under an event `E`. -/
theorem rect_markov (T : Graph n) (P W : Finset (Fin n)) (E : Set (Graph n)) {θ t s : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ht : 0 ≤ t) :
    flipProb T θ {G | G ∈ E ∧ s ≤ crossFlips T G P W} ≤
      exp (-(t * s)) *
        flipExpect T θ (fun G => exp (t * crossFlips T G P W) * E.indicator 1 G) := by
  rw [flipProb, flipExpect, prob_def, ← expect_const_mul]
  refine expect_mono h0 h1 fun F => ?_
  by_cases hF : T ∆ F ∈ E ∧ s ≤ crossFlips T (T ∆ F) P W
  · rw [Set.indicator_of_mem (show F ∈ {F | T ∆ F ∈ {G | G ∈ E ∧ s ≤ crossFlips T G P W}} from hF),
      Set.indicator_of_mem hF.1, Pi.one_apply, Pi.one_apply, mul_one, ← exp_add]
    exact Real.one_le_exp (by nlinarith [hF.2])
  · rw [Set.indicator_of_notMem (show F ∉ {F | T ∆ F ∈ {G | G ∈ E ∧ s ≤ crossFlips T G P W}}
      from hF)]
    exact mul_nonneg (exp_pos _).le
      (mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

/-- `log z ≥ 4` at every scale `z ≥ ℓ⁶ ≥ 64`. -/
theorem four_le_log {z : ℕ} (hz : ℓ n ^ 6 ≤ z) : (4 : ℝ) ≤ log z := by
  have h1 : 2 ^ 6 ≤ ℓ n ^ 6 := Nat.pow_le_pow_left (two_le_ℓ n) 6
  have hz64 : (64 : ℝ) ≤ z := by exact_mod_cast (show 64 ≤ z by omega)
  have h := Real.log_le_log (by norm_num) hz64
  have h64 : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  linarith

/-- lem::rectangles, the parameters: with `t = log z / 4`, `a = |g|` and `n ≤ z a ≤ 2n`, one has
`v = 2 a q e^t ≤ 1/2` and `2 v² ≤ (16 / λ) a q`; with `u = z^{1/4}` this holds once
`z ≥ ℓ⁶ ≥ λ⁴`, that is once `ℓ ≥ D² = 10³⁰`. -/
theorem rect_params : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z a : ℕ, ℓ n ^ 6 ≤ z → n ≤ z * a →
    z * a ≤ 2 * n →
    2 * a * flipRate n * exp (log z / 4) ≤ 1 / 2 ∧
      2 * (2 * a * flipRate n * exp (log z / 4)) ^ 2 ≤ 16 / flipScale n * (a * flipRate n) := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 tendsto_ℓ (10 ^ 30)
  refine ⟨max N 1, fun n hn z a hz _ hza2 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓ : (10 : ℝ) ^ 30 ≤ ℓ n := by exact_mod_cast hN n (by omega)
  have hD : D = 10 ^ 15 := rfl
  have hz0 : (0 : ℝ) < z := by
    have : 1 ≤ ℓ n ^ 6 := Nat.one_le_pow _ _ (by have := two_le_ℓ n; omega)
    exact_mod_cast (show 0 < z by omega)
  set u := exp (log z / 4) with hu
  have hu0 : 0 < u := exp_pos _
  have hu4 : u ^ 4 = z := by
    rw [hu, ← exp_nat_mul]
    push_cast
    rw [show (4 : ℝ) * (log z / 4) = log z by ring, exp_log hz0]
  have hzℓ : (ℓ n : ℝ) ^ 6 ≤ z := by exact_mod_cast hz
  set L := flipScale n with hL
  have hL1 : (10 : ℝ) ^ 45 ≤ L := by rw [hL, flipScale, hD]; nlinarith
  have hL4 : L ^ 4 ≤ u ^ 4 := by
    rw [hu4, hL, flipScale, hD]
    have h2 : ((10 : ℝ) ^ 15) ^ 4 ≤ (ℓ n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hℓ 2
      calc ((10 : ℝ) ^ 15) ^ 4 = ((10 : ℝ) ^ 30) ^ 2 := by norm_num
        _ ≤ _ := this
    calc (10 ^ 15 * (ℓ n : ℝ)) ^ 4 = ((10 : ℝ) ^ 15) ^ 4 * (ℓ n : ℝ) ^ 4 := by ring
      _ ≤ (ℓ n : ℝ) ^ 2 * (ℓ n : ℝ) ^ 4 := by gcongr
      _ = (ℓ n : ℝ) ^ 6 := by ring
      _ ≤ z := hzℓ
  have hLu : L ≤ u := le_of_pow_le_pow_left₀ (by norm_num) hu0.le hL4
  set X := (a : ℝ) * flipRate n with hX
  have hX0 : 0 ≤ X := by
    rw [hX, flipRate]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by rw [flipScale, hD]; positivity) hn0.le)
  have hXz : X * u ^ 4 ≤ 2 * L := by
    rw [hu4, hX, flipRate, ← hL]
    have h2 : (z : ℝ) * a ≤ 2 * n := by exact_mod_cast hza2
    rw [show (a : ℝ) * (L / n) * z = L * (z * a) / n by ring, div_le_iff₀ hn0]
    nlinarith [hL1]
  have hu3 : L ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by linarith) hLu 3
  have hu2 : L ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) hLu 2
  have hXu : X * u * L ^ 3 ≤ 2 * L := by
    calc X * u * L ^ 3 ≤ X * u * u ^ 3 :=
          mul_le_mul_of_nonneg_left hu3 (mul_nonneg hX0 hu0.le)
      _ = X * u ^ 4 := by ring
      _ ≤ 2 * L := hXz
  have hXu2 : X * u ^ 2 * L ^ 2 ≤ 2 * L := by
    calc X * u ^ 2 * L ^ 2 ≤ X * u ^ 2 * u ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (mul_nonneg hX0 (by positivity))
      _ = X * u ^ 4 := by ring
      _ ≤ 2 * L := hXz
  have hL0 : 0 < L := by linarith
  have e2 : X * u ^ 2 * L ≤ 2 := by
    have : X * u ^ 2 * L * L ≤ 2 * L := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hL0
  have hv : 2 * a * flipRate n * u = 2 * (X * u) := by rw [hX]; ring
  constructor
  · rw [hv]
    have : X * u ≤ 1 / 4 := by
      by_contra hc
      push Not at hc
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hL2 (by linarith : (0 : ℝ) ≤ X * u)]
    linarith
  · rw [hv, div_mul_eq_mul_div, le_div_iff₀ hL0]
    have : 8 * (X * u ^ 2 * L) * X ≤ 16 * X := by nlinarith
    nlinarith

/-- lem::rectangles, the final arithmetic: `(h/8 - 8/λ) q |P| |W| ≥ γ D n h / 32` with
`h = log z`, from `16/λ ≤ h/8` and `q |P| |W| ≥ γ D n / 2`. -/
theorem rect_arith : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z : ℕ, ℓ n ^ 6 ≤ z → ∀ P W : ℕ, γ * n ≤ P →
    n ≤ 2 * ℓ n * W →
    -(log z / 4 * (flipRate n * P * W / 2)) + 16 / flipScale n * flipRate n * P * W / 2 ≤
      -(γ * D * n * log z / 32) := by
  refine ⟨1, fun n hn z hz P W hP hW => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓ2 : (2 : ℝ) ≤ ℓ n := by exact_mod_cast two_le_ℓ n
  have hlog := four_le_log hz
  have hγ := γ_pos
  have hDp := D_pos
  have hD : D = 10 ^ 15 := rfl
  have hW' : (n : ℝ) ≤ 2 * ℓ n * W := by exact_mod_cast hW
  set h := log (z : ℝ) with hh
  set X := flipRate n * P * W with hXdef
  have hX : γ * D * n / 2 ≤ X := by
    have e0 : X * n = D * ℓ n * P * W := by
      rw [hXdef, flipRate, flipScale]
      field_simp
    have e1 : D * ℓ n * (γ * n) * W ≤ D * ℓ n * P * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)
    have e2 : γ * D * n / 2 * n ≤ D * ℓ n * (γ * n) * W := by
      nlinarith [mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ γ * D * n / 2)]
    have e3 : γ * D * n / 2 * n ≤ X * n := by linarith
    exact le_of_mul_le_mul_right e3 hn0
  have hlam : (2 : ℝ) * 10 ^ 15 ≤ flipScale n := by rw [flipScale, hD]; nlinarith
  have h16 : 16 / flipScale n ≤ h / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have e4 : 16 / flipScale n * flipRate n * P * W / 2 = 16 / flipScale n * (X / 2) := by
    rw [hXdef]
    ring
  rw [e4]
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have k1 := mul_le_mul_of_nonneg_right h16 (by linarith : (0 : ℝ) ≤ X / 2)
  have k2 := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ h)
  have k3 : -(h / 4 * (X / 2)) + h / 8 * (X / 2) = -(h * X / 16) := by ring
  have k4 : γ * D * n * h / 32 = h * (γ * D * n / 2) / 16 := by ring
  rw [k4]
  linarith

/-- The step of lem::rectangles taken as a hypothesis by the bound below. -/
structure RectSteps : Prop where
  /-- The product over the disjoint rectangles: if `2v² ≤ κ |g| θ` for every group, then
  `E[e^{t · crossFlips} 1_{all equalities}] ≤ exp(κ θ |P| |W| / 2)` (the rectangles
  partition `P × W`, their flips are independent, and each factor is at most `e^{2v²}`). -/
  product : ∀ {n : ℕ} (T : Graph n) {prs : List (Fin n × Fin n)}, IsPairing prs →
    ∀ {gs : List (Finset (Fin n))}, IsGrouping gs → Disjoint (endpoints prs) (groupUnion gs) →
    ∀ {θ t κ : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 ≤ t → (∀ g ∈ gs, 2 * #g * θ * exp t ≤ 1 / 2) →
    (∀ g ∈ gs, 2 * (2 * #g * θ * exp t) ^ 2 ≤ κ * (#g * θ)) →
      flipExpect T θ (fun G => exp (t * crossFlips T G (endpoints prs) (groupUnion gs)) *
        (if ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2 then 1 else 0)) ≤
      exp (κ * θ * #(endpoints prs) * #(groupUnion gs) / 2)

open Classical in
/-- lem::rectangles, with its implicit hypotheses explicit: `P` is the set of endpoints of
vertex-disjoint pairs of distinct vertices, `W` the union of pairwise disjoint groups,
`P ∩ W = ∅`, `|P| ≥ γ n`, `|W| ≥ n / (2ℓ)`, and every group has size in `[n/z, 2n/z]`.
Uniformly over templates, all pair–group counts agree and at least `q |P| |W| / 2` pairs across
`P` and `W` flip with probability at most `exp(-γ D n log z / 32)`. -/
theorem RectSteps.rectangles (hR : RectSteps) : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (T : Graph n) (z : ℕ),
    ℓ n ^ 6 ≤ z → z < n →
    ∀ (prs : List (Fin n × Fin n)) (gs : List (Finset (Fin n))), IsPairing prs →
    IsGrouping gs → Disjoint (endpoints prs) (groupUnion gs) → γ * n ≤ #(endpoints prs) →
    n ≤ 2 * ℓ n * #(groupUnion gs) → (∀ g ∈ gs, n ≤ z * #g ∧ z * #g ≤ 2 * n) →
    flipProb T (flipRate n) (RectEvent T prs gs) ≤ exp (-(γ * D * n * log z / 32)) := by
  obtain ⟨N₁, h₁⟩ := rect_params
  obtain ⟨N₂, h₂⟩ := rect_arith
  obtain ⟨N₃, h₃⟩ := flipRate_bounds
  refine ⟨max (max N₁ N₂) N₃, fun n hn T z hz _ prs gs hprs hgs hdisj hP hW hsize => ?_⟩
  obtain ⟨hq0, hq1⟩ := h₃ n (by omega)
  have hz1 : (1 : ℝ) ≤ z := by
    have h1 : 1 ≤ ℓ n ^ 6 := Nat.one_le_pow _ _ (by have := two_le_ℓ n; omega)
    exact_mod_cast h1.trans hz
  have ht : 0 ≤ log z / 4 := by have := Real.log_nonneg hz1; linarith
  have hpar : ∀ g ∈ gs, _ := fun g hg => h₁ n (by omega) z #g hz (hsize g hg).1 (hsize g hg).2
  set E : Set (Graph n) := {G | ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2}
    with hE
  have hmk := rect_markov T (endpoints prs) (groupUnion gs) E hq0.le (by linarith) ht
    (s := flipRate n * #(endpoints prs) * #(groupUnion gs) / 2)
  have hprod := hR.product T hprs hgs hdisj hq0.le (by linarith) ht
    (fun g hg => (hpar g hg).1) (fun g hg => (hpar g hg).2)
  have harith := h₂ n (by omega) z hz #(endpoints prs) #(groupUnion gs) hP hW
  have heq : flipExpect T (flipRate n)
      (fun G => exp (log z / 4 * crossFlips T G (endpoints prs) (groupUnion gs)) *
        E.indicator 1 G) =
      flipExpect T (flipRate n)
      (fun G => exp (log z / 4 * crossFlips T G (endpoints prs) (groupUnion gs)) *
        (if ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount G g xy.1 = nbrCount G g xy.2 then 1 else 0)) := by
    unfold flipExpect
    congr 1
    funext F
    dsimp only
    by_cases hc : ∀ xy ∈ prs, ∀ g ∈ gs, nbrCount (T ∆ F) g xy.1 = nbrCount (T ∆ F) g xy.2
    · rw [Set.indicator_of_mem (show T ∆ F ∈ E from hc), ite_eq_left hc, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show T ∆ F ∉ E from hc), ite_eq_right hc]
  calc flipProb T (flipRate n) (RectEvent T prs gs)
      ≤ exp (-(log z / 4 * (flipRate n * #(endpoints prs) * #(groupUnion gs) / 2))) *
          flipExpect T (flipRate n)
            (fun G => exp (log z / 4 * crossFlips T G (endpoints prs) (groupUnion gs)) *
              E.indicator 1 G) := hmk
    _ ≤ exp (-(log z / 4 * (flipRate n * #(endpoints prs) * #(groupUnion gs) / 2))) *
          exp (16 / flipScale n * flipRate n * #(endpoints prs) * #(groupUnion gs) / 2) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp (-(log z / 4 * (flipRate n * #(endpoints prs) * #(groupUnion gs) / 2)) +
          16 / flipScale n * flipRate n * #(endpoints prs) * #(groupUnion gs) / 2) := by
        rw [← exp_add]
    _ ≤ exp (-(γ * D * n * log z / 32)) := exp_le_exp.2 harith

end GraphLinear.Refine
