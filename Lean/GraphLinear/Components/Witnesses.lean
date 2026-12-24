import GraphLinear.Components.ForestCount
import GraphLinear.Random.Blocks

/-!
# Many components of one size

components lem::witnesses (the paper's Lemma `lem:many`): for large `n`, uniformly on the dense
range, for positive integers `a, t` with `t a ≤ n / b⁴`, the graph induced on the exterior `U`
of the auxiliary core has at least `t` components of order `a` with probability at most
`(n e^{-a n p / 16})^t / t!`.

The proof. `t` such components form a family of `t` disjoint connected `a`-sets with fewer than
`k t a` edges leaving their union (`subset_familyEvent`). For a fixed family, the event implies
that some forest with one spanning tree on each set lies in `G`; the forest and the cut use
disjoint blocks of pairs, so each forest contributes `p^{t(a-1)}` times the cut probability of
propagation lem::cut (`prob_familyEvent_le`). There are at most `(a^{a-1})^t` such forests and
at most `C(n,a)^t / t!` families, and `C(n,a) a^{a-1} p^{a-1} e^{-a n p/8} ≤ n e^{-a n p/16}`
for `n p ≥ 100` (`witness_arith`).
-/

namespace GraphLinear.Components

open Finset Real Scales GraphLinear.Random GraphLinear.Refine GraphLinear.Propagation
open scoped Classical

variable {n : ℕ}

/-- The number of components of order `a` of `G[U]`, `U` the exterior of the auxiliary core. -/
noncomputable def extCount (G : Graph n) (p : ℝ) (a : ℕ) : ℕ :=
  #((comps G (exterior G p)).filter fun J => #J = a)

/-- The witness event of a family `F`: every set of `F` induces a connected subgraph and fewer
than `k |W|` edges leave the union `W` of `F`. -/
def familyEvent (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) : Set (Graph n) :=
  {G | (∀ J ∈ F, ConnectedOn G J) ∧ cutSize G (F.biUnion id) < kOf n p * #(F.biUnion id)}

/-- lem::witnesses, step 1 (deterministic, the choice of the witnesses): `t` components of order
`a ≥ 1` of `G[U]` form a family of `t` disjoint `a`-sets, each connected, with fewer than
`k t a` edges leaving their union (`cutSize_biUnion_lt`). -/
theorem subset_familyEvent (p : ℝ) {a t : ℕ} (ha : 1 ≤ a) (ht : 1 ≤ t) :
    {G : Graph n | t ≤ extCount G p a} ⊆ ⋃ F ∈ families n a t, familyEvent n p F := by
  intro G hG
  obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq (show t ≤ extCount G p a from hG)
  have hFc : F ⊆ comps G (exterior G p) := hFsub.trans (filter_subset _ _)
  have hFa : ∀ J ∈ F, #J = a := fun J hJ => (mem_filter.1 (hFsub hJ)).2
  have hfam : F ∈ families n a t := by
    rw [families, mem_filter, mem_powersetCard]
    refine ⟨⟨fun J hJ => mem_powersetCard.2 ⟨subset_univ _, hFa J hJ⟩, hFcard⟩, ?_⟩
    exact fun J hJ J' hJ' hne =>
      disjoint_of_mem_comps (hFc (mem_coe.1 hJ)) (hFc (mem_coe.1 hJ')) hne
  refine Set.mem_biUnion hfam ⟨fun J hJ => connectedOn_of_mem_comps (hFc hJ), ?_⟩
  apply cutSize_biUnion_lt hFc
  obtain ⟨J, hJ⟩ := card_pos.1 (by omega : 0 < #F)
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [hFa J hJ]; omega : 0 < #J)
  exact ⟨x, mem_biUnion.2 ⟨J, hJ, hx⟩⟩

/-- lem::witnesses, step 2d (independence): when the edges of `T` lie inside `W`, the events
`T ⊆ G` and "fewer than `r` edges leave `W`" are determined by disjoint blocks of pairs, so
`Pr(T ⊆ G, cut(W) < r) = p^{|E(T)|} Pr(cut(W) < r)`. -/
theorem prob_le_and_cutSize_lt {p : ℝ} {T : Graph n} {W : Finset (Fin n)}
    (hT : ∀ x y, T.Adj x y → x ∈ W ∧ y ∈ W) (r : ℕ) :
    prob n p {G | T ≤ G ∧ cutSize G W < r} =
      p ^ T.edgeSet.ncard * prob n p {G | cutSize G W < r} := by
  have hdisj : Disjoint T (crossBlock W Wᶜ) := by
    rw [disjoint_iff]
    ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hxy hc
    rw [crossBlock, SimpleGraph.fromEdgeSet_adj] at hc
    obtain ⟨⟨u, hu, w, hw, he⟩, -⟩ := hc
    have hxyW := hT x y hxy
    rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact (mem_compl.1 hw) hxyW.2
    · exact (mem_compl.1 hw) hxyW.1
  have hT' : DeterminedBy T (· ∈ {G : Graph n | T ≤ G}) := fun G H h => by
    show (T ≤ G) = (T ≤ H)
    rw [← inf_eq_right, h, inf_eq_right]
  have hC : DeterminedBy (crossBlock W Wᶜ) (· ∈ {G : Graph n | cutSize G W < r}) :=
    fun G H h => by
      show (cutSize G W < r) = (cutSize H W < r)
      rw [cutSize_eq, cutSize_eq, h]
  have hset : {G : Graph n | T ≤ G ∧ cutSize G W < r} =
      {G : Graph n | T ≤ G} ∩ {G | cutSize G W < r} := rfl
  rw [hset, prob_inter_of_disjoint hdisj hT' hC, prob_le]

/-- lem::witnesses, step 3: there are at most `C(C(n,a), t) ≤ C(n,a)^t / t!` families. -/
theorem card_families_le (a t : ℕ) :
    (#(families n a t) : ℝ) ≤ (n.choose a : ℝ) ^ t / t.factorial := by
  have h1 : #(families n a t) ≤ (n.choose a).choose t := by
    have h := card_le_card (filter_subset (fun F : Finset (Finset (Fin n)) =>
      (F : Set (Finset (Fin n))).PairwiseDisjoint id) ((univ.powersetCard a).powersetCard t))
    rwa [card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin] at h
  calc (#(families n a t) : ℝ) ≤ ((n.choose a).choose t : ℕ) := by exact_mod_cast h1
    _ ≤ _ := Nat.choose_le_pow_div t (n.choose a)

/-- lem::witnesses, step 4 (calculation): for `a ≥ 1` and `x = n p ≥ 100`,
`C(n,a) a^{a-1} p^{a-1} e^{-a x/8} ≤ n e^{-a x/16}`. Indeed `C(n,a) a^{a-1} p^{a-1} ≤ n x^{a-1} e^a`
(from `a^a / a! ≤ e^a`), and `ln x ≤ x/16 - 1` for `x ≥ 100`. -/
theorem witness_arith {a : ℕ} {p : ℝ} (ha : 1 ≤ a) (hp0 : 0 ≤ p)
    (hx : 100 ≤ (n : ℝ) * p) :
    (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1)) * exp (-(a * (n * p)) / 8) ≤
      n * exp (-(a * (n * p)) / 16) := by
  set x := (n : ℝ) * p with hxdef
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : 0 < x := by linarith
  have hchoose : (n.choose a : ℝ) ≤ (n : ℝ) ^ a / a.factorial := Nat.choose_le_pow_div a n
  have hfact : (a : ℝ) ^ a / a.factorial ≤ exp a := pow_div_factorial_le_exp _ ha0.le a
  have e0 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have e1 : (a : ℝ) ^ a = a * a ^ (a - 1) := by rw [← pow_succ', e0]
  have e2 : (n : ℝ) ^ a * p ^ (a - 1) = n * x ^ (a - 1) := by
    rw [hxdef, mul_pow, ← mul_assoc, ← pow_succ', e0]
  have hpow : (a : ℝ) ^ (a - 1) ≤ (a : ℝ) ^ a := by
    rw [e1]
    have : (0 : ℝ) ≤ (a : ℝ) ^ (a - 1) := by positivity
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have step1 : (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1)) ≤
      n * x ^ (a - 1) * exp a := by
    calc (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1))
        ≤ (n : ℝ) ^ a / a.factorial * ((a : ℝ) ^ (a - 1) * p ^ (a - 1)) := by gcongr
      _ = (n : ℝ) ^ a * p ^ (a - 1) * ((a : ℝ) ^ (a - 1) / a.factorial) := by ring
      _ ≤ (n : ℝ) ^ a * p ^ (a - 1) * exp a := by
          gcongr
          calc (a : ℝ) ^ (a - 1) / a.factorial ≤ (a : ℝ) ^ a / a.factorial := by gcongr
            _ ≤ exp a := hfact
      _ = n * x ^ (a - 1) * exp a := by rw [e2]
  have hlog48 : log 48 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h4 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [h4]
    calc (48 : ℝ) < 2.7182818283 ^ 4 := by norm_num
      _ < exp 1 ^ 4 := by gcongr
  have hlogx : log x ≤ x / 16 - 1 := by
    have h1 : log (x / 48) ≤ x / 48 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : log x = log (x / 48) + log 48 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    linarith
  have step2 : x ^ (a - 1) ≤ exp (((a - 1 : ℕ) : ℝ) * (x / 16 - 1)) := by
    calc x ^ (a - 1) = exp (log x) ^ (a - 1) := by rw [exp_log hx0]
      _ = exp (((a - 1 : ℕ) : ℝ) * log x) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_left hlogx (Nat.cast_nonneg _))
  have e3 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1)) * exp (-(a * x) / 8)
      ≤ n * x ^ (a - 1) * exp a * exp (-(a * x) / 8) := by gcongr
    _ ≤ n * exp (((a - 1 : ℕ) : ℝ) * (x / 16 - 1)) * exp a * exp (-(a * x) / 8) := by gcongr
    _ = n * exp (((a - 1 : ℕ) : ℝ) * (x / 16 - 1) + a + -(a * x) / 8) := by
        rw [exp_add, exp_add]
        ring
    _ ≤ n * exp (-(a * x) / 16) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hn0
        rw [e3]
        nlinarith

/-- lem::witnesses, step 2 (assembled): for a family of `t` disjoint `a`-sets with `10 t a ≤ n`,
the witness event has probability at most `(a^{a-1})^t p^{t(a-1)} e^{-t a n p / 8}`: the union
over the forests, the independence of the forest and the cut, and propagation lem::cut on the
union of the family. -/
theorem prob_familyEvent_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a t : ℕ)
    (hta : 10 * (t * a) ≤ n) {F : Finset (Finset (Fin n))} (hF : F ∈ families n a t) :
    prob n p (familyEvent n p F) ≤
      ((a : ℝ) ^ (a - 1)) ^ t * p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8)) := by
  set W := F.biUnion id with hW
  have hWcard : #W = t * a := card_biUnion_of_mem_families hF
  have hsub : familyEvent n p F ⊆
      ⋃ T ∈ forestsOn F, {G | T ≤ G ∧ cutSize G W < kOf n p * #W} := by
    intro G hG
    obtain ⟨T, hT, hTG⟩ := exists_forest_le hF hG.1
    exact Set.mem_biUnion hT ⟨hTG, hG.2⟩
  have hcutW : prob n p {G | cutSize G W < kOf n p * #W} ≤ exp (-(t * a * n * p / 8)) := by
    have h := cut hp0 hp1 W (by rw [hWcard]; exact hta)
    rw [hWcard] at h ⊢
    push_cast at h
    exact h
  have hterm : ∀ T ∈ forestsOn F, prob n p {G | T ≤ G ∧ cutSize G W < kOf n p * #W} ≤
      p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8)) := by
    intro T hT
    obtain ⟨hE, hin⟩ := forest_spec hF hT
    rw [prob_le_and_cutSize_lt hin, hE]
    exact mul_le_mul_of_nonneg_left hcutW (pow_nonneg hp0 _)
  calc prob n p (familyEvent n p F)
      ≤ prob n p (⋃ T ∈ forestsOn F, {G | T ≤ G ∧ cutSize G W < kOf n p * #W}) :=
        prob_mono hp0 hp1 hsub
    _ ≤ ∑ T ∈ forestsOn F, prob n p {G | T ≤ G ∧ cutSize G W < kOf n p * #W} :=
        prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ _T ∈ forestsOn F, p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8)) :=
        sum_le_sum hterm
    _ = #(forestsOn F) * (p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((a : ℝ) ^ (a - 1)) ^ t * (p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_forestsOn_le hF
    _ = _ := by ring

/-- components lem::witnesses (the paper's Lemma `lem:many`): for large `n`, uniformly on the
dense range, for positive integers `a, t` with `t a ≤ n / b⁴`, the graph induced on the exterior
`U` of the auxiliary core has at least `t` components of order `a` with probability at most
`(n e^{-a n p / 16})^t / t!` (`α = 1/16`). The outline states the intermediate range; the proof
uses only `n p ≥ 100`. The threshold on `n` ensures `10 ⌈n / b⁴⌉ ≤ n` for propagation
lem::cut. -/
theorem witnesses : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ,
    DenseRange n p → ∀ a t : ℕ, 1 ≤ a → 1 ≤ t → ((t * a : ℕ) : ℝ) ≤ n / (b n : ℝ) ^ 4 →
      prob n p {G | t ≤ extCount G p a} ≤
        (n * exp (-(a * (n * p)) / 16)) ^ t / t.factorial := by
  obtain ⟨N₀, hu⟩ := uOut_bounds
  refine ⟨N₀, fun n hn p hp a t ha ht hta => ?_⟩
  have hp0 : 0 ≤ p := hp.nonneg
  have hp1 : p ≤ 1 := hp.le_one
  have hta' : 10 * (t * a) ≤ n := by
    have h1 : t * a ≤ uOut n := by
      have := hta.trans (Nat.le_ceil ((n : ℝ) / (b n : ℝ) ^ 4))
      rw [uOut]
      exact_mod_cast this
    exact (Nat.mul_le_mul_left 10 h1).trans (hu n hn).2
  set q : ℝ := ((a : ℝ) ^ (a - 1)) ^ t * p ^ (t * (a - 1)) * exp (-(t * a * n * p / 8))
    with hq
  have hq0 : 0 ≤ q := by positivity
  have he : exp (-(t * a * n * p / 8)) = exp (-(a * (n * p)) / 8) ^ t := by
    rw [← exp_nat_mul]
    congr 1
    ring
  have hqeq : q = ((a : ℝ) ^ (a - 1) * p ^ (a - 1) * exp (-(a * (n * p)) / 8)) ^ t := by
    rw [hq, he]
    ring
  have hbase : (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1) * exp (-(a * (n * p)) / 8)) ≤
      n * exp (-(a * (n * p)) / 16) := by
    have h := witness_arith ha hp0 (by linarith [hp.le_mul]) (n := n)
    linarith [h, show (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1) *
      exp (-(a * (n * p)) / 8)) = (n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1)) *
      exp (-(a * (n * p)) / 8) by ring]
  calc prob n p {G | t ≤ extCount G p a}
      ≤ prob n p (⋃ F ∈ families n a t, familyEvent n p F) :=
        prob_mono hp0 hp1 (subset_familyEvent _ ha ht)
    _ ≤ ∑ F ∈ families n a t, prob n p (familyEvent n p F) := prob_biUnion_le hp0 hp1 _ _
    _ ≤ ∑ _F ∈ families n a t, q :=
        sum_le_sum fun F hF => prob_familyEvent_le hp0 hp1 a t hta' hF
    _ = #(families n a t) * q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n.choose a : ℝ) ^ t / t.factorial * q :=
        mul_le_mul_of_nonneg_right (card_families_le a t) hq0
    _ = ((n.choose a : ℝ) * ((a : ℝ) ^ (a - 1) * p ^ (a - 1) *
          exp (-(a * (n * p)) / 8))) ^ t / t.factorial := by
        rw [hqeq, mul_pow]
        ring
    _ ≤ (n * exp (-(a * (n * p)) / 16)) ^ t / t.factorial := by
        gcongr

end GraphLinear.Components
