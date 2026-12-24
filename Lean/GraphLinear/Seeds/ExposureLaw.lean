import GraphLinear.Random.Subgraphs
import GraphLinear.Seeds.CondLaw

/-!
# The exposure lemma (`seeds def::exposure`)

Given revealed data `r`, a completion `attach r f` is the join of `r` and the attachment edges
`i (f i)`; there are `k` of them, `k` the number of attached vertices of `I`. Hence the weight of
a completion times `(1 - p)^(|I| |C|)` is the weight of `r` times the product of the raw
attachment weights (`weight_attach`, an identity for every real `p`). The fibre of `r` under
`revealed` is the image of `attach r` on the allowed attachment maps, and the raw weights are
the conditional masses `attachMass` times a common factor, so for `0 ≤ p < 1`
`Pr(revealed G = r ∧ G ∈ E) = Pr(revealed G = r) · Pr_r(attach r f ∈ E)` (`prob_revealed_inter`).
-/

namespace GraphLinear.Seeds

open Finset Decomp GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- A completion is the join of `r` and the graph of the attachment edges. -/
theorem attach_eq_sup (r : Graph n) (f : Fin n → Option (Fin n)) :
    attach r f = r ⊔ attach ⊥ f := by
  ext u w
  show r.Adj u w ∨ _ ↔ r.Adj u w ∨ ((⊥ : Graph n).Adj u w ∨ _)
  simp

/-- The attachment edges are not edges of revealed data. -/
theorem disjoint_attach_bot {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) : Disjoint r (attach ⊥ f) := by
  rw [disjoint_iff]
  ext u w
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro h (h' | ⟨_, h' | h'⟩)
  · exact h'
  · exact not_adj_of_isRevealed hr (mem_isoSet_of_eq_some hf h') (mem_core_of_eq_some hf h') h
  · exact not_adj_of_isRevealed hr (mem_isoSet_of_eq_some hf h') (mem_core_of_eq_some hf h')
      h.symm

/-- The attachment edges are the pairs `i (f i)` for the attached vertices `i` of `I`. -/
theorem edgeSet_attach_bot {r : Graph n} {f : Fin n → Option (Fin n)} (hf : f ∈ attachments r) :
    (attach ⊥ f).edgeSet =
      ↑(((isoSet r).filter fun i => f i ≠ none).image fun i => s(i, (f i).getD i)) := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
  rw [SimpleGraph.mem_edgeSet, mem_coe, mem_image]
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact absurd h (by simp)
    · exact ⟨u, mem_filter.mpr ⟨mem_isoSet_of_eq_some hf h, by simp [h]⟩, by simp [h]⟩
    · exact ⟨w, mem_filter.mpr ⟨mem_isoSet_of_eq_some hf h, by simp [h]⟩,
        by simp [h, Sym2.eq_swap]⟩
  · rintro ⟨i, hi, he⟩
    obtain ⟨hiI, hfi⟩ := mem_filter.mp hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hfi
    rw [hc, Option.getD_some] at he
    have hic : i ≠ c := fun h => (mem_isoSet.mp hiI).1 (h ▸ mem_core_of_eq_some hf hc)
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨hic, Or.inl hc⟩
    · exact Or.inr ⟨hic.symm, Or.inr hc⟩

/-- There are as many attachment edges as attached vertices. -/
theorem ncard_edgeSet_attach_bot {r : Graph n} {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) :
    (attach ⊥ f).edgeSet.ncard = #((isoSet r).filter fun i => f i ≠ none) := by
  rw [edgeSet_attach_bot hf, Set.ncard_coe_finset]
  refine card_image_of_injOn fun i hi j hj he => ?_
  obtain ⟨hiI, hfi⟩ := mem_filter.mp hi
  obtain ⟨hjI, hfj⟩ := mem_filter.mp hj
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hfi
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hfj
  simp only [hc, hd, Option.getD_some] at he
  rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (h ▸ mem_core_of_eq_some hf hd) (mem_isoSet.mp hiI).1

/-- A completion has `|E(r)| + k` edges, `k` the number of attached vertices. -/
theorem ncard_edgeSet_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) :
    (attach r f).edgeSet.ncard =
      r.edgeSet.ncard + #((isoSet r).filter fun i => f i ≠ none) := by
  rw [attach_eq_sup, ncard_edgeSet_sup (disjoint_attach_bot hr hf), ncard_edgeSet_attach_bot hf]

/-- The product of the raw attachment weights: `p (1 - p)^(c - 1)` for each of the `k` attached
vertices and `(1 - p)^c` for each of the others. -/
theorem prod_attachRawWeight {r : Graph n} (f : Fin n → Option (Fin n)) (p : ℝ) :
    ∏ i ∈ isoSet r, attachRawWeight p #(core r) (f i) =
      (p * (1 - p) ^ (#(core r) - 1)) ^ #((isoSet r).filter fun i => f i ≠ none) *
        ((1 - p) ^ #(core r)) ^ (#(isoSet r) - #((isoSet r).filter fun i => f i ≠ none)) := by
  rw [← prod_filter_mul_prod_filter_not (isoSet r) (fun i => f i ≠ none)]
  congr 1
  · refine (prod_congr rfl fun i hi => ?_).trans (prod_const _)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    rw [hc]
    rfl
  · have h := card_filter_add_card_filter_not (s := isoSet r) (fun i => f i ≠ none)
    rw [show #(isoSet r) - #((isoSet r).filter fun i => f i ≠ none) =
      #((isoSet r).filter fun i => ¬ f i ≠ none) by omega]
    refine (prod_congr rfl fun i hi => ?_).trans (prod_const _)
    have h : f i = none := not_not.mp (mem_filter.mp hi).2
    rw [h]
    rfl

/-- `seeds def::exposure`, weight factorization: a completion has the weight of `r` with the
`|I| |C|` absent pairs between `I` and `C` replaced by the attachment weights. This holds for
every real `p`: the completion has `|E(r)| + k` edges, `k` the number of attached vertices, the
exponents agree as natural numbers since `|E(r)| + k ≤ C(n, 2)`, and `k > 0` forces `|C| ≥ 1`. -/
theorem weight_attach {r : Graph n} (hr : IsRevealed r) {f : Fin n → Option (Fin n)}
    (hf : f ∈ attachments r) (p : ℝ) :
    weight n p (attach r f) * (1 - p) ^ (#(isoSet r) * #(core r)) =
      weight n p r * ∏ i ∈ isoSet r, attachRawWeight p #(core r) (f i) := by
  have hedges := ncard_edgeSet_attach hr hf
  rw [prod_attachRawWeight]
  set k := #((isoSet r).filter fun i => f i ≠ none) with hk
  set m := r.edgeSet.ncard
  set c := #(core r) with hc
  set N := #(isoSet r)
  set M := n.choose 2
  have hle : m + k ≤ M := hedges ▸ ncard_edgeSet_le _
  have hkN : k ≤ N := card_filter_le _ _
  have hkc : 0 < k → 1 ≤ c := fun hpos => by
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    exact card_pos.mpr ⟨d, mem_core_of_eq_some hf hd⟩
  have hexp : M - (m + k) + N * c = M - m + ((c - 1) * k + c * (N - k)) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]
      simp only [add_zero, mul_zero, zero_add, Nat.sub_zero]
      ring
    · obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := hkc hpos; omega⟩
      obtain ⟨j, hj⟩ : ∃ j, N = k + j := ⟨N - k, by omega⟩
      have hM : M - m = M - (m + k) + k := by omega
      rw [hc', hj, hM, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      ring
  unfold weight
  rw [hedges]
  calc p ^ (m + k) * (1 - p) ^ (M - (m + k)) * (1 - p) ^ (N * c)
      = p ^ m * p ^ k * (1 - p) ^ (M - (m + k) + N * c) := by ring
    _ = p ^ m * p ^ k * (1 - p) ^ (M - m + ((c - 1) * k + c * (N - k))) := by rw [hexp]
    _ = p ^ m * (1 - p) ^ (M - m) *
          ((p * (1 - p) ^ (c - 1)) ^ k * ((1 - p) ^ c) ^ (N - k)) := by ring

/-- The conditional probability is the sum of the conditional weights over the allowed maps of
the set. -/
theorem condProb_eq_sum_filter (p : ℝ) (r : Graph n) (S : Set (Fin n → Option (Fin n))) :
    condProb p r S = ∑ f ∈ (attachments r).filter (· ∈ S), attachWeight p r f := by
  unfold condProb
  rw [sum_filter]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : f ∈ S <;> simp [Set.indicator, h]

/-- The fibre of revealed data `r` is the image of `attach r` on the allowed maps. -/
theorem prob_revealed_eq_sum {r : Graph n} (hr : IsRevealed r) (p : ℝ) (E : Set (Graph n)) :
    prob n p {G | revealed G = r ∧ G ∈ E} =
      ∑ f ∈ (attachments r).filter (fun f => attach r f ∈ E), weight n p (attach r f) := by
  rw [prob_eq_sum]
  have hset : univ.filter (· ∈ {G : Graph n | revealed G = r ∧ G ∈ E}) =
      ((attachments r).filter fun f => attach r f ∈ E).image (attach r) := by
    ext G
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨rfl, hG⟩
      obtain ⟨h1, h2⟩ := attach_attachOf G
      exact ⟨attachOf G, ⟨h1, by rw [h2]; exact hG⟩, h2⟩
    · rintro ⟨f, ⟨hf, hE⟩, rfl⟩
      exact ⟨revealed_attach hr hf, hE⟩
  rw [hset, sum_image fun f hf g hg h =>
    attach_injOn hr (mem_filter.mp hf).1 (mem_filter.mp hg).1 h]

/-- The raw attachment weights are the conditional masses times a common factor. -/
theorem exists_attachRawWeight_eq {r : Graph n} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ Z : ℝ, ∀ f ∈ attachments r, ∀ i ∈ isoSet r,
      attachRawWeight p #(core r) (f i) = Z * attachMass p #(core r) (f i) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  rcases Nat.eq_zero_or_pos #(core r) with h0 | hpos
  · refine ⟨1, fun f hf i _ => ?_⟩
    cases hfi : f i with
    | none =>
      simp only [attachRawWeight, attachMass, h0, Nat.cast_zero, zero_mul, add_zero, pow_zero,
        one_mul]
      exact (div_self hq.ne').symm
    | some c =>
      have := mem_core_of_eq_some hf hfi
      rw [card_eq_zero.mp h0] at this
      exact absurd this (notMem_empty c)
  · set c := #(core r)
    have hD : 0 < 1 - p + c * p := by
      have : (0 : ℝ) ≤ c * p := by positivity
      linarith
    refine ⟨(1 - p) ^ (c - 1) * (1 - p + c * p), fun f _ i _ => ?_⟩
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    cases f i with
    | none =>
      simp only [attachRawWeight, attachMass]
      rw [hc', Nat.add_sub_cancel, pow_succ]
      field_simp
    | some _ =>
      simp only [attachRawWeight, attachMass]
      field_simp

/-- THE EXPOSURE LEMMA (`seeds def::exposure` with the first step of `seeds lem::occupancy`):
given the revealed data `r`, the attachments of the vertices of `I` are independent with the
law `attachMass`. For `0 ≤ p < 1`,
`Pr(revealed G = r ∧ G ∈ E) = Pr(revealed G = r) · Pr_r(attach r f ∈ E)`. Both sides vanish
when `r` is not revealed data. -/
theorem prob_revealed_inter {n : ℕ} (r : Graph n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (E : Set (Graph n)) :
    prob n p {G | revealed G = r ∧ G ∈ E} =
      prob n p {G | revealed G = r} * condProb p r {f | attach r f ∈ E} := by
  by_cases hr : IsRevealed r
  swap
  · have hne : ∀ G : Graph n, revealed G ≠ r := fun G h => hr (h ▸ isRevealed_revealed G)
    have h1 : {G : Graph n | revealed G = r ∧ G ∈ E} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hG => hne G hG.1
    have h2 : {G : Graph n | revealed G = r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G hG => hne G hG
    rw [h1, h2, prob_empty, zero_mul]
  obtain ⟨Z, hZ⟩ := exists_attachRawWeight_eq (r := r) hp0 hp1
  set K := (1 - p) ^ (#(isoSet r) * #(core r)) with hK
  have hK0 : K ≠ 0 := pow_ne_zero _ (by linarith)
  have hmain : ∀ S : Set (Graph n), prob n p {G | revealed G = r ∧ G ∈ S} * K =
      weight n p r * Z ^ #(isoSet r) * condProb p r {f | attach r f ∈ S} := by
    intro S
    rw [prob_revealed_eq_sum hr, condProb_eq_sum_filter, sum_mul, mul_sum]
    refine sum_congr ?_ fun f hf => ?_
    · rfl
    have hf' : f ∈ attachments r := (mem_filter.mp hf).1
    rw [weight_attach hr hf' p, prod_congr rfl (hZ f hf'), prod_mul_distrib, prod_const,
      attachWeight]
    ring
  have huniv := hmain Set.univ
  have hset : {G : Graph n | revealed G = r ∧ G ∈ (Set.univ : Set (Graph n))} =
      {G | revealed G = r} := by
    ext G
    simp
  rw [hset, show {f : Fin n → Option (Fin n) | attach r f ∈ (Set.univ : Set (Graph n))} =
    Set.univ from rfl, condProb_univ hp0 hp1, mul_one] at huniv
  refine mul_right_cancel₀ hK0 ?_
  rw [hmain E, mul_right_comm (prob n p {G | revealed G = r}), huniv]

/-- `seeds def::exposure`: the open step of the exposure is proved. -/
theorem exposureSteps : ExposureSteps := ⟨prob_revealed_inter⟩

end GraphLinear.Seeds
