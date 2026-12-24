import GraphLinear.Renew.Send
import GraphLinear.Trials.RowSeq
import GraphLinear.Propagation.Extract
import GraphLinear.Naming.Batches

/-!
# The last send and the collisions

propagation prop::names, the last send at `(h₀, r)` with `k = 128`: given the bits outside its
row, a row is good with a nonempty word with conditional weight at least `500 η`
(`row_goodNonempty_condGE`), so fewer than `5 η N` such rows have exponentially small weight
(`last_good_few`, step N7). If fewer than `η N` words are unique, `⌊η N⌋` pairs of receivers
with equal words and a good first row exist (`collide_pairs`, step N8), and a fixed family of
such pairs costs `((4 d 2^(-r))^128)^⌊η N⌋` (`collide_fixed`, step N9). Together:
`last_unique_few`.
-/

namespace GraphLinear

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

namespace Naming

open Trials Trials.Row Real

variable {n : ℕ}

/-- prop::names, last send: the row of `y` is good (`k = 128`) and the word of `y` is not
empty. -/
noncomputable def GoodNonempty (F : Graph n) (S : Cells n) (y : Fin n) : Set (Pair n → Bool) :=
  {x | x ∈ rowGood S y 128 ∧ word (seen F x) S y ≠ []}

private theorem eta_pos : 0 < η := by
  unfold η
  exact one_div_pos.2 (by exact_mod_cast etaInv_pos)

/-- `1/η ≥ 2000`. -/
private theorem etaInv_ge : 2000 ≤ etaInv := by
  unfold etaInv
  have h1 : 1 ≤ Nat.factorial 128 := Nat.factorial_pos 128
  have h2 : 0 < 2 ^ (23 * 128) := by positivity
  generalize Nat.factorial 128 = a at h1 ⊢
  generalize 2 ^ (23 * 128) = b at h2 ⊢
  calc 2000 = 2000 * 1 * 1 := rfl
    _ ≤ 2000 * a * b := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

/-- prop::names, last send: for `k = 128` and `h = h₀ = 40` the lower bound of step R3 for a
good row is exactly `1000 η`. -/
theorem thousand_eta :
    ((dAux : ℝ) / (8 * 2 ^ h₀)) ^ 128 / (2 * ((Nat.factorial 128 : ℕ) : ℝ)) = 1000 * η := by
  have h : (dAux : ℝ) / (8 * 2 ^ h₀) = 1 / 2 ^ 23 := by
    simp only [h₀, dAux]
    norm_num
  rw [h, η, etaInv]
  generalize Nat.factorial 128 = Fc
  have e : ((2000 * Fc * 2 ^ (23 * 128) : ℕ) : ℝ) = 2000 * (Fc : ℝ) * ((2 : ℝ) ^ 23) ^ 128 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_mul]
    simp only [Nat.cast_ofNat]
  rw [e]
  generalize (2 : ℝ) ^ 23 = X
  rw [one_div_pow]
  generalize X ^ 128 = Y
  ring

/-- The event `GoodNonempty` of `b` does not depend on the row of another receiver. -/
theorem goodNonempty_detBy_compl (F : Graph n) {S : Cells n} {a b : Fin n} (hb : b ∉ verts S)
    (hba : b ≠ a) :
    DetBy (↑(rowOf (verts S) a) : Set (Pair n))ᶜ (· ∈ GoodNonempty F S b) := by
  intro x x' hxx
  have h1 : (x ∈ rowGood S b 128) = (x' ∈ rowGood S b 128) :=
    rowGood_detBy_compl hb hba 128 x x' hxx
  have h2 : word (seen F x) S b = word (seen F x') S b := word_detBy_compl F hb hba x x' hxx
  show (x ∈ rowGood S b 128 ∧ word (seen F x) S b ≠ []) =
    (x' ∈ rowGood S b 128 ∧ word (seen F x') S b ≠ [])
  rw [h1, h2]

/-- prop::names, last send ("the same counting gives conditional probability at least
`1000 η` of a good row, since even excluding 127 cells leaves at least `sN/2` positions";
minus the weight `(4 d 2^(-r))^128` of the empty word): given all the bits outside the row of
`y`, the row is good with a nonempty word with conditional weight at least `500 η`. -/
theorem row_goodNonempty_condGE {N r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h₀ r U S v) (F : Graph n) (hr : 48 ≤ r)
    (hcol : (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 500 * η) {y : Fin n} (hy : y ∈ U) :
    CondGE (rowOf (verts S) y) v (GoodNonempty F S y) (500 * η) := by
  have hw := hs.bdd.1
  have hkr : 2 * (128 - 1) * 2 ^ h₀ ≤ 2 ^ r := by
    have h1 : 2 ^ 48 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have h2 : 2 * (128 - 1) * 2 ^ h₀ ≤ 2 ^ 48 := by norm_num [h₀]
    exact h2.trans h1
  have hgood := row_good_condGE hs hkr hy
  have h1 := row_word_condLE hs F 128 hy (fun _ => []) (fun _ _ _ => rfl)
  have h2 := hgood.sdiff hw h1
  refine (h2.mono hw ?_).mono_bound hw ?_
  · rintro x ⟨hg, hn⟩
    exact ⟨hg, fun he => hn ⟨hg, he⟩⟩
  · rw [thousand_eta]
    linarith

/-- **prop::names, step N7** ("at least `5 η N` good rows have nonempty words except with
probability `exp(-Ω(N))`, by the same binomial comparison"): fewer than `5 η N` rows are good
with a nonempty word with weight at most `exp(-(125/64) η N)` times the total. -/
theorem last_good_few {N r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h₀ r U S v) (F : Graph n) (hr : 48 ≤ r)
    (hcol : (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 500 * η) :
    wprob v {x | etaInv * #(U.filter fun y => x ∈ GoodNonempty F S y) < 5 * N} ≤
      exp (-(125 / 64) * N / etaInv) * ∑ x, v x := by
  have hw := hs.bdd.1
  have hN0 := hs.pos
  have hη := eta_pos
  have hq1 : 500 * η ≤ 1 := by
    unfold η
    have h1 : (2000 : ℝ) ≤ etaInv := by exact_mod_cast etaInv_ge
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have hdet : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      DetBy (↑(rowOf (verts S) a) : Set (Pair n))ᶜ (· ∈ GoodNonempty F S b) :=
    fun a _ b hb hab => goodNonempty_detBy_compl F (hs.not_mem hb) (Ne.symm hab)
  have key := seq_lower_tail_finset hw U (fun y => rowOf (verts S) y)
    (fun y => GoodNonempty F S y) (by positivity) hq1 hdet
    (fun y hy => row_goodNonempty_condGE hs F hr hcol hy)
  have hE0 : (0 : ℝ) < etaInv := by exact_mod_cast etaInv_pos
  have hm : (N : ℝ) / 32 ≤ (#U : ℝ) := by
    have h4 : (N : ℝ) ≤ 32 * (#U : ℝ) := by exact_mod_cast hs.recv
    linarith
  have hηe : η = 1 / (etaInv : ℝ) := rfl
  have hsub : {x | etaInv * #(U.filter fun y => x ∈ GoodNonempty F S y) < 5 * N} ⊆
      {x | (#(U.filter fun y => x ∈ GoodNonempty F S y) : ℝ) ≤ #U * (500 * η) / 2} := by
    intro x hx
    have hx' : etaInv * #(U.filter fun y => x ∈ GoodNonempty F S y) < 5 * N := hx
    have hx'' : (etaInv : ℝ) * (#(U.filter fun y => x ∈ GoodNonempty F S y) : ℝ) < 5 * N := by
      exact_mod_cast hx'
    show (#(U.filter fun y => x ∈ GoodNonempty F S y) : ℝ) ≤ #U * (500 * η) / 2
    have e : (#U : ℝ) * (500 * η) / 2 = 250 * #U / etaInv := by
      rw [hηe]
      ring
    rw [e, le_div_iff₀ hE0, mul_comm]
    generalize (etaInv : ℝ) = E at hx'' ⊢
    linarith
  refine (wprob_mono hw hsub).trans (key.trans ?_)
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Finset.sum_nonneg fun x _ => hw x)
  have h7 : (125 / 64 : ℝ) * N / etaInv ≤ (#U : ℝ) * (500 * η) / 8 := by
    have e2 : (#U : ℝ) * (500 * η) / 8 = (125 / 2 * #U) / etaInv := by
      rw [hηe]
      ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) hE0.le
  have e3 : -((#U : ℝ) * (500 * η)) / 8 = -((#U : ℝ) * (500 * η) / 8) := by ring
  have e4 : -(125 / 64 : ℝ) * N / etaInv = -((125 / 64 : ℝ) * N / etaInv) := by ring
  rw [e3, e4]
  exact neg_le_neg h7

/-- A family of `m` ordered pairs of vertices whose first ends are distinct and differ from
all second ends (prop::names, "disjoint ordered pairs"; only this part of disjointness is
used). -/
def IsPairFamily {m : ℕ} (f : Fin m → Fin n × Fin n) : Prop :=
  (∀ i j, (f i).1 = (f j).1 → i = j) ∧ ∀ i j, (f i).1 ≠ (f j).2

/-- **prop::names, step N8** ("if fewer than `η N` words are unique, at least `4 η N` good
rows collide; within each repeated word one may pair at least a third of its good rows with
other rows disjointly"): if at least `5 η N` receivers of a set `B` have nonempty words and
fewer than `η N` words are unique, there are `⌊η N⌋` pairs of receivers with equal words,
with distinct first ends in `B` that differ from all second ends. -/
theorem collide_pairs (G : Graph n) (S : Cells n) (U B : Finset (Fin n)) (hB : B ⊆ U)
    (hBne : ∀ y ∈ B, word G S y ≠ []) {N : ℕ} (hgood : 5 * N ≤ etaInv * #B)
    (huniq : etaInv * #(uniqueReceivers G S U) < N) :
    ∃ f : Fin (N / etaInv) → Fin n × Fin n, IsPairFamily f ∧
      ∀ i, (f i).1 ∈ B ∧ (f i).2 ∈ U ∧ word G S (f i).1 = word G S (f i).2 := by
  set Snu : Finset (Fin n) := U.filter fun y => word G S y ≠ [] ∧
    ∃ y' ∈ U, y' ≠ y ∧ word G S y' = word G S y with hSnu
  let col : Fin n → ℕ := fun v => Encodable.encode (word G S v)
  have hcol : ∀ {a b : Fin n}, col a = col b → word G S a = word G S b :=
    fun h => Encodable.encode_injective h
  have hS : ∀ v ∈ Snu, 2 ≤ #(Snu.filter fun w => col w = col v) := by
    intro v hv
    have hv' := Finset.mem_filter.1 hv
    obtain ⟨y', hy'U, hy'ne, hy'w⟩ := hv'.2.2
    have hy'S : y' ∈ Snu := by
      rw [hSnu, Finset.mem_filter]
      exact ⟨hy'U, by rw [hy'w]; exact hv'.2.1, v, hv'.1, Ne.symm hy'ne, hy'w.symm⟩
    refine Finset.one_lt_card.2 ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩, y',
      Finset.mem_filter.2 ⟨hy'S, ?_⟩, Ne.symm hy'ne⟩
    show Encodable.encode (word G S y') = Encodable.encode (word G S v)
    rw [hy'w]
  obtain ⟨prs, hpair, hprs, hlen3, -⟩ := Propagation.exists_pairs_cells B Snu col hS
  have hcover : B ⊆ (B ∩ Snu) ∪ uniqueReceivers G S U := by
    intro y hy
    by_cases hu : y ∈ uniqueReceivers G S U
    · exact Finset.mem_union_right _ hu
    · refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, ?_⟩)
      rw [hSnu, Finset.mem_filter]
      refine ⟨hB hy, hBne y hy, ?_⟩
      by_contra hno
      apply hu
      unfold uniqueReceivers
      rw [Finset.mem_filter]
      refine ⟨hB hy, hBne y hy, fun y' hy' hw => ?_⟩
      by_contra hne
      exact hno ⟨y', hy', hne, hw⟩
  have hcard : #B ≤ #(B ∩ Snu) + #(uniqueReceivers G S U) :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hlen : N / etaInv ≤ prs.length := by
    by_contra hc
    have h1 : prs.length + 1 ≤ N / etaInv := by omega
    have h2 : (prs.length + 1) * etaInv ≤ N :=
      (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self N etaInv)
    have h3 : etaInv * #B ≤ etaInv * #(B ∩ Snu) + etaInv * #(uniqueReceivers G S U) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hcard
    have h4 : etaInv * #(B ∩ Snu) ≤ etaInv * (3 * prs.length) := Nat.mul_le_mul_left _ hlen3
    nlinarith
  have hpair' := List.nodup_flatMap.1 hpair
  have hdis : ∀ i j (hi : i < prs.length) (hj : j < prs.length), i ≠ j →
      ∀ a, a ∈ [prs[i].1, prs[i].2] → a ∈ [prs[j].1, prs[j].2] → False := by
    intro i j hi hj hij a ha ha'
    have hpw := List.pairwise_iff_getElem.1 hpair'.2
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hpw i j hi hj hlt ha ha'
    · exact hpw j i hj hi hlt ha' ha
  refine ⟨fun i => prs[i.1]'(lt_of_lt_of_le i.2 hlen), ⟨?_, ?_⟩, fun i => ?_⟩
  · intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    refine hdis i.1 j.1 (lt_of_lt_of_le i.2 hlen) (lt_of_lt_of_le j.2 hlen) hne' _
      (List.mem_cons_self) ?_
    dsimp only at hij
    rw [hij]
    exact List.mem_cons_self
  · intro i j hij
    dsimp only at hij
    by_cases hne : i.1 = j.1
    · have hij' : i = j := Fin.ext hne
      subst hij'
      have hnd := hpair'.1 _ (List.getElem_mem (lt_of_lt_of_le i.2 hlen))
      rw [hij] at hnd
      simp at hnd
    · refine hdis i.1 j.1 (lt_of_lt_of_le i.2 hlen) (lt_of_lt_of_le j.2 hlen) hne _
        (List.mem_cons_self) ?_
      rw [hij]
      simp
  · have h1 := hprs _ (List.getElem_mem (lt_of_lt_of_le i.2 hlen))
    refine ⟨(Finset.mem_inter.1 h1.1).1, ?_, hcol h1.2.2⟩
    have h2 := h1.2.1
    rw [hSnu, Finset.mem_filter] at h2
    exact h2.1

/-- **prop::names, step N9** ("given all second rows, expose first rows successively;
agreement in the fixed pairs costs at most `(O(N^(-4)))^a`"): for a fixed family of `m`
pairs, all first rows are good with the word of their partner with weight at most
`((4 d 2^(-r))^k)^m` times the total. -/
theorem collide_fixed {N h r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h r U S v) (F : Graph n) (k : ℕ) {m : ℕ}
    (f : Fin m → Fin n × Fin n) (hf : IsPairFamily f) (hfU : ∀ i, (f i).1 ∈ U ∧ (f i).2 ∈ U) :
    wprob v {x | ∀ i, x ∈ rowGood S (f i).1 k ∧
        word (seen F x) S (f i).1 = word (seen F x) S (f i).2} ≤
      ((4 * (dAux : ℝ) / 2 ^ r) ^ k) ^ m * ∑ x, v x := by
  have hw := hs.bdd.1
  have key := seq_prod_le_fin (w := v) m (fun i => rowOf (verts S) (f i).1)
    (fun i => {x | x ∈ rowGood S (f i).1 k ∧
      word (seen F x) S (f i).1 = word (seen F x) S (f i).2})
    (β := (4 * (dAux : ℝ) / 2 ^ r) ^ k) (by positivity) ?_ ?_
  · exact key
  · intro i j hij x x' hxx
    have hj1 : (f j).1 ≠ (f i).1 := fun h => hij (hf.1 j i h).symm
    have hj2 : (f j).2 ≠ (f i).1 := fun h => hf.2 i j h.symm
    have h1 : (x ∈ rowGood S (f j).1 k) = (x' ∈ rowGood S (f j).1 k) :=
      rowGood_detBy_compl (hs.not_mem (hfU j).1) hj1 k x x' hxx
    have h2 : word (seen F x) S (f j).1 = word (seen F x') S (f j).1 :=
      word_detBy_compl F (hs.not_mem (hfU j).1) hj1 x x' hxx
    have h3 : word (seen F x) S (f j).2 = word (seen F x') S (f j).2 :=
      word_detBy_compl F (hs.not_mem (hfU j).2) hj2 x x' hxx
    show (x ∈ rowGood S (f j).1 k ∧ word (seen F x) S (f j).1 = word (seen F x) S (f j).2) =
      (x' ∈ rowGood S (f j).1 k ∧ word (seen F x') S (f j).1 = word (seen F x') S (f j).2)
    rw [h1, h2, h3]
  · intro i
    exact row_word_condLE hs F k (hfU i).1 (fun x => word (seen F x) S (f i).2)
      (word_detBy_compl F (hs.not_mem (hfU i).2) (fun h => hf.2 i i h.symm))

/-- **prop::names, the last send**: under the data of the last send (`h = h₀`, `r ≥ 48`,
`(4 d 2^(-r))^128 ≤ 500 η` and `N² (4 d 2^(-r))^128 ≤ 1/2`), fewer than `η N` receivers have
a unique nonempty word with weight at most
`exp(-(125/64) η N) + (1/2)^⌊η N⌋` times the total: the first term for fewer than `5 η N`
good rows, the second for the `N^(2a)` families of `a = ⌊η N⌋` pairs. -/
theorem last_unique_few {N r : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {v : (Pair n → Bool) → ℝ} (hs : Sending N h₀ r U S v) (F : Graph n) (hr : 48 ≤ r)
    (hcol : (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 500 * η)
    (hcol2 : (N : ℝ) ^ 2 * (4 * (dAux : ℝ) / 2 ^ r) ^ 128 ≤ 1 / 2) :
    wprob v {x | etaInv * #(uniqueReceivers (seen F x) S U) < N} ≤
      (exp (-(125 / 64) * N / etaInv) + (1 / 2) ^ (N / etaInv)) * ∑ x, v x := by
  have hw := hs.bdd.1
  have hsum : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hw x
  set m := N / etaInv with hm
  set Fam : Finset (Fin m → Fin n × Fin n) :=
    (Fintype.piFinset fun _ : Fin m => U ×ˢ U).filter IsPairFamily with hFam
  have hsub : {x | etaInv * #(uniqueReceivers (seen F x) S U) < N} ⊆
      {x | etaInv * #(U.filter fun y => x ∈ GoodNonempty F S y) < 5 * N} ∪
        ⋃ f ∈ Fam, {x | ∀ i, x ∈ rowGood S (f i).1 128 ∧
          word (seen F x) S (f i).1 = word (seen F x) S (f i).2} := by
    intro x hx
    by_cases hg : etaInv * #(U.filter fun y => x ∈ GoodNonempty F S y) < 5 * N
    · exact Or.inl hg
    · right
      obtain ⟨f, hf, hfp⟩ := collide_pairs (seen F x) S U (U.filter fun y => x ∈ GoodNonempty F S y)
        (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.1 hy).2.2) (not_lt.1 hg) hx
      refine Set.mem_iUnion₂.2 ⟨f, ?_, fun i => ?_⟩
      · rw [hFam, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hf⟩
        rw [Finset.mem_product]
        exact ⟨(Finset.mem_filter.1 (hfp i).1).1, (hfp i).2.1⟩
      · exact ⟨(Finset.mem_filter.1 (hfp i).1).2.1, (hfp i).2.2⟩
  refine (wprob_mono hw hsub).trans ((wprob_union_le hw _ _).trans ?_)
  rw [add_mul]
  refine add_le_add (last_good_few hs F hr hcol) ((wprob_biUnion_le hw _ _).trans ?_)
  have hterm : ∀ f ∈ Fam, wprob v {x | ∀ i, x ∈ rowGood S (f i).1 128 ∧
      word (seen F x) S (f i).1 = word (seen F x) S (f i).2} ≤
        ((4 * (dAux : ℝ) / 2 ^ r) ^ 128) ^ m * ∑ x, v x := by
    intro f hf
    rw [hFam, Finset.mem_filter, Fintype.mem_piFinset] at hf
    refine collide_fixed hs F 128 f hf.2 fun i => ?_
    have := hf.1 i
    rw [Finset.mem_product] at this
    exact this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hsum
  have hpc : (0 : ℝ) ≤ (4 * (dAux : ℝ) / 2 ^ r) ^ 128 := by positivity
  have hcard : (#Fam : ℝ) ≤ ((N : ℝ) ^ 2) ^ m := by
    have h1 : #Fam ≤ (#U * #U) ^ m := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset]
      simp
    have h2 : (#U * #U) ^ m ≤ (N ^ 2) ^ m := by
      refine Nat.pow_le_pow_left ?_ m
      rw [sq]
      exact Nat.mul_le_mul hs.recv_le hs.recv_le
    exact_mod_cast h1.trans h2
  calc (#Fam : ℝ) * ((4 * (dAux : ℝ) / 2 ^ r) ^ 128) ^ m
      ≤ ((N : ℝ) ^ 2) ^ m * ((4 * (dAux : ℝ) / 2 ^ r) ^ 128) ^ m :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg hpc m)
    _ = ((N : ℝ) ^ 2 * (4 * (dAux : ℝ) / 2 ^ r) ^ 128) ^ m := (mul_pow _ _ _).symm
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) hpc) hcol2 m

end Naming

end GraphLinear
