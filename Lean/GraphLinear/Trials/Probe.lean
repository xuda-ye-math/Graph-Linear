import GraphLinear.Trials.Product

/-!
# Searches that read independent trials through queries

A probe is a deterministic search that reads an outcome `x : ι → Bool` only through queries:
in a state it stops or queries a position, and the next state depends on the answer. The run
depends only on the answers to its queries (`trace_congr`, `run_congr`: locality,
`isolation lem::fourth` step F6). For independent trials and a search that queries distinct
positions, a prescribed list of answers has probability at most `ρ` to the number of misses
(`prob_answers_le`, through the cylinder probability `prob_cylinder`), and the query lemma
follows: at least `k` misses among the first `r` queries have probability at most `2^r ρ^k`
(`prob_misses_le`, `isolation lem::third` steps T3-T5).
-/

namespace GraphLinear

open Finset

/-- A deterministic search that reads an outcome `x : ι → Bool` only through queries: in a
state it either stops or queries a position, and the next state depends on the answer. -/
structure Probe (ι : Type*) (σ : Type*) where
  /-- The position queried in a state, or `none` when the search has ended. -/
  next : σ → Option ι
  /-- The state after the answer. -/
  adv : σ → Bool → σ

namespace Probe

open Random

variable {ι σ : Type*}

/-- The first `k` queries from the state `s` with their answers. -/
def trace (P : Probe ι σ) (x : ι → Bool) : ℕ → σ → List (ι × Bool)
  | 0, _ => []
  | k + 1, s =>
    match P.next s with
    | none => []
    | some v => (v, x v) :: trace P x k (P.adv s (x v))

/-- The state after the first `k` queries from the state `s` (or the final state if the
search ends earlier). -/
def run (P : Probe ι σ) (x : ι → Bool) : ℕ → σ → σ
  | 0, s => s
  | k + 1, s =>
    match P.next s with
    | none => s
    | some v => run P x k (P.adv s (x v))

/-- The search queries every position at most once, whatever the outcome. -/
def Fresh (P : Probe ι σ) (s : σ) : Prop :=
  ∀ (x : ι → Bool) (k : ℕ), ((P.trace x k s).map Prod.fst).Nodup

/-- The number of misses (answers `false`) in a list of queries. -/
def misses (l : List (ι × Bool)) : ℕ := (l.filter fun q => !q.2).length

theorem trace_length_le (P : Probe ι σ) (x : ι → Bool) :
    ∀ (k : ℕ) (s : σ), (P.trace x k s).length ≤ k := by
  intro k
  induction k with
  | zero => intro s; simp [trace]
  | succ k ih =>
    intro s
    cases hn : P.next s with
    | none => simp [trace, hn]
    | some v =>
      simp only [trace, hn, List.length_cons]
      exact Nat.succ_le_succ (ih _)

/-- The answers of a trace are the values of the outcome. -/
theorem trace_snd (P : Probe ι σ) (x : ι → Bool) :
    ∀ (k : ℕ) (s : σ), ∀ q ∈ P.trace x k s, q.2 = x q.1 := by
  intro k
  induction k with
  | zero => intro s q hq; simp [trace] at hq
  | succ k ih =>
    intro s q hq
    cases hn : P.next s with
    | none => simp [trace, hn] at hq
    | some v =>
      simp only [trace, hn, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rfl
      · exact ih _ q hq

/-- **Locality of a search** (`isolation lem::fourth`, step F6): an outcome that gives the
same answers to the queries of the run on `x` gives the same run. -/
theorem trace_congr (P : Probe ι σ) (x y : ι → Bool) :
    ∀ (k : ℕ) (s : σ), (∀ q ∈ P.trace x k s, y q.1 = q.2) → P.trace y k s = P.trace x k s := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s h
    cases hn : P.next s with
    | none => simp [trace, hn]
    | some v =>
      simp only [trace, hn] at h ⊢
      have hv : y v = x v := h (v, x v) (by simp)
      rw [hv, ih (P.adv s (x v)) fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- Locality in the form "two outcomes that agree on the queried positions give the same
run". -/
theorem trace_congr' (P : Probe ι σ) (x y : ι → Bool) (k : ℕ) (s : σ)
    (h : ∀ q ∈ P.trace x k s, y q.1 = x q.1) : P.trace y k s = P.trace x k s :=
  P.trace_congr x y k s fun q hq => (h q hq).trans (P.trace_snd x k s q hq).symm

/-- Locality for the final state. -/
theorem run_congr (P : Probe ι σ) (x y : ι → Bool) :
    ∀ (k : ℕ) (s : σ), (∀ q ∈ P.trace x k s, y q.1 = q.2) → P.run y k s = P.run x k s := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s h
    cases hn : P.next s with
    | none => simp [run, hn]
    | some v =>
      simp only [trace, hn] at h
      simp only [run, hn]
      have hv : y v = x v := h (v, x v) (by simp)
      rw [hv, ih (P.adv s (x v)) fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- The misses of a list of queries are the answers `false`. -/
theorem misses_eq_count (l : List (ι × Bool)) : misses l = (l.map Prod.snd).count false := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨v, b⟩ := q
    cases b <;> simp [misses] at ih ⊢ <;> omega

/-- Two outcomes that give the same answers to the queries give the same queries. -/
theorem trace_eq_of_map_snd (P : Probe ι σ) (x y : ι → Bool) :
    ∀ (k : ℕ) (s : σ), (P.trace x k s).map Prod.snd = (P.trace y k s).map Prod.snd →
      P.trace x k s = P.trace y k s := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s h
    cases hn : P.next s with
    | none => simp [trace, hn]
    | some v =>
      simp only [trace, hn, List.map_cons, List.cons.injEq] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2 ⊢
      exact ⟨rfl, ih _ h2⟩

/-- **The cylinder probability**: prescribed results of distinct trials occur together with
the product of their probabilities. -/
theorem prob_cylinder [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    ∀ L : List (ι × Bool), (L.map Prod.fst).Nodup →
      Trials.prob θ {x | ∀ q ∈ L, x q.1 = q.2} =
        (L.map fun q => if q.2 then θ q.1 else 1 - θ q.1).prod := by
  intro L
  induction L with
  | nil =>
    intro _
    have e : {x : ι → Bool | ∀ q ∈ ([] : List (ι × Bool)), x q.1 = q.2} = Set.univ := by
      ext x
      simp
    rw [e, Trials.prob_univ]
    rfl
  | cons q L ih =>
    intro hL
    obtain ⟨v, b⟩ := q
    rw [List.map_cons, List.nodup_cons] at hL
    have hset : {x : ι → Bool | ∀ q ∈ (v, b) :: L, x q.1 = q.2} =
        {x | x v = b} ∩ {x | ∀ q ∈ L, x q.1 = q.2} := by
      ext x
      simp
    have hA : Trials.DetBy ({v} : Set ι)
        (({x : ι → Bool | x v = b}).indicator (1 : (ι → Bool) → ℝ)) := by
      intro x y hxy
      have h : x v = y v := hxy v (Set.mem_singleton v)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, Pi.one_apply]
    have hC : Trials.DetBy {i | i ∈ L.map Prod.fst}
        (({x : ι → Bool | ∀ q ∈ L, x q.1 = q.2}).indicator (1 : (ι → Bool) → ℝ)) := by
      intro x y hxy
      have h : (∀ q ∈ L, x q.1 = q.2) ↔ (∀ q ∈ L, y q.1 = q.2) :=
        forall₂_congr fun q hq => by rw [hxy q.1 (List.mem_map_of_mem hq)]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, Pi.one_apply]
    have hd : Disjoint ({v} : Set ι) {i | i ∈ L.map Prod.fst} :=
      Set.disjoint_singleton_left.2 hL.1
    have h := Trials.expect_mul_of_disjoint θ hd hA hC
    have hq : Trials.prob θ {x | x v = b} = if b then θ v else 1 - θ v := by
      cases b
      · have e : {x : ι → Bool | x v = false} = {x | x v = true}ᶜ := by
          ext x
          simp
        rw [e, Trials.prob_compl, Trials.prob_coord]
        rfl
      · exact Trials.prob_coord θ v
    rw [hset, List.map_cons, List.prod_cons, ← ih hL.2]
    simp only at hq ⊢
    rw [← hq]
    unfold Trials.prob
    rw [wprob_eq_wexpect, wprob_eq_wexpect, wprob_eq_wexpect, Set.inter_indicator_one]
    exact h

/-- The product of the probabilities of prescribed results is at most `ρ` to the number of
prescribed failures, if every trial fails with probability at most `ρ`. -/
theorem prod_rates_le {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, 1 - θ i ≤ ρ) :
    ∀ L : List (ι × Bool), 0 ≤ (L.map fun q => if q.2 then θ q.1 else 1 - θ q.1).prod ∧
      (L.map fun q => if q.2 then θ q.1 else 1 - θ q.1).prod ≤
        ρ ^ (L.map Prod.snd).count false := by
  intro L
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨v, b⟩ := q
    obtain ⟨h0, h1⟩ := ih
    cases b
    · simp only [List.map_cons, List.prod_cons, Bool.false_eq_true, ite_false,
        List.count_cons_self, pow_succ]
      refine ⟨mul_nonneg (sub_nonneg.2 (hθ v).2) h0, ?_⟩
      rw [mul_comm (ρ ^ _)]
      exact mul_le_mul (hρ v) h1 h0 hρ0
    · simp only [List.map_cons, List.prod_cons, ite_true]
      rw [List.count_cons_of_ne (by decide)]
      refine ⟨mul_nonneg (hθ v).1 h0, ?_⟩
      rw [← one_mul (ρ ^ _)]
      exact mul_le_mul (hθ v).2 h1 h0 zero_le_one

/-- The query lemma, step 1 (one pattern of answers): a fresh search gives a prescribed
list `a` of answers with probability at most `ρ ^ (number of misses in a)`, if every trial
fails with probability at most `ρ`. (The pattern fixes the queried positions; they are
distinct; the misses among them are independent events.) -/
theorem prob_answers_le [Fintype ι] [DecidableEq ι] {θ : ι → ℝ} (hθ : Trials.IsRates θ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ i, 1 - θ i ≤ ρ) (P : Probe ι σ) (s : σ) (hP : P.Fresh s)
    (r : ℕ) (a : List Bool) :
    Trials.prob θ {x | (P.trace x r s).map Prod.snd = a} ≤ ρ ^ a.count false := by
  by_cases hne : ∃ x0 : ι → Bool, (P.trace x0 r s).map Prod.snd = a
  · obtain ⟨x0, hx0⟩ := hne
    have hsub : {x : ι → Bool | (P.trace x r s).map Prod.snd = a} ⊆
        {x | ∀ q ∈ P.trace x0 r s, x q.1 = q.2} := by
      intro x hx q hq
      have e := P.trace_eq_of_map_snd x x0 r s (hx.trans hx0.symm)
      rw [← e] at hq
      exact (P.trace_snd x r s q hq).symm
    refine (Trials.prob_mono hθ hsub).trans ?_
    rw [prob_cylinder θ _ (hP x0 r), ← hx0]
    exact (prod_rates_le hθ hρ0 hρ _).2
  · have e : {x : ι → Bool | (P.trace x r s).map Prod.snd = a} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨x, h⟩
    rw [e, Trials.prob, wprob_empty]
    exact pow_nonneg hρ0 _

/-- **The query lemma** (`isolation lem::third` steps
T3-T5, `lem::fourth` step F2): for a deterministic search that reads the outcome only through
queries of distinct positions, the probability that it makes at least `r` queries and that at
least `k` of the first `r` are misses is at most `2^r ρ^k`, if every trial fails with
probability at most `ρ ≤ 1`. (Union over the at most `2^r` patterns of `r` answers with at
least `k` misses, each bounded by `prob_answers_le`.) -/
theorem prob_misses_le [Fintype ι] [DecidableEq ι] {θ : ι → ℝ} (hθ : Trials.IsRates θ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ i, 1 - θ i ≤ ρ) (P : Probe ι σ) (s : σ)
    (hP : P.Fresh s) (r k : ℕ) :
    Trials.prob θ {x | (P.trace x r s).length = r ∧ k ≤ misses (P.trace x r s)} ≤
      2 ^ r * ρ ^ k := by
  classical
  have hw := Trials.weight_nonneg hθ
  have h1 := wprob_eq_sum_fibre (Trials.weight θ) (fun x => (P.trace x r s).map Prod.snd)
    {x | (P.trace x r s).length = r ∧ k ≤ misses (P.trace x r s)}
  have hterm : ∀ c ∈ Finset.univ.image fun x : ι → Bool => (P.trace x r s).map Prod.snd,
      wprob (Trials.weight θ) ({x | (P.trace x r s).length = r ∧ k ≤ misses (P.trace x r s)} ∩
        {x | (P.trace x r s).map Prod.snd = c}) ≤ if c.length = r then ρ ^ k else 0 := by
    intro c _
    by_cases hc : c.length = r ∧ k ≤ c.count false
    · have e : (if c.length = r then ρ ^ k else 0) = ρ ^ k := by simp [hc.1]
      rw [e]
      refine (wprob_mono hw Set.inter_subset_right).trans
        ((prob_answers_le hθ hρ0 hρ P s hP r c).trans ?_)
      exact pow_le_pow_of_le_one hρ0 hρ1 hc.2
    · have hempty : {x | (P.trace x r s).length = r ∧ k ≤ misses (P.trace x r s)} ∩
          {x | (P.trace x r s).map Prod.snd = c} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hlen, hk⟩, hx⟩
        refine hc ⟨?_, ?_⟩
        · rw [← hx, List.length_map, hlen]
        · rw [← hx, ← misses_eq_count]
          exact hk
      rw [hempty, wprob_empty]
      split_ifs
      · exact pow_nonneg hρ0 k
      · exact le_rfl
  have hcard : #((Finset.univ.image fun x : ι → Bool => (P.trace x r s).map Prod.snd).filter
      fun c => c.length = r) ≤ 2 ^ r := by
    have hsub : (Finset.univ.image fun x : ι → Bool => (P.trace x r s).map Prod.snd).filter
        (fun c => c.length = r) ⊆
          (Finset.univ : Finset (Fin r → Bool)).image List.ofFn := by
      intro c hc
      have hlen : c.length = r := (Finset.mem_filter.1 hc).2
      subst hlen
      exact Finset.mem_image.2 ⟨c.get, Finset.mem_univ _, List.ofFn_get c⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  show wprob (Trials.weight θ) _ ≤ _
  rw [h1]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hρ0 k)

end Probe

end GraphLinear
