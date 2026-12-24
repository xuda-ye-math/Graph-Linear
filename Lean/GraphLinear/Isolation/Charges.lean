import GraphLinear.Isolation.Tail
import GraphLinear.Samples.Expect
import GraphLinear.Disparity.PoolStage

/-!
# Isolation: the charges and their locality

`isolation lem::fourth`, steps F5 and F6. With the radius `R` and the cap `s = 60 L`, a cell is
charged the cap cost `s f_a(s)` if `|C| > R/2` or `r_C ≥ R`, and its actual cost
`λ_C f_a(λ_C)` otherwise (`charge`); on `λ_C ≤ s` the actual cost is at most the charge
(`cost_le_charge`), and the mean charge is bounded (`expect_charge_le`). A charge depends only
on the first `R` queries (`charge_congr`), which lie within `B`-distance `R` of the cell
(`trace_subset_near`); a point lies within distance `R` of at most `(1 + Δ)^R` cells of a family
of cells (`card_near_cells_le`), so one mark changes the sum of the charges by at most
`(1 + Δ)^R s f_a(s)` (`sum_charge_le_of_agree`).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)} {qs : Fin n → ℕ}

/-! ### The charges (F5) -/

/-- `lem::fourth`, step F5: the charge of the cell `C` with the radius `R` and the cap
`s = 60 L`: the cap cost `s f_a(s)` if `|C| > R/2` or `r_C ≥ R`, and the actual cost
`λ_C f_a(λ_C)` otherwise. -/
def charge (a j s R : ℕ) (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : ℕ :=
  if R < 2 * #C ∨ R ≤ queries B V qs C M then s * f a j s
  else lam B V qs C M * f a j (lam B V qs C M)

/-- `lem::fourth`: "on the maximum event actual costs do not exceed the charges". -/
theorem cost_le_charge (a j : ℕ) {s : ℕ} (R : ℕ) {C : Finset (Fin n)} {M : Sample n}
    (h : lam B V qs C M ≤ s) :
    lam B V qs C M * f a j (lam B V qs C M) ≤ charge a j s R B V qs C M := by
  unfold charge
  split_ifs
  · exact Nat.mul_le_mul h (f_mono a j h)
  · exact le_rfl

/-- Every charge is at most the cap cost. -/
theorem charge_le (a j : ℕ) {s R : ℕ} (hRs : 3 * R + 2 ≤ s) (C : Finset (Fin n))
    (M : Sample n) : charge a j s R B V qs C M ≤ s * f a j s := by
  unfold charge
  split_ifs with h
  · exact le_rfl
  · rw [not_or, not_lt, not_le] at h
    have hl : lam B V qs C M ≤ s := by
      unfold lam
      omega
    exact Nat.mul_le_mul hl (f_mono a j hl)

/-- **`lem::fourth`, step F5 (the mean of a charge)**: a large cell (`|C| > R/2`) is charged
the cap cost, which is at most `|C| f_{a'}(|C|)`; a small cell is charged at most its cost plus
the cap cost on `{r_C ≥ R}`, of mean at most `s f_a(s) (2/3)^R ≤ 1`. -/
theorem expect_charge_le (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    (a : ℕ) {j : ℕ} (hj : 1 ≤ j) {K₁ : ℝ}
    (hK₁ : ∀ m, ∑ t ∈ range m, (((3 * t + 2) * f a j (3 * t + 2) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ t ≤
      K₁)
    {s R a' : ℕ} (ha' : 4 ^ j * a + 4 ≤ a')
    (hbig : R < 2 * #C → s * f a j s ≤ #C * f a' j #C)
    (hsmall : ((s * f a j s : ℕ) : ℝ) * (2 / 3 : ℝ) ^ R ≤ 1) :
    sampleExpect (fun M : Sample n => (charge a j s R B V qs C M : ℝ)) ≤
      ((#C * f a' j #C : ℕ) : ℝ) + K₁ + 1 := by
  have hK0 : 0 ≤ K₁ := by
    have := hK₁ 0
    simpa using this
  by_cases hR : R < 2 * #C
  · have e : (fun M : Sample n => (charge a j s R B V qs C M : ℝ)) =
        fun _ => ((s * f a j s : ℕ) : ℝ) := by
      funext M
      unfold charge
      rw [ite_eq_left (Or.inl hR)]
    rw [e, sampleExpect_const]
    have : ((s * f a j s : ℕ) : ℝ) ≤ ((#C * f a' j #C : ℕ) : ℝ) := by exact_mod_cast hbig hR
    linarith
  · have hle : ∀ M : Sample n, (charge a j s R B V qs C M : ℝ) ≤
        (costOf a j #C (queries B V qs C M) : ℝ) + ((s * f a j s : ℕ) : ℝ) *
          ({M : Sample n | R ≤ queries B V qs C M} : Set (Sample n)).indicator 1 M := by
      intro M
      unfold charge
      by_cases hq : R ≤ queries B V qs C M
      · rw [ite_eq_left (Or.inr hq), Set.indicator_of_mem (show M ∈ {M : Sample n |
          R ≤ queries B V qs C M} from hq), Pi.one_apply, mul_one]
        have : (0 : ℝ) ≤ (costOf a j #C (queries B V qs C M) : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [ite_eq_right (not_or.2 ⟨hR, hq⟩), Set.indicator_of_notMem (show M ∉ {M : Sample n |
          R ≤ queries B V qs C M} from hq), mul_zero, add_zero, lam_mul_f]
    refine (Disparity.sampleExpect_mono hle).trans ?_
    rw [sampleExpect_add_indicator]
    have h1 := expect_cost_le hB hC a hj hK₁
    have h2 : ((s * f a j s : ℕ) : ℝ) * sampleProb {M : Sample n | R ≤ queries B V qs C M} ≤
        1 :=
      (mul_le_mul_of_nonneg_left (prob_queries_ge hB hC (not_lt.1 hR))
        (Nat.cast_nonneg _)).trans hsmall
    have h3 : ((#C * f (4 ^ j * a + 4) j #C : ℕ) : ℝ) ≤ ((#C * f a' j #C : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left _ (f_mono_A j #C ha')
    linarith

/-! ### Locality (F6) -/

/-- The points within `B`-distance `k` of `C` inside `V`. -/
def near (B : Mat n) (V C : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => C
  | k + 1 => near B V C k ∪ V.filter fun y => ∃ u ∈ near B V C k, B y u = true

/-- The neighbourhoods grow with the radius. -/
theorem near_mono (B : Mat n) (V C : Finset (Fin n)) {k k' : ℕ} (h : k ≤ k') :
    near B V C k ⊆ near B V C k' := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans subset_union_left

/-- The neighbourhoods of a set of active points are active. -/
theorem near_subset {C : Finset (Fin n)} (hC : C ⊆ V) (k : ℕ) : near B V C k ⊆ V := by
  induction k with
  | zero => exact hC
  | succ k ih => exact union_subset ih (filter_subset _ _)

/-- `lem::fourth`, step F6: `W` and the queried points lie within distance (number of queries)
of `C` ("every queried point meets `W` and all additions were queried earlier"). -/
def NearInv (B : Mat n) (V C : Finset (Fin n)) (s : ExpState n) : Prop :=
  s.W ⊆ near B V C s.hist.length ∧ ∀ q ∈ s.hist, q.1 ∈ near B V C s.hist.length

/-- An answer does not change `W`. -/
theorem answer_W (s : ExpState n) (y : Fin n) (b : Bool) : (answer B s y b).W = s.W := by
  cases b <;> rfl

theorem nearInv_answer {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s)
    (hN : NearInv B V C s) {y : Fin n} (hy : y ∈ cands B V s) (b : Bool) :
    NearInv B V C (answer B s y b) := by
  obtain ⟨hyV, -, z, hz, hsp⟩ := mem_splitters.1 (mem_cands.1 hy).1
  obtain ⟨u, hu, -, -, hBu, -⟩ := hsp.witness
  have huW : u ∈ s.W := h.union.cellOn_subset hz hu
  have hmono : near B V C s.hist.length ⊆ near B V C (s.hist.length + 1) :=
    near_mono B V C (Nat.le_succ _)
  have hy' : y ∈ near B V C (s.hist.length + 1) :=
    mem_union_right _ (mem_filter.2 ⟨hyV, u, hN.1 huW, hBu⟩)
  unfold NearInv
  rw [answer_W, answer_hist, List.length_append, List.length_singleton]
  refine ⟨hN.1.trans hmono, fun q hq => ?_⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact hmono (hN.2 q hq)
  · rw [List.mem_singleton] at hq
    rw [hq]
    exact hy'

theorem nearInv_grow {C : Finset (Fin n)} {s : ExpState n} (hN : NearInv B V C s)
    (hc : cands B V s = ∅) : NearInv B V C (grow B V s) := by
  refine ⟨union_subset hN.1 fun y hy => ?_, hN.2⟩
  have hyh : y ∈ s.hist.map Prod.fst := by
    by_contra hn
    have : y ∈ cands B V s := mem_cands.2 ⟨hy, hn⟩
    rw [hc] at this
    exact absurd this (notMem_empty _)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hyh
  exact hN.2 q hq

theorem nearInv_settleAux {C : Finset (Fin n)} :
    ∀ (k : ℕ) (s : ExpState n), NearInv B V C s → NearInv B V C (settleAux B V k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    unfold settleAux
    split_ifs with h1 h2
    · exact h
    · exact ih _ (nearInv_grow h (not_nonempty_iff_eq_empty.1 h1))
    · exact h

/-- **`lem::fourth`, step F6 (the radius)**: the first `k` queried points of the exploration of
`C` lie within distance `k` of `C`. -/
theorem trace_subset_near (hB : IsSymmOn B V) {C : Finset (Fin n)} (hC : IsUnionOn V qs C)
    (M : Sample n) (k : ℕ) :
    ∀ q ∈ (explorer B V).trace M k (expStart B V qs C), q.1 ∈ near B V C k := by
  have key := run_induction (explorer B V) M (fun s => Inv B V C s ∧ NearInv B V C s)
    (fun s v hs hn => by
      refine ⟨inv_adv hB hs.1 hn _, ?_⟩
      rw [explorer_adv hn]
      exact nearInv_settleAux _ _ (nearInv_answer hs.1 hs.2 (expNext_mem hn) _))
    k (expStart B V qs C)
    ⟨inv_expStart hB hC, nearInv_settleAux _ _
      ⟨Subset.refl C, fun q hq => absurd hq List.not_mem_nil⟩⟩
  intro q hq
  have h2 := key.2.2 q (by rw [hist_run]; exact hq)
  rw [hist_run] at h2
  exact near_mono B V C (trace_length_le (explorer B V) M k _) h2

/-- **`lem::fourth`, step F6 (the count)**: a point lies within distance `k` of at most
`(1 + Δ)^k` cells of a family of cells ("as the starting cells are disjoint"). -/
theorem card_near_cells_le {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ) :
    ∀ (k : ℕ) (v : Fin n), #(𝒞.filter fun C => v ∈ near B V C k) ≤ (1 + Δ) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro v
    rw [pow_zero, card_le_one]
    intro C hC C' hC'
    rw [mem_filter] at hC hC'
    exact cells_eq_of_mem h𝒞 hC.1 hC'.1 hC.2 hC'.2
  | succ k ih =>
    intro v
    have hpow : (1 + Δ) ^ k ≤ (1 + Δ) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    by_cases hv : v ∈ V
    · have hsub : (𝒞.filter fun C => v ∈ near B V C (k + 1)) ⊆
          (𝒞.filter fun C => v ∈ near B V C k) ∪
            (rowOn B V v).biUnion fun u => 𝒞.filter fun C => u ∈ near B V C k := by
        intro C hC
        rw [mem_filter] at hC
        rcases mem_union.1 hC.2 with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hC.1, h⟩)
        · obtain ⟨-, u, hu, hBu⟩ := mem_filter.1 h
          obtain ⟨x, hx, rfl⟩ := h𝒞 C hC.1
          have huV : u ∈ V := near_subset (cellOn_subset V qs x) k hu
          exact mem_union_right _ (mem_biUnion.2
            ⟨u, mem_rowOn.2 ⟨huV, hBu⟩, mem_filter.2 ⟨hC.1, hu⟩⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have h2 : #((rowOn B V v).biUnion fun u => 𝒞.filter fun C => u ∈ near B V C k) ≤
          Δ * (1 + Δ) ^ k :=
        (card_biUnion_le_card_mul _ _ _ fun u _ => ih u).trans
          (Nat.mul_le_mul_right _ (hΔ v hv))
      have := ih v
      have e : (1 + Δ) ^ (k + 1) = (1 + Δ) ^ k + Δ * (1 + Δ) ^ k := by ring
      omega
    · have hsub : (𝒞.filter fun C => v ∈ near B V C (k + 1)) ⊆
          𝒞.filter fun C => v ∈ near B V C k := by
        intro C hC
        rw [mem_filter] at hC ⊢
        rcases mem_union.1 hC.2 with h | h
        · exact ⟨hC.1, h⟩
        · exact absurd (mem_filter.1 h).1 hv
      exact (card_le_card hsub).trans ((ih v).trans hpow)

/-- `lem::fourth`, step F6: "only the first `R` queries matter": two samples with the same
first `R` queries of the exploration of `C` give the same charge. -/
theorem charge_congr (a j s : ℕ) {R : ℕ} {C : Finset (Fin n)} {M M' : Sample n}
    (h : (explorer B V).trace M R (expStart B V qs C) =
      (explorer B V).trace M' R (expStart B V qs C)) :
    charge a j s R B V qs C M = charge a j s R B V qs C M' := by
  have key : (R ≤ queries B V qs C M ↔ R ≤ queries B V qs C M') ∧
      (¬ R ≤ queries B V qs C M → queries B V qs C M = queries B V qs C M') := by
    rw [queries_eq, queries_eq]
    by_cases hRn : R ≤ n + 1
    · have h1 := length_trace_of_le (explorer B V) M (expStart B V qs C) hRn
      have h2 := length_trace_of_le (explorer B V) M' (expStart B V qs C) hRn
      rw [h] at h1
      constructor
      · omega
      · omega
    · have h1 := trace_take (explorer B V) M R (n + 1) (expStart B V qs C) (by omega)
      have h2 := trace_take (explorer B V) M' R (n + 1) (expStart B V qs C) (by omega)
      rw [h1, h2, h]
      exact ⟨Iff.rfl, fun _ => rfl⟩
  unfold charge lam
  by_cases hq : R ≤ queries B V qs C M
  · rw [ite_eq_left (Or.inr hq), ite_eq_left (Or.inr (key.1.1 hq))]
  · rw [key.2 hq]

/-- `lem::fourth`, step F6: if two samples differ only at `v`, the charges of the cells that are
not within distance `R` of `v` agree, so the sum of the charges grows by at most
`(1 + Δ)^R s f_a(s)`. -/
theorem sum_charge_le_of_agree (hB : IsSymmOn B V) {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ V, C = cellOn V qs x) {Δ : ℕ} (hΔ : ∀ x ∈ V, mdegOn B V x ≤ Δ)
    (a j : ℕ) {s R : ℕ} (hRs : 3 * R + 2 ≤ s) {M M' : Sample n} {v : Fin n}
    (hagree : ∀ w, w ≠ v → M' w = M w) :
    ∑ C ∈ 𝒞, charge a j s R B V qs C M' ≤
      ∑ C ∈ 𝒞, charge a j s R B V qs C M + (1 + Δ) ^ R * (s * f a j s) := by
  classical
  have hterm : ∀ C ∈ 𝒞, charge a j s R B V qs C M' ≤ charge a j s R B V qs C M +
      (if v ∈ near B V C R then s * f a j s else 0) := by
    intro C hC
    by_cases hv : v ∈ near B V C R
    · rw [ite_eq_left hv]
      exact (charge_le a j hRs C M').trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hv, add_zero]
      obtain ⟨x, -, rfl⟩ := h𝒞 C hC
      refine le_of_eq (charge_congr a j s ?_)
      refine trace_congr' (explorer B V) M M' R _ fun q hq => hagree q.1 fun e => hv ?_
      rw [← e]
      exact trace_subset_near hB (isUnionOn_cellOn V qs x) M R q hq
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_near_cells_le h𝒞 hΔ R v)) _

end Isolation

end GraphLinear
