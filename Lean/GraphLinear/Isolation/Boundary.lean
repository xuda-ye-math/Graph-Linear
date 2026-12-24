import GraphLinear.Isolation.Invariants
import GraphLinear.Samples.Respects

/-!
# Isolation: `lem::boundary`

`isolation lem::boundary` (deterministic). Starting with a colouring `c₀` finer than `Q_*` in
which every point of the fourth sample is a singleton, `k` counting rounds on `B` refine the
partition of the exploration after its first `k` events (`Sim`, `sim_run`, step B6: a full
round by `round_mono`, a hit because the hit point is already a singleton of `c₀`). With the
invariants and the absence of exterior splitters at the end (step B5), after any `k ≥ λ_C`
rounds and in every finer colouring the set `W_C ⊇ C` is a union of cells, `|W_C| ≤ λ_C`, and
every block of `B` across its boundary is full or empty (`boundary`).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)}

/-- `lem::boundary`, step B6: the colouring after as many counting rounds from `c₀` as the
exploration has had events refines the partition of the exploration. -/
def Sim (B : Mat n) (V : Finset (Fin n)) (c₀ : Fin n → ℕ) (s : ExpState n) : Prop :=
  RefinesOn V (roundsOn B V c₀ s.events) s.col

/-- A full round keeps the simulation. -/
theorem sim_grow {c₀ : Fin n → ℕ} {s : ExpState n} (h : Sim B V c₀ s) :
    Sim B V c₀ (grow B V s) :=
  round_mono B h

/-- Step 2, repeated, keeps the simulation. -/
theorem sim_settleAux {c₀ : Fin n → ℕ} :
    ∀ (k : ℕ) (s : ExpState n), Sim B V c₀ s → Sim B V c₀ (settleAux B V k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    unfold settleAux
    split_ifs
    · exact h
    · exact ih _ (sim_grow h)
    · exact h

/-- `lem::boundary`, step B6 for a hit: the hit point is a singleton of `c₀`, so one counting
round records the adjacency to it. -/
theorem sim_answer {c₀ : Fin n → ℕ} {M : Sample n} (hM : Isolates V M c₀) {s : ExpState n}
    (h : Sim B V c₀ s) {y : Fin n} (hy : y ∈ V) : Sim B V c₀ (answer B s y (M y)) := by
  cases hMy : M y with
  | false => exact h
  | true =>
    intro x hx x' hx' hxx
    have hxx' : round B V (roundsOn B V c₀ s.events) x =
        round B V (roundsOn B V c₀ s.events) x' := hxx
    obtain ⟨hp, hcnt⟩ := (round_eq_iff B _ hx hx').1 hxx'
    have hsing : ∀ w ∈ V, roundsOn B V c₀ s.events w = roundsOn B V c₀ s.events y → w = y :=
      fun w hw hwy =>
        hM y hy hMy w hw (roundsOn_refinesOn B V c₀ (Nat.zero_le _) w hw y hy hwy)
    have hfil : ∀ u ∈ V, (rowOn B V u).filter
        (roundsOn B V c₀ s.events · = roundsOn B V c₀ s.events y) =
          if B u y = true then {y} else ∅ := by
      intro u hu
      ext w
      rw [mem_filter, mem_rowOn]
      by_cases hb : B u y = true
      · rw [ite_eq_left hb, mem_singleton]
        constructor
        · rintro ⟨⟨hw, -⟩, hwy⟩
          exact hsing w hw hwy
        · rintro rfl
          exact ⟨⟨hy, hb⟩, rfl⟩
      · rw [ite_eq_right hb]
        constructor
        · rintro ⟨⟨hw, hbw⟩, hwy⟩
          rw [hsing w hw hwy] at hbw
          exact absurd hbw hb
        · intro hw
          exact absurd hw (notMem_empty _)
    have hc := hcnt (roundsOn B V c₀ s.events y)
    rw [hfil x hx, hfil x' hx'] at hc
    show hitCol B s.col y x = hitCol B s.col y x'
    refine hitCol_eq_iff.2 ⟨h x hx x' hx' hp, ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · exact hsing x' hx' (by rw [← hp, e])
    · exact hsing x hx (by rw [hp, e])
    · by_cases hb : B x y = true <;> by_cases hb' : B x' y = true
      · rw [hb, hb']
      · rw [ite_eq_left hb, ite_eq_right hb'] at hc
        simp at hc
      · rw [ite_eq_right hb, ite_eq_left hb'] at hc
        simp at hc
      · rw [Bool.not_eq_true] at hb hb'
        rw [hb, hb']

/-- `lem::boundary`, step B6 along the run with the fourth sample `M`, for a colouring `c₀`
finer than `Q_*` in which every point of `M` is a singleton. -/
theorem sim_run {qs : Fin n → ℕ} (C : Finset (Fin n)) {M : Sample n} {c₀ : Fin n → ℕ}
    (h₀ : RefinesOn V c₀ qs) (hM : Isolates V M c₀) (k : ℕ) :
    Sim B V c₀ ((explorer B V).run M k (expStart B V qs C)) := by
  refine run_induction (explorer B V) M (fun s => Sim B V c₀ s) ?_ k _
    (sim_settleAux _ _ h₀)
  intro s v hs hn
  rw [explorer_adv hn]
  exact sim_settleAux _ _
    (sim_answer hM hs (mem_splitters.1 (mem_cands.1 (expNext_mem hn)).1).1)

/-- `C ⊆ W_C`. -/
theorem subset_expSet (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) : C ⊆ expSet B V qs C M :=
  (inv_run hB hC M (n + 1)).1.subW

/-- `W_C ⊆ V`. -/
theorem expSet_subset (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) : expSet B V qs C M ⊆ V :=
  (inv_run hB hC M (n + 1)).1.subV

/-- `lem::boundary`: `|W_C| ≤ |C| + r_C ≤ λ_C`. -/
theorem card_expSet_le (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) :
    #(expSet B V qs C M) ≤ #C + queries B V qs C M := by
  have h := (inv_run hB hC M (n + 1)).1.card_W_le
  have h2 := misses_add_hits (expFinal B V qs C M).hist
  unfold expSet queries
  unfold expFinal at h2 ⊢
  omega

/-- `|C| ≤ λ_C`. -/
theorem card_le_lam (qs : Fin n → ℕ) (C : Finset (Fin n)) (M : Sample n) :
    #C ≤ lam B V qs C M := by
  unfold lam
  omega

/-- `lem::boundary`: the number of events of the exploration, with the final round, is at most
`r_C + 1 ≤ λ_C`. -/
theorem events_expFinal_lt (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) :
    (expFinal B V qs C M).events + 1 ≤ lam B V qs C M := by
  have h := (inv_run hB hC M (n + 1)).1.events_le
  unfold lam queries
  unfold expFinal at h ⊢
  omega

/-- **`isolation lem::boundary`** (deterministic; no hypothesis on the degrees, on the origin
of `B` or of `Q_*`). Let `B` be symmetric on `V`, `C` a union of cells of `qs` (in the paper:
one cell of `Q_*`), `M` the fourth sample, `c₀` a colouring finer than `qs` in which every
point of `M` is a singleton, `k ≥ λ_C`, and `c'` any colouring finer than `k` counting rounds
on `B` from `c₀`. Then `C ⊆ W_C ⊆ V`, `|W_C| ≤ λ_C`, `W_C` is a union of cells of `c'`, and
every block of `B` between a cell inside `W_C` and a cell outside is full or empty. -/
theorem boundary (B : Mat n) (V : Finset (Fin n)) (hB : IsSymmOn B V) (qs : Fin n → ℕ)
    (C : Finset (Fin n)) (hC : IsUnionOn V qs C) (M : Sample n) (c₀ : Fin n → ℕ)
    (h₀ : RefinesOn V c₀ qs) (hM : Isolates V M c₀) (k : ℕ) (hk : lam B V qs C M ≤ k)
    (c' : Fin n → ℕ) (hc' : RefinesOn V c' (roundsOn B V c₀ k)) :
    C ⊆ expSet B V qs C M ∧ expSet B V qs C M ⊆ V ∧
      #(expSet B V qs C M) ≤ lam B V qs C M ∧ IsUnionOn V c' (expSet B V qs C M) ∧
      ∀ x ∈ expSet B V qs C M, ∀ x' ∈ expSet B V qs C M,
        ∀ y ∈ V \ expSet B V qs C M, ∀ y' ∈ V \ expSet B V qs C M,
          c' x = c' x' → c' y = c' y' → B x y = B x' y' := by
  have hinv := (inv_run hB hC M (n + 1)).1
  have hsim := sim_run (B := B) C h₀ hM (n + 1)
  -- `c'` refines the partition of the exploration after its final round
  have href : RefinesOn V c' (expCol B V qs C M) := by
    have h1 : RefinesOn V (roundsOn B V c₀ k)
        (roundsOn B V c₀ ((expFinal B V qs C M).events + 1)) :=
      roundsOn_refinesOn B V c₀ ((events_expFinal_lt hB hC M).trans hk)
    exact hc'.trans (h1.trans (round_mono B hsim))
  have href' : RefinesOn V c' (expFinal B V qs C M).col :=
    href.trans (round_refinesOn B V _)
  refine ⟨subset_expSet hB hC M, expSet_subset hB hC M, ?_, hinv.union.of_refinesOn href', ?_⟩
  · have := card_expSet_le hB hC M
    unfold lam
    omega
  · intro x hx x' hx' y hy y' hy' hxx hyy
    exact const_of_no_splitters hB hinv.union (splitters_expFinal hB hC M) x hx x' hx' y hy y'
      hy' (href x (hinv.subV hx) x' (hinv.subV hx') hxx)
      (href y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1 hyy)

end Isolation

end GraphLinear
