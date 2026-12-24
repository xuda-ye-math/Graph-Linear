import GraphLinear.Routines.DenseRank

/-!
# Dense ranks of pairs of keys on the word RAM

`denseRank2Prog … k` computes the dense ranks of `N` pairs of keys `(KEY₁[i], KEY₂[i])`,
`KEY₁[i] < K₁` and `KEY₂[i] < K₂`, in lexicographic order: it allocates the rank array `RK`
(`N` cells), sorts the indices by the pairs (`radix2Prog`), scans the sorted indices
(`scanPass`), releases the sorting arrays and runs `k` with
`RK[i] = rankBy (fun x => toLex (KEY₁[x], KEY₂[x])) (List.range N) i`, which is
`Rank.denseRank` of the family of pairs (`rankBy_range`). It costs exactly
`58 N + 7 K₁ + 7 K₂ + 38` operations, allocation and zero-filling included
(`denseRank2Prog_wp`).
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- A state that agrees with `σ` outside some arrays, none of them live in `σ`, and has one more
live array `R`, uses the cells of `σ` and those of `R`. -/
theorem used_eq_of_keeps {V A : ℕ → Prop} {σ τ : HState} (h : Keeps V A σ τ) {R : ℕ}
    (hlive : τ.live = R :: σ.live) (hA : ∀ B ∈ σ.live, ¬ A B) :
    τ.used = σ.used + (τ.arr R).length := by
  simp only [HState.used, hlive, usedOf_cons]
  rw [usedOf_congr fun B hB => by rw [h.arr B (hA B hB)]]
  omega

/-- Allocate `RK` (`nv` cells), sort the indices by the pairs `(KEY₁[i], KEY₂[i])` (bounds in
`kv₁` and `kv₂`), scan, release the sorting arrays, and run `k`. -/
def denseRank2Prog (t nv kv₁ kv₂ KEY₁ KEY₂ RK IN C₁ OUT₁ C₂ OUT₂ : ℕ) (k : Stmt) : Stmt :=
  .scope RK nv <| .seq (radix2Prog t nv kv₁ kv₂ KEY₁ KEY₂ IN C₁ OUT₁ C₂ OUT₂
    (scanPass t nv OUT₂ KEY₁ KEY₂ RK)) k

theorem denseRank2Prog_wp {t nv kv₁ kv₂ KEY₁ KEY₂ RK IN C₁ OUT₁ C₂ OUT₂ m N K₁ K₂ : ℕ}
    {k₁ k₂ : ℕ → ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    (hkey : ∀ i < N, i < m ∧ k₁ i < K₁ ∧ k₂ i < K₂) (hw : N + K₁ + K₂ + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 11 < nv) (hkv₁ : kv₁ < t ∨ t + 11 < kv₁)
    (hkv₂ : kv₂ < t ∨ t + 11 < kv₂) (hd : [RK, IN, C₁, OUT₁, C₂, OUT₂].Nodup)
    (hK₁ : KEY₁ ∉ [RK, IN, C₁, OUT₁, C₂, OUT₂]) (hK₂ : KEY₂ ∉ [RK, IN, C₁, OUT₁, C₂, OUT₂])
    {σ : HState} (hcap : σ.used + 4 * N + K₁ + K₂ < 2 ^ w)
    (hl : ∀ A ∈ [RK, IN, C₁, OUT₁, C₂, OUT₂], A ∉ σ.live) (h0 : σ.var nv = N)
    (h1 : σ.var kv₁ = K₁) (h2 : σ.var kv₂ = K₂) (hKEY₁ : σ.arr KEY₁ = tab m k₁)
    (hKEY₂ : σ.arr KEY₂ = tab m k₂)
    (hk : ∀ τ, Ranked t RK (fun B => B = IN ∨ B = C₁ ∨ B = OUT₁ ∨ B = C₂ ∨ B = OUT₂) N
        (fun i => rankBy (fun x => toLex (k₁ x, k₂ x)) (List.range N) i) σ τ →
      WP w k (fun c τ' => Q (c + (58 * N + 7 * K₁ + 7 * K₂ + 38)) (τ'.free RK)) τ) :
    WP w (denseRank2Prog t nv kv₁ kv₂ KEY₁ KEY₂ RK IN C₁ OUT₁ C₂ OUT₂ k) Q σ := by
  have n0 : ¬ Scratch t nv := by unfold Scratch; omega
  have n0' : nv < t ∨ t + 5 < nv := by omega
  have k1' : kv₁ < t ∨ t + 5 < kv₁ := by omega
  have k2' : kv₂ < t ∨ t + 5 < kv₂ := by omega
  have wN : N + 1 < 2 ^ w := by omega
  have cN : σ.used + N < 2 ^ w := by omega
  have c₂ : σ.used + N + 3 * N + K₁ + K₂ < 2 ^ w := by omega
  have hK' : ∀ i < N, k₁ i < 2 ^ w ∧ k₂ i < 2 ^ w := fun i hi => by
    have := hkey i hi; omega
  have e : ∀ c, 16 * N + 6 + (41 * N + 7 * K₁ + 7 * K₂ + 31) + c + N + 1 =
      c + (58 * N + 7 * K₁ + 7 * K₂ + 38) := fun c => by omega
  have hk₁ : ∀ i < N, k₁ i < K₁ := fun i hi => (hkey i hi).2.1
  have hk₂ : ∀ i < N, k₂ i < K₂ := fun i hi => (hkey i hi).2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  have hlR := hl.1
  have hd' : [IN, C₁, OUT₁, C₂, OUT₂].Nodup := (List.nodup_cons.1 hd).2
  have hRK : RK ∉ [IN, C₁, OUT₁, C₂, OUT₂] := (List.nodup_cons.1 hd).1
  have hK₁' : KEY₁ ∉ [IN, C₁, OUT₁, C₂, OUT₂] := fun h => hK₁ (List.mem_cons_of_mem _ h)
  have hK₂' : KEY₂ ∉ [IN, C₁, OUT₁, C₂, OUT₂] := fun h => hK₂ (List.mem_cons_of_mem _ h)
  have hKR₁ : KEY₁ ≠ RK := fun h => hK₁ (h ▸ List.mem_cons_self)
  have hKR₂ : KEY₂ ≠ RK := fun h => hK₂ (h ▸ List.mem_cons_self)
  wp_simp [denseRank2Prog, h0, hlR]
  refine ⟨cN, ?_⟩
  refine radix2Prog_wp (m := m) (N := N) (K₁ := K₁) (K₂ := K₂) (k₁ := k₁) (k₂ := k₂) hkey
    (by omega) n0' k1' k2' hd' hK₁' hK₂' (by rw [HState.used_alloc _ hlR]; exact c₂)
    (fun A hA => by
      simp only [HState.alloc_live, List.mem_cons, not_or]
      refine ⟨fun h => hRK (h ▸ hA), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl
      exacts [hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2])
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [hKR₁, hKEY₁])
    (by simp [hKR₂, hKEY₂]) fun τ hτ => ?_
  have hlen : (sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N).length = N := by
    rw [← csort_sortIdx hk₁ hk₂, length_csort, length_sortIdx hk₂]
    exact fun x hx => hk₁ x (List.mem_range.1 ((sortIdx_perm hk₂).mem_iff.1 hx))
  have hp : (sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N).Perm (List.range N) := by
    rw [← csort_sortIdx hk₁ hk₂]
    exact (csort_perm fun x hx => hk₁ x (List.mem_range.1 ((sortIdx_perm hk₂).mem_iff.1 hx))).trans
      (sortIdx_perm hk₂)
  have hmem : ∀ x ∈ sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N, x < N :=
    fun x hx => List.mem_range.1 (hp.mem_iff.1 hx)
  have hsorted : (sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N).Pairwise
      fun x y => toLex (k₁ x, k₂ x) ≤ toLex (k₁ y, k₂ y) := by
    rw [← csort_sortIdx hk₁ hk₂]
    refine (pairwise_csort_csort List.pairwise_lt_range).imp fun h => ?_
    rw [Prod.Lex.toLex_le_toLex]
    rcases h with h | ⟨h, h' | ⟨h', -⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, le_of_lt h'⟩
    · exact Or.inr ⟨h, le_of_eq h'⟩
  have hW : ∀ B, B = IN ∨ B = C₁ ∨ B = OUT₁ ∨ B = C₂ ∨ B = OUT₂ → B ≠ RK := by
    rintro B hB rfl
    exact hRK (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hB)
  have hRKτ : τ.arr RK = tab N fun _ => 0 := by
    rw [hτ.keeps.arr _ fun h => hW RK h rfl]
    simp [replicate_eq_tab]
  have hKτ₁ : τ.arr KEY₁ = tab m k₁ := by
    rw [hτ.keeps.arr _ fun h => hK₁' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)]
    simp [hKR₁, hKEY₁]
  have hKτ₂ : τ.arr KEY₂ = tab m k₂ := by
    rw [hτ.keeps.arr _ fun h => hK₂' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)]
    simp [hKR₂, hKEY₂]
  have nI : RK ≠ IN := fun h => hW IN (Or.inl rfl) h.symm
  have nC₁ : RK ≠ C₁ := fun h => hW C₁ (Or.inr (Or.inl rfl)) h.symm
  have nO₁ : RK ≠ OUT₁ := fun h => hW OUT₁ (Or.inr (Or.inr (Or.inl rfl))) h.symm
  have nC₂ : RK ≠ C₂ := fun h => hW C₂ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h.symm
  have nO₂ : RK ≠ OUT₂ := fun h => hW OUT₂ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h.symm
  refine (scanPass_wp (m := m) (m' := N) (a₁ := k₁) (a₂ := k₂) (rk₀ := fun _ => 0)
    (fun x hx => ⟨(hkey x (hmem x hx)).1, hmem x hx, (hK' x (hmem x hx)).1,
      (hK' x (hmem x hx)).2⟩) hsorted (by rw [hlen]; exact wN) hnv nO₂
    (fun h => hKR₁ h.symm) (fun h => hKR₂ h.symm) (by rw [hτ.keeps.var _ n0, hlen]; simp [h0])
    hτ.out hKτ₁ hKτ₂ hRKτ).mono fun c ρ ⟨hc, hR, _, hKρ, hLρ, _⟩ => ?_
  -- the state after the releases
  set ρ' := ((((ρ.free C₂).free OUT₂).free C₁).free OUT₁).free IN with hρ'
  have hKρ' : Keeps (ScanVars t) (fun B => B = RK ∨ B = IN ∨ B = C₁ ∨ B = OUT₁ ∨ B = C₂ ∨
      B = OUT₂) σ ρ' :=
    (((((((Keeps.refl σ).alloc (Or.inl rfl) N).trans
      (hτ.keeps.mono (fun _ h => ScanVars.of_scratch h) fun _ h => Or.inr h)).trans
      (hKρ.mono (fun _ h => h) fun _ h => Or.inl h)).free
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).free
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).free (Or.inr (Or.inr (Or.inl rfl)))
      |>.free (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).free (Or.inr (Or.inl rfl))
  have hL' : ρ'.live = RK :: σ.live := by rw [hρ']; simp [hLρ, hτ.live]
  have hR' : ρ'.arr RK = tab N fun i => rankBy (fun x => toLex (k₁ x, k₂ x)) (List.range N) i := by
    have : ρ'.arr RK = ρ.arr RK := by
      rw [hρ']
      simp only [HState.free_arr, nI, nC₁, nO₁, nC₂, nO₂, ↓reduceIte]
    rw [this, hR]
    refine tab_congr fun x hx => ?_
    have hxl := hp.mem_iff.2 (List.mem_range.2 hx)
    simp only [hxl, ↓reduceIte]
    rw [rankBy_of_perm hp]
  refine (hk ρ' ⟨hR', hKρ', hL', ?_⟩).mono fun c' τ' h => ?_
  · rw [used_eq_of_keeps hKρ' hL' (fun B hB h => ?_), hR', length_tab]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hlR hB, hl.2.1 hB, hl.2.2.1 hB, hl.2.2.2.1 hB, hl.2.2.2.2.1 hB, hl.2.2.2.2.2 hB]
  · rwa [hc, hlen, e]

end GraphLinear.Routines
