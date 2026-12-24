import GraphLinear.Routines.RankScan
import GraphLinear.Routines.Radix

/-!
# Dense ranks of keys on the word RAM

`denseRankProg … k` computes the dense ranks of `N` keys `KEY[0], …, KEY[N - 1]` below `K`:
it allocates the rank array `RK` (`N` cells), sorts the indices by key (`sortIdxProg`), scans
the sorted indices (`scanPass`), releases the sorting arrays and runs `k` with
`RK[i] = rankBy key (List.range N) i`, which is `Rank.denseRank` of the family of keys
(`rankBy_range`). It costs exactly `40 N + 7 K + 25` operations, allocation and zero-filling
included (`denseRankProg_wp`).

The continuation starts in a state described by `Ranked`: the ranks in `RK`, the variables
outside `t, …, t + 11` and the arrays other than the work arrays unchanged, and `RK` the most
recent live array.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- Releasing the most recent array, which occurs once among the live arrays, frees its
cells. -/
theorem HState.used_free_eq {σ : HState} {A : ℕ} {L : List ℕ} (hL : σ.live = A :: L)
    (hA : A ∉ L) : (σ.free A).used = σ.used - (σ.arr A).length := by
  have := HState.used_free σ hL hA
  omega

/-- The state `τ` in which the continuation of a ranking routine starts, from the state `σ`
before: the ranks `r` in `RK`, nothing else changed outside the variables `t, …, t + 11` and
the work arrays, and `RK` the most recent of the live arrays. -/
structure Ranked (t RK : ℕ) (W : ℕ → Prop) (N : ℕ) (r : ℕ → ℕ) (σ τ : HState) : Prop where
  rk : τ.arr RK = tab N r
  keeps : Keeps (ScanVars t) (fun B => B = RK ∨ W B) σ τ
  live : τ.live = RK :: σ.live
  used : τ.used = σ.used + N

/-- Allocate `RK` (`nv` cells), sort the indices by `KEY` (bound in `kv`), scan, release the
sorting arrays, and run `k`. -/
def denseRankProg (t nv kv KEY RK IN C OUT : ℕ) (k : Stmt) : Stmt :=
  .scope RK nv <| .seq (sortIdxProg t nv kv KEY IN C OUT (scanPass t nv OUT KEY KEY RK)) k

theorem denseRankProg_wp {t nv kv KEY RK IN C OUT m N K : ℕ} {key : ℕ → ℕ} {k : Stmt}
    {Q : ℕ → HState → Prop} (hkey : ∀ i < N, i < m ∧ key i < K) (hw : N + K + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 11 < nv) (hkv : kv < t ∨ t + 11 < kv) (hd : [RK, IN, C, OUT].Nodup)
    (hK : KEY ∉ [RK, IN, C, OUT]) {σ : HState} (hcap : σ.used + 3 * N + K < 2 ^ w)
    (hl : ∀ A ∈ [RK, IN, C, OUT], A ∉ σ.live) (h0 : σ.var nv = N) (h1 : σ.var kv = K)
    (hKEY : σ.arr KEY = tab m key)
    (hk : ∀ τ, Ranked t RK (fun B => B = IN ∨ B = C ∨ B = OUT) N
        (fun i => rankBy key (List.range N) i) σ τ →
      WP w k (fun c τ' => Q (c + (40 * N + 7 * K + 25)) (τ'.free RK)) τ) :
    WP w (denseRankProg t nv kv KEY RK IN C OUT k) Q σ := by
  have n0 : ¬ Scratch t nv := by unfold Scratch; omega
  have k0 : ¬ Scratch t kv := by unfold Scratch; omega
  have n0' : nv < t ∨ t + 5 < nv := by omega
  have k0' : kv < t ∨ t + 5 < kv := by omega
  have wN : N + 1 < 2 ^ w := by omega
  have cN : σ.used + N < 2 ^ w := by omega
  have c₂ : σ.used + N + 2 * N + K < 2 ^ w := by omega
  have hK' : ∀ i < N, key i < 2 ^ w := fun i hi => by have := (hkey i hi).2; omega
  have e : ∀ c, 16 * N + 6 + (23 * N + 7 * K + 18) + c + N + 1 = c + (40 * N + 7 * K + 25) :=
    fun c => by omega
  have u : σ.used + N + 2 * N + K - K - N - N = σ.used + N := by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hK
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨⟨dRI, dRC, dRO⟩, ⟨dIC, dIO⟩, dCO, -⟩ := hd
  wp_simp [denseRankProg, h0, hl.1]
  refine ⟨cN, ?_⟩
  refine sortIdxProg_wp (m := m) (N := N) (K := K) (key := key) hkey (by omega) n0' k0'
    (Ne.symm hK.2.1) (Ne.symm dIC) (Ne.symm hK.2.2.1) (Ne.symm dIO) (Ne.symm hK.2.2.2)
    (Ne.symm dCO) (by rw [HState.used_alloc _ hl.1]; exact c₂) (by simp [Ne.symm dRI, hl.2.1])
    (by simp [Ne.symm dRO, hl.2.2.2]) (by simp [Ne.symm dRC, hl.2.2.1]) (by simp [h0])
    (by simp [h1]) (by simp [hK.1, hKEY]) fun τ hτ => ?_
  have hp := sortIdx_perm (key := key) (K := K) (N := N) fun i hi => (hkey i hi).2
  have hlen : (sortIdx key K N).length = N := length_sortIdx fun i hi => (hkey i hi).2
  have hmem : ∀ x ∈ sortIdx key K N, x < N := fun x hx => List.mem_range.1 (hp.mem_iff.1 hx)
  have hRKτ : τ.arr RK = tab N fun _ => 0 := by
    rw [hτ.keeps.arr _ (by simp only [not_or]; exact ⟨dRI, dRC, dRO⟩)]
    simp [replicate_eq_tab]
  refine (scanPass_wp (m := m) (m' := N) (a₁ := key) (a₂ := key) (rk₀ := fun _ => 0)
    (fun x hx => ⟨(hkey x (hmem x hx)).1, hmem x hx, hK' x (hmem x hx), hK' x (hmem x hx)⟩)
    (pairwise_sortIdx.imp fun h => by
      rw [Prod.Lex.toLex_le_toLex]
      rcases h with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, le_of_eq h⟩)
    (by rw [hlen]; exact wN) hnv dRO (fun h => hK.1 h.symm)
    (fun h => hK.1 h.symm) (by rw [hτ.keeps.var _ n0, hlen]; simp [h0]) hτ.out
    (by rw [hτ.keeps.arr _ (by simp only [not_or]; exact ⟨hK.2.1, hK.2.2.1,
      hK.2.2.2⟩)]; simp [hK.1, hKEY])
    (by rw [hτ.keeps.arr _ (by simp only [not_or]; exact ⟨hK.2.1, hK.2.2.1,
      hK.2.2.2⟩)]; simp [hK.1, hKEY]) hRKτ).mono
    fun c ρ ⟨hc, hR, _, hKρ, hLρ, hUρ⟩ => ?_

  have l₀ : ρ.live = C :: OUT :: IN :: RK :: σ.live := by rw [hLρ, hτ.live]; simp
  have u₁ := HState.used_free_eq l₀ (by simp [dCO, Ne.symm dIC, Ne.symm dRC, hl.2.2.1])
  have u₂ := HState.used_free_eq (σ := ρ.free C) (A := OUT) (L := IN :: RK :: σ.live) (by simp [l₀])
    (by simp [Ne.symm dIO, Ne.symm dRO, hl.2.2.2])
  have u₃ := HState.used_free_eq (σ := (ρ.free C).free OUT) (A := IN)
    (L := RK :: σ.live) (by simp [l₀])
    (by simp [Ne.symm dRI, hl.2.1])
  have aC : (ρ.arr C).length = K := by rw [hKρ.arr _ (fun h => dRC h.symm), hτ.ends, length_tab]
  have aO : (ρ.arr OUT).length = N := by rw [hKρ.arr _ (fun h => dRO h.symm), hτ.out, hlen]
  have aI : (ρ.arr IN).length = N := by
    rw [hKρ.arr _ (fun h => dRI h.symm), hτ.idx, List.length_range]
  refine (hk _ ⟨?_, ?_, ?_, ?_⟩).mono fun c' τ' h => ?_
  · simp only [HState.free_arr, dRI, dRC, dRO, ↓reduceIte]
    rw [hR]
    refine tab_congr fun x hx => ?_
    have hxl : x ∈ sortIdx key K N := hp.mem_iff.2 (List.mem_range.2 hx)
    simp only [hxl, ↓reduceIte]
    rw [rankBy_diag key hxl, rankBy_of_perm hp]
  · exact (((((Keeps.refl σ).alloc (Or.inl rfl) N).trans
      (hτ.keeps.mono (fun _ h => ScanVars.of_scratch h) fun _ h => Or.inr h)).trans
      (hKρ.mono (fun _ h => h) fun _ h => Or.inl h)).free (Or.inr (Or.inr (Or.inl rfl)))).free
      (Or.inr (Or.inr (Or.inr rfl))) |>.free (Or.inr (Or.inl rfl))
  · simp [l₀]
  · rw [u₃, u₂, u₁, hUρ, hτ.used, HState.used_alloc _ hl.1]
    simp only [HState.free_arr, dIC, dIO, Ne.symm dCO, ↓reduceIte, aC, aO, aI]
    exact u
  · rwa [hc, hlen, e]

end GraphLinear.Routines
