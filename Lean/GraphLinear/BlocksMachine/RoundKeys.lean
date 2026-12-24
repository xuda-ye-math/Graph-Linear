import GraphLinear.Routines.DenseRank2

/-!
# Dense ranks of pairs of keys stored in arrays of different lengths

The rules `scanPass_wp`, `radix2Prog_wp` and `denseRank2Prog_wp` of the routines read both keys
from arrays of one common length `m`. A counting round on rows reads its first key (the old
colours) from a capacity array, whose length is any `m₁ ≥ N`, and its second key (the shortlex
ranks) from a scratch array of exactly `N` cells. The rules here are the same rules with the two
key arrays of lengths `m₁` and `m₂`; the routines only read the cells `0, …, N - 1`, so the
statements and the costs are unchanged.
-/

namespace GraphLinear.BlocksMachine.RoundKeys

open Structured Structured.Incidence Routines

variable {w : ℕ}

theorem scanPass_core_len {t nv S A₁ A₂ RK m₁ m₂ m' : ℕ} {a₁ a₂ rk₀ : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m₁ ∧ x < m₂ ∧ x < m' ∧ a₁ x < 2 ^ w ∧ a₂ x < 2 ^ w)
    (hs : l.Pairwise fun x y => toLex (a₁ x, a₂ x) ≤ toLex (a₁ y, a₂ y))
    (hw : l.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 11 < nv)
    (hRS : RK ≠ S) (hR₁ : RK ≠ A₁) (hR₂ : RK ≠ A₂) {σ : HState}
    (h0 : σ.var nv = l.length) (hS : σ.arr S = l) (hA₁ : σ.arr A₁ = tab m₁ a₁)
    (hA₂ : σ.arr A₂ = tab m₂ a₂) (hRK : σ.arr RK = tab m' rk₀) :
    WP w (scanPass t nv S A₁ A₂ RK) (fun c σ' => c = 16 * l.length + 6 ∧
      σ'.arr RK = tab m' (fun x => if x ∈ l then rankBy (fun x => toLex (a₁ x, a₂ x)) l x
        else rk₀ x) ∧ σ'.var (t + 2) = 1) σ := by
  set key : ℕ → ℕ ×ₗ ℕ := fun x => toLex (a₁ x, a₂ x) with hkey
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n2 : nv ≠ t + 2 := by omega
  have n3 : nv ≠ t + 3 := by omega
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  have n6 : nv ≠ t + 6 := by omega
  have n7 : nv ≠ t + 7 := by omega
  have n8 : nv ≠ t + 8 := by omega
  have n9 : nv ≠ t + 9 := by omega
  have n10 : nv ≠ t + 10 := by omega
  have n11 : nv ≠ t + 11 := by omega
  wp_simp [scanPass, h0, n0, n2, n8, n11]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const l.length (fun i τ => τ.var t = i ∧
      τ.var (t + 1) = (if i < l.length then 1 else 0) ∧ τ.var nv = l.length ∧
      τ.var (t + 2) = 1 ∧ τ.arr S = l ∧ τ.arr A₁ = tab m₁ a₁ ∧ τ.arr A₂ = tab m₂ a₂ ∧
      τ.arr RK = tab m' (fun x => if x ∈ l.take i then rankBy key l x else rk₀ x) ∧
      ((i = 0 ∧ τ.var (t + 11) = 0 ∧ τ.var (t + 8) = 0) ∨
        (0 < i ∧ τ.var (t + 11) = 1 ∧ τ.var (t + 8) = rankBy key l (l.getD (i - 1) 0) ∧
          τ.var (t + 6) = a₁ (l.getD (i - 1) 0) ∧ τ.var (t + 7) = a₂ (l.getD (i - 1) 0))))
    15 ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨ht, h1, h0, h2, hS, hA₁, hA₂, hRK, hprev⟩
    obtain ⟨hxm₁, hxm₂, hxm', hw₁, hw₂⟩ := hl l[i] (List.getElem_mem hi)
    have hr : rankBy key l l[i] < l.length := rankBy_lt_length (List.getElem_mem hi)
    have hnew : ∀ v : ℕ, (1 - (if a₁ l[i] = τ.var (t + 6) then 1 else 0) *
        (if a₂ l[i] = τ.var (t + 7) then 1 else 0)) * τ.var (t + 11) + τ.var (t + 8) = v →
        v = rankBy key l l[i] := by
      intro v hv
      rcases hprev with ⟨rfl, g, r⟩ | ⟨hi0, g, r, p₁, p₂⟩
      · rw [g, r] at hv
        simp only [Nat.mul_zero, Nat.zero_add] at hv
        rw [← hv]
        exact (rankBy_zero (hs.imp fun h => h) (by omega)).symm
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : l.getD j 0 = l[j] := List.getD_eq_getElem _ _ (by omega)
        rw [Nat.add_sub_cancel, hj] at r p₁ p₂
        rw [g, r, p₁, p₂, step_eq] at hv
        rw [← hv, rankBy_succ (hs.imp fun h => h) hi, Nat.add_comm]
    wp_simp [scanRound, ht, h0, h2, hS, hA₁, hA₂, hRK, n0, n1, n3, n4, n5, n6, n7, n8, n9, n10,
      n11, hRS, hR₁, hR₂, hRS.symm, hR₁.symm, hR₂.symm, List.getElem?_eq_getElem hi,
      getD_tab _ hxm₁, getD_tab _ hxm₂, length_tab, set_tab]
    have hsum := hnew _ rfl
    have htake : l.take (i + 1) = l.take i ++ [l[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hgd : l.getD (i + 1 - 1) 0 = l[i] := by
      rw [Nat.add_sub_cancel]; exact List.getD_eq_getElem _ _ hi
    have hg : τ.var (t + 11) ≤ 1 := by rcases hprev with ⟨-, g, -⟩ | ⟨-, g, -⟩ <;> omega
    refine ⟨hi, hxm₁, hxm₂, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by rw [Nat.add_comm, hsum]; omega, hxm', by omega, by omega, by omega, by omega,
      by split_ifs <;> omega, tab_congr fun x _ => ?_, Or.inr ⟨by omega,
        by rw [Nat.add_comm, hsum, hgd], by rw [hgd]; ring, by rw [hgd]; ring⟩⟩
    rw [Function.update_apply, htake]
    by_cases hx : x = l[i]
    · subst hx
      simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
      rw [Nat.add_comm, hsum]
    · simp only [hx, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
  · rintro τ ⟨-, -, -, h2, -, -, -, hRK, -⟩
    refine ⟨by ring, ?_, h2⟩
    rwa [List.take_length] at hRK
  · simp [hS, hA₁, hA₂, hRK, n0, n1, n2, n8, n11, h0]

/-- `scanPass_wp` with key arrays of lengths `m₁` and `m₂`. -/
theorem scanPass_wp_len {t nv S A₁ A₂ RK m₁ m₂ m' : ℕ} {a₁ a₂ rk₀ : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m₁ ∧ x < m₂ ∧ x < m' ∧ a₁ x < 2 ^ w ∧ a₂ x < 2 ^ w)
    (hs : l.Pairwise fun x y => toLex (a₁ x, a₂ x) ≤ toLex (a₁ y, a₂ y))
    (hw : l.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 11 < nv)
    (hRS : RK ≠ S) (hR₁ : RK ≠ A₁) (hR₂ : RK ≠ A₂) {σ : HState}
    (h0 : σ.var nv = l.length) (hS : σ.arr S = l) (hA₁ : σ.arr A₁ = tab m₁ a₁)
    (hA₂ : σ.arr A₂ = tab m₂ a₂) (hRK : σ.arr RK = tab m' rk₀) :
    WP w (scanPass t nv S A₁ A₂ RK) (fun c σ' => c = 16 * l.length + 6 ∧
      σ'.arr RK = tab m' (fun x => if x ∈ l then rankBy (fun x => toLex (a₁ x, a₂ x)) l x
        else rk₀ x) ∧ σ'.var (t + 2) = 1 ∧ Keeps (ScanVars t) (fun B => B = RK) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ :=
  (((scanPass_core_len hl hs hw hnv hRS hR₁ hR₂ h0 hS hA₁ hA₂ hRK).frame').used_frame
    fun B _ => by simp [scanPass, scanRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hR, h2⟩, hf⟩, hu⟩ => ⟨hc, hR, h2, hf.keeps (fun x h => by
        simp only [scanPass, scanRound, Stmt.Assigns, false_or] at h
        unfold ScanVars; omega)
      (fun B h => by
        simp only [scanPass, scanRound, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [scanPass, scanRound, Stmt.Reads]) (by simp [scanPass, scanRound, Stmt.Prints])
      (by simp [scanPass, scanRound, Stmt.Moves]), hf.live, hu⟩

/-- `radix2Prog_wp` with key arrays of lengths `m₁` and `m₂`. -/
theorem radix2Prog_wp_len {t nv kv₁ kv₂ KEY₁ KEY₂ IN C₁ OUT₁ C₂ OUT₂ m₁ m₂ N K₁ K₂ : ℕ}
    {k₁ k₂ : ℕ → ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    (hkey : ∀ i < N, i < m₁ ∧ i < m₂ ∧ k₁ i < K₁ ∧ k₂ i < K₂) (hw : N + K₁ + K₂ + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 5 < nv) (hkv₁ : kv₁ < t ∨ t + 5 < kv₁) (hkv₂ : kv₂ < t ∨ t + 5 < kv₂)
    (hd : [IN, C₁, OUT₁, C₂, OUT₂].Nodup) (hK₁ : KEY₁ ∉ [IN, C₁, OUT₁, C₂, OUT₂])
    (hK₂ : KEY₂ ∉ [IN, C₁, OUT₁, C₂, OUT₂]) {σ : HState}
    (hcap : σ.used + 3 * N + K₁ + K₂ < 2 ^ w)
    (hl : ∀ A ∈ [IN, C₁, OUT₁, C₂, OUT₂], A ∉ σ.live) (h0 : σ.var nv = N)
    (h1 : σ.var kv₁ = K₁) (h2 : σ.var kv₂ = K₂) (hKEY₁ : σ.arr KEY₁ = tab m₁ k₁)
    (hKEY₂ : σ.arr KEY₂ = tab m₂ k₂)
    (hk : ∀ τ, Radix2Sorted t IN C₁ OUT₁ C₂ OUT₂ K₁ K₂ N k₁ k₂ σ τ →
      WP w k (fun c τ' => Q (c + (41 * N + 7 * K₁ + 7 * K₂ + 31))
        (((((τ'.free C₂).free OUT₂).free C₁).free OUT₁).free IN)) τ) :
    WP w (radix2Prog t nv kv₁ kv₂ KEY₁ KEY₂ IN C₁ OUT₁ C₂ OUT₂ k) Q σ := by
  unfold radix2Prog
  have n0 : ¬ Scratch t nv := by unfold Scratch; omega
  have k0 : ¬ Scratch t kv₁ := by unfold Scratch; omega
  have w₂ : N + K₂ + 1 < 2 ^ w := by omega
  have c₂ : σ.used + 2 * N + K₂ < 2 ^ w := by omega
  have w₁ : N + K₁ + 1 < 2 ^ w := by omega
  have c₁ : σ.used + 2 * N + K₂ + N + K₁ < 2 ^ w := by omega
  have u : σ.used + 2 * N + K₂ + N + K₁ = σ.used + 3 * N + K₁ + K₂ := by omega
  have e : ∀ c, c + (18 * N + 7 * K₁ + 13) + (23 * N + 7 * K₂ + 18) =
      c + (41 * N + 7 * K₁ + 7 * K₂ + 31) := fun c => by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hK₁ hK₂
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨⟨dIC₁, dIO₁, dIC₂, dIO₂⟩, ⟨dC₁O₁, dC₁C₂, dC₁O₂⟩, ⟨dO₁C₂, dO₁O₂⟩, dC₂O₂, -⟩ := hd
  refine sortIdxProg_wp (t := t) (nv := nv) (kv := kv₂) (KEY := KEY₂) (IN := IN) (C := C₁)
    (OUT := OUT₁) (m := m₂) (N := N) (K := K₂) (key := k₂)
    (k := csortProg t nv kv₁ OUT₁ KEY₁ C₂ OUT₂ k)
    (fun i hi => ⟨(hkey i hi).2.1, (hkey i hi).2.2.2⟩)
    w₂ hnv hkv₂ (Ne.symm hK₂.1) (Ne.symm dIC₁) (Ne.symm hK₂.2.1) (Ne.symm dIO₁)
    (Ne.symm hK₂.2.2.1) (Ne.symm dC₁O₁) c₂ hl.1 hl.2.2.1 hl.2.1 h0 h2 hKEY₂ fun τ hτ => ?_
  have hlen : (sortIdx k₂ K₂ N).length = N := length_sortIdx fun i hi => (hkey i hi).2.2.2
  have hp := sortIdx_perm (key := k₂) (K := K₂) fun i hi => (hkey i hi).2.2.2
  refine csortProg_wp (m := m₁) (l := sortIdx k₂ K₂ N) (fun x hx => ?_)
    (by rw [hlen]; exact w₁)
    hnv hkv₁ (Ne.symm dO₁C₂) (Ne.symm hK₁.2.2.2.1) (Ne.symm dO₁O₂) (Ne.symm hK₁.2.2.2.2)
    (Ne.symm dC₂O₂) (by rw [hτ.used, hlen]; exact c₁)
    (by rw [hτ.live]; simp [Ne.symm dIO₂, Ne.symm dC₁O₂, Ne.symm dO₁O₂, hl.2.2.2.2])
    (by rw [hτ.live]; simp [Ne.symm dIC₂, Ne.symm dC₁C₂, Ne.symm dO₁C₂, hl.2.2.2.1])
    (by rw [hτ.keeps.var _ n0, h0, hlen]) (by rw [hτ.keeps.var _ k0, h1]) hτ.out
    (by rw [hτ.keeps.arr _ (by simp only [not_or]; exact ⟨hK₁.1, hK₁.2.1,
      hK₁.2.2.1⟩), hKEY₁]) fun ρ hρ => ?_
  · have := hkey x (List.mem_range.1 (hp.mem_iff.1 hx))
    exact ⟨this.1, this.2.2.1⟩
  have hk₁ : ∀ i < N, k₁ i < K₁ := fun i hi => (hkey i hi).2.2.1
  have hk₂ : ∀ i < N, k₂ i < K₂ := fun i hi => (hkey i hi).2.2.2
  refine (hk ρ ⟨by rw [hρ.out, csort_sortIdx hk₁ hk₂], ?_, hρ.out, hρ.ends, hρ.one, ?_, ?_,
    ?_⟩).mono
    fun c ρ' h => ?_
  · rw [hρ.keeps.arr _ (by simp only [not_or]; exact ⟨dO₁C₂, dO₁O₂⟩), hτ.out]
  · exact (hτ.keeps.mono (fun _ h => h) fun _ h => h.imp_right (Or.imp_right Or.inl)).trans
      (hρ.keeps.mono (fun _ h => h) fun _ h => Or.inr (Or.inr (Or.inr h)))
  · rw [hρ.live, hτ.live]
  · rw [hρ.used, hτ.used, hlen, u]
  · rwa [hlen, e]

/-- `denseRank2Prog_wp` with key arrays of lengths `m₁` and `m₂`. -/
theorem denseRank2Prog_wp_len
    {t nv kv₁ kv₂ KEY₁ KEY₂ RK IN C₁ OUT₁ C₂ OUT₂ m₁ m₂ N K₁ K₂ : ℕ}
    {k₁ k₂ : ℕ → ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    (hkey : ∀ i < N, i < m₁ ∧ i < m₂ ∧ k₁ i < K₁ ∧ k₂ i < K₂) (hw : N + K₁ + K₂ + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 11 < nv) (hkv₁ : kv₁ < t ∨ t + 11 < kv₁)
    (hkv₂ : kv₂ < t ∨ t + 11 < kv₂) (hd : [RK, IN, C₁, OUT₁, C₂, OUT₂].Nodup)
    (hK₁ : KEY₁ ∉ [RK, IN, C₁, OUT₁, C₂, OUT₂]) (hK₂ : KEY₂ ∉ [RK, IN, C₁, OUT₁, C₂, OUT₂])
    {σ : HState} (hcap : σ.used + 4 * N + K₁ + K₂ < 2 ^ w)
    (hl : ∀ A ∈ [RK, IN, C₁, OUT₁, C₂, OUT₂], A ∉ σ.live) (h0 : σ.var nv = N)
    (h1 : σ.var kv₁ = K₁) (h2 : σ.var kv₂ = K₂) (hKEY₁ : σ.arr KEY₁ = tab m₁ k₁)
    (hKEY₂ : σ.arr KEY₂ = tab m₂ k₂)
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
  have hk₁ : ∀ i < N, k₁ i < K₁ := fun i hi => (hkey i hi).2.2.1
  have hk₂ : ∀ i < N, k₂ i < K₂ := fun i hi => (hkey i hi).2.2.2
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
  refine radix2Prog_wp_len (N := N) (K₁ := K₁) (K₂ := K₂) (k₁ := k₁) (k₂ := k₂) hkey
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
  have hKτ₁ : τ.arr KEY₁ = tab m₁ k₁ := by
    rw [hτ.keeps.arr _ fun h => hK₁' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)]
    simp [hKR₁, hKEY₁]
  have hKτ₂ : τ.arr KEY₂ = tab m₂ k₂ := by
    rw [hτ.keeps.arr _ fun h => hK₂' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)]
    simp [hKR₂, hKEY₂]
  have nI : RK ≠ IN := fun h => hW IN (Or.inl rfl) h.symm
  have nC₁ : RK ≠ C₁ := fun h => hW C₁ (Or.inr (Or.inl rfl)) h.symm
  have nO₁ : RK ≠ OUT₁ := fun h => hW OUT₁ (Or.inr (Or.inr (Or.inl rfl))) h.symm
  have nC₂ : RK ≠ C₂ := fun h => hW C₂ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h.symm
  have nO₂ : RK ≠ OUT₂ := fun h => hW OUT₂ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h.symm
  refine (scanPass_wp_len (m' := N) (a₁ := k₁) (a₂ := k₂) (rk₀ := fun _ => 0)
    (fun x hx => ⟨(hkey x (hmem x hx)).1, (hkey x (hmem x hx)).2.1, hmem x hx,
      (hK' x (hmem x hx)).1,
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


end GraphLinear.BlocksMachine.RoundKeys
