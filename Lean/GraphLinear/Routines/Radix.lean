import GraphLinear.Routines.CountingSortRun

/-!
# Lexicographic radix sort

Sorting the indices `0, …, N - 1` stably by a second key `k₂ < K₂` and then stably by a first
key `k₁ < K₁` sorts them by the pair `(k₁, k₂)` in lexicographic order, ties in increasing index
order: the result is the index sort by the combined key `k₁ K₂ + k₂` (`csort_sortIdx`), and
more generally a radix sort by a list of keys is the unique permutation ordered by the
lexicographic order of the key tuples (`eq_radix`).

`radix2Prog … k` runs the two counting sorts on the word RAM (`sortIdxProg` by `k₂`, then
`csortProg` by `k₁`) and runs `k` with the sorted indices in `OUT₂`; sorting costs exactly
`41 N + 7 K₁ + 7 K₂ + 31` operations, allocation and zero-filling included (`radix2Prog_wp`).
More keys are handled the same way, by nesting one more `csortProg` per key.
-/

namespace GraphLinear.Routines

open Structured Structured.Incidence

variable {w : ℕ}

/-! ### The functional statements -/

theorem byKey_combine {k₁ k₂ : ℕ → ℕ} {K₂ : ℕ} {r : ℕ → ℕ → Prop} {x y : ℕ}
    (hx : k₂ x < K₂) (h : ByKey k₁ (ByKey k₂ r) x y) :
    ByKey (fun i => k₁ i * K₂ + k₂ i) r x y := by
  unfold ByKey at h ⊢
  dsimp only
  rcases h with h | ⟨h₁, h | ⟨h₂, hr⟩⟩
  · left
    have h' : (k₁ x + 1) * K₂ ≤ k₁ y * K₂ := Nat.mul_le_mul_right _ h
    have e : (k₁ x + 1) * K₂ = k₁ x * K₂ + K₂ := by ring
    omega
  · left; rw [h₁]; omega
  · right; exact ⟨by rw [h₁, h₂], hr⟩

/-- **Two keys.** The stable sort by `k₁` of the index sort by `k₂` is the index sort by the
combined key `k₁ K₂ + k₂`: the indices in the lexicographic order of `(k₁, k₂)`, ties in
increasing index order. -/
theorem csort_sortIdx {k₁ k₂ : ℕ → ℕ} {K₁ K₂ N : ℕ} (h₁ : ∀ i < N, k₁ i < K₁)
    (h₂ : ∀ i < N, k₂ i < K₂) :
    csort k₁ K₁ (sortIdx k₂ K₂ N) = sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N := by
  have hlt : ∀ i < N, k₁ i * K₂ + k₂ i < K₁ * K₂ := fun i hi => by
    have h : (k₁ i + 1) * K₂ ≤ K₁ * K₂ := Nat.mul_le_mul_right K₂ (h₁ i hi)
    have e : (k₁ i + 1) * K₂ = k₁ i * K₂ + K₂ := by ring
    have := h₂ i hi
    omega
  rw [eq_sortIdx_iff hlt]
  have hp := sortIdx_perm h₂ (key := k₂)
  refine ⟨(csort_perm fun x hx => h₁ x (List.mem_range.1 (hp.mem_iff.1 hx))).trans hp, ?_⟩
  refine (List.Pairwise.and_mem.1 (pairwise_csort (key := k₁) (K := K₁)
    (pairwise_sortIdx (key := k₂) (K := K₂) (N := N)))).imp fun ⟨hx, _, h⟩ => ?_
  rw [mem_csort] at hx
  exact byKey_combine (h₂ _ (List.mem_range.1 (hp.mem_iff.1 hx.1))) h

/-- **Uniqueness of the radix sort.** For an asymmetric `r` and a list ordered by `r`, the
permutation of the list ordered by the lexicographic order of the key tuples, ties by `r`, is
the radix sort. -/
theorem eq_radix {ks : List ((ℕ → ℕ) × ℕ)} {r : ℕ → ℕ → Prop} {l : List ℕ}
    (hr : ∀ x y, r x y → ¬ r y x) (hl : l.Pairwise r) (hK : ∀ k ∈ ks, ∀ x ∈ l, k.1 x < k.2)
    {l' : List ℕ} (hp : l'.Perm l) (hs : l'.Pairwise (ByKeys ks r)) : l' = radix ks l := by
  refine List.Perm.eq_of_pairwise (fun x y _ _ h₁ h₂ => ?_) hs (pairwise_radix hl)
    (hp.trans (radix_perm hK).symm)
  exfalso
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact lt_asymm h₁ h₂
  · exact (ne_of_lt h₁) e₂.symm
  · exact (ne_of_lt h₂) e₁.symm
  · exact hr x y h₁ h₂

/-! ### The machine routine -/

/-- Sort the indices `0, …, N - 1` by `KEY₂` (bound in `kv₂`) and then by `KEY₁` (bound in
`kv₁`), and run `k` with the result in `OUT₂`. -/
def radix2Prog (t nv kv₁ kv₂ KEY₁ KEY₂ IN C₁ OUT₁ C₂ OUT₂ : ℕ) (k : Stmt) : Stmt :=
  sortIdxProg t nv kv₂ KEY₂ IN C₁ OUT₁ (csortProg t nv kv₁ OUT₁ KEY₁ C₂ OUT₂ k)

/-- The state `τ` in which the continuation of `radix2Prog` starts. -/
structure Radix2Sorted (t IN C₁ OUT₁ C₂ OUT₂ K₁ K₂ N : ℕ) (k₁ k₂ : ℕ → ℕ)
    (σ τ : HState) : Prop where
  out : τ.arr OUT₂ = sortIdx (fun i => k₁ i * K₂ + k₂ i) (K₁ * K₂) N
  out₁ : τ.arr OUT₁ = sortIdx k₂ K₂ N
  out₂ : τ.arr OUT₂ = csort k₁ K₁ (sortIdx k₂ K₂ N)
  ends₂ : τ.arr C₂ = tab K₁ fun c => Incidence.off (keyed k₁ (sortIdx k₂ K₂ N)) (c + 1)
  one : τ.var (t + 2) = 1
  keeps : Keeps (Scratch t) (fun B => B = IN ∨ B = C₁ ∨ B = OUT₁ ∨ B = C₂ ∨ B = OUT₂) σ τ
  live : τ.live = C₂ :: OUT₂ :: C₁ :: OUT₁ :: IN :: σ.live
  used : τ.used = σ.used + 3 * N + K₁ + K₂

theorem radix2Prog_wp {t nv kv₁ kv₂ KEY₁ KEY₂ IN C₁ OUT₁ C₂ OUT₂ m N K₁ K₂ : ℕ}
    {k₁ k₂ : ℕ → ℕ} {k : Stmt} {Q : ℕ → HState → Prop}
    (hkey : ∀ i < N, i < m ∧ k₁ i < K₁ ∧ k₂ i < K₂) (hw : N + K₁ + K₂ + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 5 < nv) (hkv₁ : kv₁ < t ∨ t + 5 < kv₁) (hkv₂ : kv₂ < t ∨ t + 5 < kv₂)
    (hd : [IN, C₁, OUT₁, C₂, OUT₂].Nodup) (hK₁ : KEY₁ ∉ [IN, C₁, OUT₁, C₂, OUT₂])
    (hK₂ : KEY₂ ∉ [IN, C₁, OUT₁, C₂, OUT₂]) {σ : HState}
    (hcap : σ.used + 3 * N + K₁ + K₂ < 2 ^ w)
    (hl : ∀ A ∈ [IN, C₁, OUT₁, C₂, OUT₂], A ∉ σ.live) (h0 : σ.var nv = N)
    (h1 : σ.var kv₁ = K₁) (h2 : σ.var kv₂ = K₂) (hKEY₁ : σ.arr KEY₁ = tab m k₁)
    (hKEY₂ : σ.arr KEY₂ = tab m k₂)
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
    (OUT := OUT₁) (m := m) (N := N) (K := K₂) (key := k₂)
    (k := csortProg t nv kv₁ OUT₁ KEY₁ C₂ OUT₂ k) (fun i hi => ⟨(hkey i hi).1, (hkey i hi).2.2⟩)
    w₂ hnv hkv₂ (Ne.symm hK₂.1) (Ne.symm dIC₁) (Ne.symm hK₂.2.1) (Ne.symm dIO₁)
    (Ne.symm hK₂.2.2.1) (Ne.symm dC₁O₁) c₂ hl.1 hl.2.2.1 hl.2.1 h0 h2 hKEY₂ fun τ hτ => ?_
  have hlen : (sortIdx k₂ K₂ N).length = N := length_sortIdx fun i hi => (hkey i hi).2.2
  have hp := sortIdx_perm (key := k₂) (K := K₂) fun i hi => (hkey i hi).2.2
  refine csortProg_wp (m := m) (l := sortIdx k₂ K₂ N) (fun x hx => ?_) (by rw [hlen]; exact w₁)
    hnv hkv₁ (Ne.symm dO₁C₂) (Ne.symm hK₁.2.2.2.1) (Ne.symm dO₁O₂) (Ne.symm hK₁.2.2.2.2)
    (Ne.symm dC₂O₂) (by rw [hτ.used, hlen]; exact c₁)
    (by rw [hτ.live]; simp [Ne.symm dIO₂, Ne.symm dC₁O₂, Ne.symm dO₁O₂, hl.2.2.2.2])
    (by rw [hτ.live]; simp [Ne.symm dIC₂, Ne.symm dC₁C₂, Ne.symm dO₁C₂, hl.2.2.2.1])
    (by rw [hτ.keeps.var _ n0, h0, hlen]) (by rw [hτ.keeps.var _ k0, h1]) hτ.out
    (by rw [hτ.keeps.arr _ (by simp only [not_or]; exact ⟨hK₁.1, hK₁.2.1,
      hK₁.2.2.1⟩), hKEY₁]) fun ρ hρ => ?_
  · have := hkey x (List.mem_range.1 (hp.mem_iff.1 hx))
    exact ⟨this.1, this.2.1⟩
  have hk₁ : ∀ i < N, k₁ i < K₁ := fun i hi => (hkey i hi).2.1
  have hk₂ : ∀ i < N, k₂ i < K₂ := fun i hi => (hkey i hi).2.2
  refine (hk ρ ⟨by rw [hρ.out, csort_sortIdx hk₁ hk₂], ?_, hρ.out, hρ.ends, hρ.one, ?_, ?_,
    ?_⟩).mono
    fun c ρ' h => ?_
  · rw [hρ.keeps.arr _ (by simp only [not_or]; exact ⟨dO₁C₂, dO₁O₂⟩), hτ.out]
  · exact (hτ.keeps.mono (fun _ h => h) fun _ h => h.imp_right (Or.imp_right Or.inl)).trans
      (hρ.keeps.mono (fun _ h => h) fun _ h => Or.inr (Or.inr (Or.inr h)))
  · rw [hρ.live, hτ.live]
  · rw [hρ.used, hτ.used, hlen, u]
  · rwa [hlen, e]

end GraphLinear.Routines
