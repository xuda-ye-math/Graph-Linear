import GraphLinear.Routines.CountingSort

/-!
# Stable counting sort on the word RAM

`csortBody` runs the three passes of `GraphLinear.Routines.CountingSort` on arrays given by the
caller: it sorts the items of the array `IN` (the list `l`) stably by the keys `KEY[x] < K` into
the array `OUT`, using the zero-filled array `C` of length `K`, in exactly
`17 |l| + 6 K + 11` operations (`csortBody_wp`). Afterwards `OUT = csort key K l` and `C[c]` is
the end of the block of the key `c` in `OUT`.

`csortProg … k` allocates `OUT` (length `|l|`) and `C` (length `K`), sorts, and runs the
continuation `k` with the sorted items; sorting costs exactly `18 |l| + 7 K + 13` operations,
allocation and zero-filling included (`csortProg_wp` with the state description `CSorted`).

`sortIdxProg … k` sorts the indices `0, …, N - 1` of an array of keys: it allocates the array
`IN`, fills it with `0, …, N - 1` (`iotaPass`), and sorts it with `csortProg`; the continuation
sees `OUT = sortIdx key K N` after `23 N + 7 K + 18` operations (`sortIdxProg_wp`,
`IdxSorted`).

The routines use the scratch variables `t, …, t + 5` (`Scratch t`); the number of items is read
from the variable `nv` and the key bound from `kv`.
-/

namespace GraphLinear.Routines

open Structured Structured.Incidence

variable {w : ℕ}

/-- The scratch variables `t, …, t + 5` of the sorting routines. -/
def Scratch (t x : ℕ) : Prop := t ≤ x ∧ x ≤ t + 5

/-- The stable counting sort on arrays given by the caller: `one := 1`, then counting, prefix
sums and placement. -/
def csortBody (t nv kv IN KEY C OUT : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (countPass t nv IN KEY C) <|
    .seq (prefixPass t kv C) (placePass t nv IN KEY C OUT)

theorem keyed_fst_lt {key : ℕ → ℕ} {l : List ℕ} {m K : ℕ} (hl : ∀ x ∈ l, x < m ∧ key x < K) :
    ∀ p ∈ keyed key l, p.1 < K := by
  intro p hp
  simp only [keyed, List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact (hl x hx).2

theorem countPass_keeps {t nv IN KEY C : ℕ} {σ τ : HState}
    (hf : Frame (countPass t nv IN KEY C) σ τ)
    {A : ℕ → Prop} (hA : A C) : Keeps (Scratch t) A σ τ :=
  hf.keeps (fun x h => by
      simp only [countPass, countRound, Stmt.Assigns, false_or] at h
      unfold Scratch; omega)
    (fun B h => by
      simp only [countPass, countRound, Stmt.Writes, false_or, or_false] at h
      exact h ▸ hA)
    (by simp [countPass, countRound, Stmt.Reads]) (by simp [countPass, countRound, Stmt.Prints])
    (by simp [countPass, countRound, Stmt.Moves])

theorem prefixPass_keeps {t kv C : ℕ} {σ τ : HState} (hf : Frame (prefixPass t kv C) σ τ)
    {A : ℕ → Prop} (hA : A C) : Keeps (Scratch t) A σ τ :=
  hf.keeps (fun x h => by
      simp only [prefixPass, prefixRound, Stmt.Assigns, false_or] at h
      unfold Scratch; omega)
    (fun B h => by
      simp only [prefixPass, prefixRound, Stmt.Writes, false_or, or_false] at h
      exact h ▸ hA)
    (by simp [prefixPass, prefixRound, Stmt.Reads]) (by simp [prefixPass, prefixRound, Stmt.Prints])
    (by simp [prefixPass, prefixRound, Stmt.Moves])

theorem placePass_keeps {t nv IN KEY C OUT : ℕ} {σ τ : HState}
    (hf : Frame (placePass t nv IN KEY C OUT) σ τ) {A : ℕ → Prop} (hA : A C) (hA' : A OUT) :
    Keeps (Scratch t) A σ τ :=
  hf.keeps (fun x h => by
      simp only [placePass, placeRound, Stmt.Assigns, false_or] at h
      unfold Scratch; omega)
    (fun B h => by
      simp only [placePass, placeRound, Stmt.Writes, false_or, or_false] at h
      rcases h with rfl | rfl
      exacts [hA', hA])
    (by simp [placePass, placeRound, Stmt.Reads]) (by simp [placePass, placeRound, Stmt.Prints])
    (by simp [placePass, placeRound, Stmt.Moves])

theorem csortBody_wp {t nv kv IN KEY C OUT m K : ℕ} {key : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m ∧ key x < K) (hw : l.length + K + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 5 < nv) (hkv : kv < t ∨ t + 5 < kv)
    (hCI : C ≠ IN) (hCK : C ≠ KEY) (hOI : OUT ≠ IN) (hOK : OUT ≠ KEY) (hOC : OUT ≠ C)
    {σ : HState} (h0 : σ.var nv = l.length) (h1 : σ.var kv = K) (hIN : σ.arr IN = l)
    (hKEY : σ.arr KEY = tab m key) (hC : σ.arr C = tab K fun _ => 0)
    (hOUT : (σ.arr OUT).length = l.length) :
    WP w (csortBody t nv kv IN KEY C OUT) (fun c σ' => c = 17 * l.length + 6 * K + 11 ∧
      σ'.arr OUT = csort key K l ∧ σ'.arr C = tab K (fun c => off (keyed key l) (c + 1)) ∧
      σ'.var (t + 2) = 1 ∧ Keeps (Scratch t) (fun B => B = C ∨ B = OUT) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have hH := keyed_fst_lt hl
  have hsum : ∑ u ∈ Finset.range K, deg (keyed key l) u = l.length := by
    rw [← off, off_eq_length hH, length_keyed]
  have n2 : nv ≠ t + 2 := by omega
  have k2 : kv ≠ t + 2 := by omega
  wp_simp [csortBody]
  refine ⟨by omega, ?_⟩
  have K₁ : Keeps (Scratch t) (fun B => B = C ∨ B = OUT) σ (σ.setVar (t + 2) 1) :=
    (Keeps.refl σ).setVar ⟨by omega, by omega⟩ 1
  -- counting
  refine (((countPass_wp (m := m) (K := K) hl (by omega) hnv hCI hCK (by simp [h0, n2])
    (by simp) (by simp [hIN]) (by simp [hKEY]) (by simp [hC])).frame').used_frame
    fun A _ => by simp [countPass, countRound, Stmt.Pushes]).mono
    fun c₁ σ₂ ⟨⟨⟨hc₁, hC₂⟩, hf₂⟩, hu₂⟩ => ?_
  have K₂ := K₁.trans (countPass_keeps hf₂ (Or.inl rfl))
  have v₂ : σ₂.var (t + 2) = 1 := by
    rw [hf₂.var _ (by simp only [countPass, countRound, Stmt.Assigns, false_or]; omega)]; simp
  -- prefix sums
  refine (((prefixPass_wp (d := deg (keyed key l)) (by omega) (by omega) hkv
    (by rw [K₂.var _ (by unfold Scratch; omega), h1]) v₂ hC₂).frame').used_frame
    fun A _ => by simp [prefixPass, prefixRound, Stmt.Pushes]).mono
    fun c₂ σ₃ ⟨⟨⟨hc₂, hC₃⟩, hf₃⟩, hu₃⟩ => ?_
  have K₃ := K₂.trans (prefixPass_keeps hf₃ (Or.inl rfl))
  have v₃ : σ₃.var (t + 2) = 1 := by
    rw [hf₃.var _ (by simp only [prefixPass, prefixRound, Stmt.Assigns, false_or]; omega), v₂]
  have hO₃ : σ₃.arr OUT = σ.arr OUT := by
    rw [hf₃.arr _ (by simp [prefixPass, prefixRound, Stmt.Writes]; exact hOC),
      hf₂.arr _ (by simp [countPass, countRound, Stmt.Writes]; exact hOC)]
    simp
  -- placement
  refine (((placePass_wp (m := m) hl (by omega) hnv hCI hCK hOI hOK hOC
    (by rw [K₃.var _ (by unfold Scratch; omega), h0]) v₃
    (by rw [K₃.arr _ (by omega), hIN]) (by rw [K₃.arr _ (by omega), hKEY])
    ⟨by rw [hC₃]; exact tab_congr fun v _ => by simp [deg_nil, off],
      by rw [hO₃, hOUT, length_keyed], fun v _ k hk => by simp [deg_nil] at hk⟩).frame').used_frame
    fun A _ => by simp [placePass, placeRound, Stmt.Pushes]).mono
    fun c₃ σ₄ ⟨⟨⟨hc₃, hC₄, hN₄, hrows₄⟩, hf₄⟩, hu₄⟩ => ?_
  have K₄ := K₃.trans (placePass_keeps hf₄ (Or.inl rfl) (Or.inr rfl))
  refine ⟨by omega, ?_, ?_, ?_, K₄, by rw [hf₄.live, hf₃.live, hf₂.live]; rfl, by
    rw [hu₄, hu₃, hu₂]; rfl⟩
  · rw [csort_eq_rows]
    exact eq_rows hH hN₄ hrows₄
  · rw [hC₄]
    exact tab_congr fun v _ => (off_succ _ v).symm
  · rw [hf₄.var _ (by simp only [placePass, placeRound, Stmt.Assigns, false_or]; omega), v₃]

/-! ### The routine with its own arrays -/

/-- Allocate `OUT` (`nv` cells) and `C` (`kv` cells), sort the items of `IN` into `OUT`, and
run `k`. -/
def csortProg (t nv kv IN KEY C OUT : ℕ) (k : Stmt) : Stmt :=
  .scope OUT nv <| .scope C kv <| .seq (csortBody t nv kv IN KEY C OUT) k

/-- The state `τ` in which the continuation of `csortProg` starts, from the state `σ` before:
`OUT` holds the sorted items, `C[c]` the end of the block of the key `c`, the variable `t + 2`
holds `1`, nothing outside the scratch variables and the two new arrays has changed, and two
arrays of `|l| + K` cells are live. -/
structure CSorted (t C OUT K : ℕ) (key : ℕ → ℕ) (l : List ℕ) (σ τ : HState) : Prop where
  out : τ.arr OUT = csort key K l
  ends : τ.arr C = tab K fun c => off (keyed key l) (c + 1)
  one : τ.var (t + 2) = 1
  keeps : Keeps (Scratch t) (fun B => B = C ∨ B = OUT) σ τ
  live : τ.live = C :: OUT :: σ.live
  used : τ.used = σ.used + l.length + K

theorem csortProg_wp {t nv kv IN KEY C OUT m K : ℕ} {key : ℕ → ℕ} {l : List ℕ} {k : Stmt}
    {Q : ℕ → HState → Prop} (hl : ∀ x ∈ l, x < m ∧ key x < K) (hw : l.length + K + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 5 < nv) (hkv : kv < t ∨ t + 5 < kv)
    (hCI : C ≠ IN) (hCK : C ≠ KEY) (hOI : OUT ≠ IN) (hOK : OUT ≠ KEY) (hOC : OUT ≠ C)
    {σ : HState} (hcap : σ.used + l.length + K < 2 ^ w) (hlO : OUT ∉ σ.live)
    (hlC : C ∉ σ.live) (h0 : σ.var nv = l.length) (h1 : σ.var kv = K) (hIN : σ.arr IN = l)
    (hKEY : σ.arr KEY = tab m key)
    (hk : ∀ τ, CSorted t C OUT K key l σ τ →
      WP w k (fun c τ' => Q (c + (18 * l.length + 7 * K + 13)) ((τ'.free C).free OUT)) τ) :
    WP w (csortProg t nv kv IN KEY C OUT k) Q σ := by
  have hCO : C ≠ OUT := hOC.symm
  wp_simp [csortProg, h0, h1, hlO, hlC, hCO, HState.used_alloc]
  refine ⟨by omega, by omega, ?_⟩
  refine (csortBody_wp (m := m) hl hw hnv hkv hCI hCK hOI hOK hOC (by simp [h0]) (by simp [h1])
    (by simp [hIN, hCI.symm, hOI.symm]) (by simp [hKEY, hCK.symm, hOK.symm])
    (by simp [replicate_eq_tab]) (by simp [hOC])).mono
    fun c σ' ⟨hc, hO, hC', h2, hK, hL, hU⟩ => ?_
  refine (hk σ' ⟨hO, hC', h2, (((Keeps.refl σ).alloc (Or.inr rfl) _).alloc (Or.inl rfl) _).trans hK,
    by rw [hL]; simp, ?_⟩).mono fun c' τ' h => ?_
  · rw [hU, HState.used_alloc _ (by simp [hCO, hlC]), HState.used_alloc _ hlO]
  · rwa [show c + c' + K + 1 + l.length + 1 = c' + (18 * l.length + 7 * K + 13) by omega]

/-! ### Sorting the indices -/

/-- One round of filling: `A[j] := j; j := j + 1; f := j < N`. -/
def iotaRound (t nv A : ℕ) : Stmt :=
  .seq (.store A t t) <| .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- Fill the array `A` with `0, …, N - 1`. -/
def iotaPass (t nv A : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv)
    (.loop (t + 1) (iotaRound t nv A))

theorem iotaPass_core {t nv A N : ℕ} (hw : N + 1 < 2 ^ w) (hnv : nv < t ∨ t + 5 < nv)
    {σ : HState} (h0 : σ.var nv = N) (hA : (σ.arr A).length = N) :
    WP w (iotaPass t nv A) (fun c σ' => c = 4 * N + 4 ∧ σ'.arr A = List.range N ∧
      σ'.var (t + 2) = 1) σ := by
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n2 : nv ≠ t + 2 := by omega
  wp_simp [iotaPass, h0, n0, n2]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const N (fun i τ => τ.var t = i ∧
      τ.var (t + 1) = (if i < N then 1 else 0) ∧ τ.var nv = N ∧ τ.var (t + 2) = 1 ∧
      τ.arr A = tab N (fun u => if u < i then u else (σ.arr A)[u]?.getD 0)) 3 ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨ht, h1, h0, h2, hA⟩
    wp_simp [iotaRound, ht, h0, h2, hA, n0, n1, length_tab, set_tab]
    refine ⟨hi, by omega, by split_ifs <;> omega, tab_congr fun u _ => ?_⟩
    rw [Function.update_apply]
    by_cases hu : u = i
    · subst hu; simp
    · simp only [hu, ↓reduceIte]
      split_ifs <;> omega
  · rintro τ ⟨-, -, -, h2, hA⟩
    refine ⟨by ring, hA.trans ?_, h2⟩
    rw [tab_congr (g := id) fun u hu => by simp [hu]]
    simp [tab]
  · simp [h0, n0, n1, n2]
    exact eq_tab hA

theorem iotaPass_wp {t nv A N : ℕ} (hw : N + 1 < 2 ^ w) (hnv : nv < t ∨ t + 5 < nv)
    {σ : HState} (h0 : σ.var nv = N) (hA : (σ.arr A).length = N) :
    WP w (iotaPass t nv A) (fun c σ' => c = 4 * N + 4 ∧ σ'.arr A = List.range N ∧
      σ'.var (t + 2) = 1 ∧ Keeps (Scratch t) (fun B => B = A) σ σ' ∧ σ'.live = σ.live ∧
      σ'.used = σ.used) σ := by
  refine (((iotaPass_core hw hnv h0 hA).frame').used_frame
    fun B _ => by simp [iotaPass, iotaRound, Stmt.Pushes]).mono
    fun c σ' ⟨⟨⟨hc, hA', h2⟩, hf⟩, hu⟩ => ⟨hc, hA', h2, ?_, hf.live, hu⟩
  · exact hf.keeps (fun x h => by
      simp only [iotaPass, iotaRound, Stmt.Assigns, false_or] at h
      unfold Scratch; omega)
      (fun B h => by
        simp only [iotaPass, iotaRound, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [iotaPass, iotaRound, Stmt.Reads]) (by simp [iotaPass, iotaRound, Stmt.Prints])
      (by simp [iotaPass, iotaRound, Stmt.Moves])

/-- Allocate `IN` (`nv` cells), fill it with `0, …, N - 1`, sort it stably by the keys
`KEY[i]` into `OUT`, and run `k`. -/
def sortIdxProg (t nv kv KEY IN C OUT : ℕ) (k : Stmt) : Stmt :=
  .scope IN nv <| .seq (iotaPass t nv IN) (csortProg t nv kv IN KEY C OUT k)

/-- The state `τ` in which the continuation of `sortIdxProg` starts, from the state `σ`
before: `OUT` holds the sorted indices, `IN` the indices in increasing order, `C[c]` the number
of indices of key at most `c`, and nothing else has changed outside the scratch variables. -/
structure IdxSorted (t IN C OUT K N : ℕ) (key : ℕ → ℕ) (σ τ : HState) : Prop where
  out : τ.arr OUT = sortIdx key K N
  idx : τ.arr IN = List.range N
  ends : τ.arr C = tab K fun c => off (keyed key (List.range N)) (c + 1)
  one : τ.var (t + 2) = 1
  keeps : Keeps (Scratch t) (fun B => B = IN ∨ B = C ∨ B = OUT) σ τ
  live : τ.live = C :: OUT :: IN :: σ.live
  used : τ.used = σ.used + 2 * N + K

theorem sortIdxProg_wp {t nv kv KEY IN C OUT m N K : ℕ} {key : ℕ → ℕ} {k : Stmt}
    {Q : ℕ → HState → Prop} (hkey : ∀ i < N, i < m ∧ key i < K) (hw : N + K + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 5 < nv) (hkv : kv < t ∨ t + 5 < kv) (hIK : IN ≠ KEY)
    (hCI : C ≠ IN) (hCK : C ≠ KEY) (hOI : OUT ≠ IN) (hOK : OUT ≠ KEY) (hOC : OUT ≠ C)
    {σ : HState} (hcap : σ.used + 2 * N + K < 2 ^ w) (hlI : IN ∉ σ.live) (hlO : OUT ∉ σ.live)
    (hlC : C ∉ σ.live) (h0 : σ.var nv = N) (h1 : σ.var kv = K) (hKEY : σ.arr KEY = tab m key)
    (hk : ∀ τ, IdxSorted t IN C OUT K N key σ τ →
      WP w k (fun c τ' => Q (c + (23 * N + 7 * K + 18)) (((τ'.free C).free OUT).free IN)) τ) :
    WP w (sortIdxProg t nv kv KEY IN C OUT k) Q σ := by
  have n0 : ¬ Scratch t nv := by unfold Scratch; omega
  have k0 : ¬ Scratch t kv := by unfold Scratch; omega
  wp_simp [sortIdxProg, h0, hlI]
  refine ⟨by omega, ?_⟩
  refine (iotaPass_wp (A := IN) (N := N) (by omega) hnv (by simp [h0]) (by simp)).mono
    fun c₁ σ₂ ⟨hc₁, hA₂, _, hK₂, hL₂, hU₂⟩ => ?_
  have hl : ∀ x ∈ List.range N, x < m ∧ key x < K := fun x hx => hkey x (List.mem_range.1 hx)
  refine csortProg_wp (m := m) (l := List.range N) hl (by simpa using hw) hnv hkv hCI hCK hOI
    hOK hOC (by rw [hU₂, HState.used_alloc _ hlI]; simp; omega) (by rw [hL₂]; simp [hOI, hlO])
    (by rw [hL₂]; simp [hCI, hlC]) (by rw [hK₂.var _ n0]; simp [h0])
    (by rw [hK₂.var _ k0]; simp [h1]) (by rw [hA₂])
    (by rw [hK₂.arr _ hIK.symm]; simp [hKEY, hIK.symm])
    fun τ hτ => ?_
  have hKτ : Keeps (Scratch t) (fun B => B = IN ∨ B = C ∨ B = OUT) σ τ :=
    ((((Keeps.refl σ).alloc (Or.inl rfl) _).trans
      (hK₂.mono (fun _ h => h) fun _ h => Or.inl h))).trans
      (hτ.keeps.mono (fun _ h => h) fun _ h => Or.inr h)
  refine (hk τ ⟨hτ.out, by rw [hτ.keeps.arr _ (by simp [hCI.symm, hOI.symm])]; exact hA₂,
    hτ.ends, hτ.one, hKτ, by rw [hτ.live, hL₂]; simp, ?_⟩).mono fun c τ' h => ?_
  · rw [hτ.used, hU₂, HState.used_alloc _ hlI]
    simp only [List.length_range]
    omega
  · rwa [show c₁ + (c + (18 * (List.range N).length + 7 * K + 13)) + N + 1 =
      c + (23 * N + 7 * K + 18) by simp only [List.length_range]; omega]

end GraphLinear.Routines
