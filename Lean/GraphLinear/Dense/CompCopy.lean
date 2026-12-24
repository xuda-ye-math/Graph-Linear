import GraphLinear.Dense.CompFam
import GraphLinear.Routines.DenseRank2

/-!
# Gathering and scattering along a list of vertices

Two loops over the list `K` of the remaining vertices in the array `d + 21` (`|K|` in the
variable `v + 26`, the constant `1` in `v + 21`):

* `gatherCols v d`: `COL[i] := d[K[i]]` into the array `d + 26` (`gatherCols_wp`);
* `storeRanks v d`: `d + 10[K[i]] := RK[i]` from the array `d + 60` (`storeRanks_wp`).

Each costs at most `6 |K| + 3` operations and uses the variables `v + 23, v + 24, v + 25,
v + 29`. `colTail v d` gathers the colours of `K` into the scoped array `d + 26`, ranks the
pairs (colour, `r i`) with `denseRank2Prog` into `d + 60` and scatters the ranks to
`d + 10[K[i]]` (`colTail_wp`, at most `78 |K| + 7 n + 46` operations).
-/

namespace GraphLinear.Dense.Comp

open Finset Structured Routines

variable {w : ℕ}

/-- `COL[i] := d[K[i]]` for `i < |K|`. -/
def gatherCols (v d : ℕ) : Stmt :=
  forLoop (v + 23) (v + 26) (v + 24) (v + 21)
    (.seq (.load (v + 29) (d + 21) (v + 23)) <|
      .seq (.load (v + 25) d (v + 29)) (.store (d + 26) (v + 23) (v + 25)))

/-- `d + 10[K[i]] := RK[i]` for `i < |K|`. -/
def storeRanks (v d : ℕ) : Stmt :=
  forLoop (v + 23) (v + 26) (v + 24) (v + 21)
    (.seq (.load (v + 29) (d + 21) (v + 23)) <|
      .seq (.load (v + 25) (d + 60) (v + 23)) (.store (d + 10) (v + 29) (v + 25)))

theorem gatherCols_wp {v d : ℕ} {K : List ℕ} {σ : HState} (h26 : σ.var (v + 26) = K.length)
    (h1 : σ.var (v + 21) = 1) (h21 : σ.arr (d + 21) = K) (hK : ∀ x ∈ K, x < (σ.arr d).length)
    (hC : (σ.arr (d + 26)).length = K.length) (hw : K.length + 1 < 2 ^ w) :
    WP w (gatherCols v d) (fun c τ => c ≤ 6 * K.length + 3 ∧
      τ.arr (d + 26) = tab K.length (fun i => (σ.arr d)[K.getD i 0]?.getD 0) ∧
      Keeps (fun x => x = v + 23 ∨ x = v + 24 ∨ x = v + 25 ∨ x = v + 29)
        (· = d + 26) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine (((?_ : WP w (gatherCols v d) (fun c τ => c ≤ 6 * K.length + 3 ∧
      τ.arr (d + 26) = tab K.length (fun i => (σ.arr d)[K.getD i 0]?.getD 0)) σ).frame').used_frame
      fun B _ => by simp [gatherCols, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [gatherCols, forLoop, Stmt.Assigns, or_false] at h
        omega)
      (fun B h => by simpa [gatherCols, forLoop, Stmt.Writes] using h)
      (by simp [gatherCols, forLoop, Stmt.Reads]) (by simp [gatherCols, forLoop, Stmt.Prints])
      (by simp [gatherCols, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const K.length (fun k ρ => ρ.arr d = σ.arr d ∧ ρ.arr (d + 21) = K ∧
      ρ.arr (d + 26) = tab K.length
        (fun i => if i < k then (σ.arr d)[K.getD i 0]?.getD 0 else (σ.arr (d + 26))[i]?.getD 0))
    3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) h26 h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, h21, by simp only [Nat.not_lt_zero, ↓reduceIte]; exact eq_tab hC⟩
    (fun k ρ hk ⟨hd, h21', hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hKk : (ρ.arr (d + 21))[k]?.getD 0 = K.getD k 0 := by
      rw [h21']; rfl
    have hlt : K.getD k 0 < (σ.arr d).length := by
      rw [List.getD_eq_getElem _ _ hk]; exact hK _ (List.getElem_mem hk)
    wp_simp [hi, hKk, hd, hP, h21', show d ≠ d + 26 by omega, show d + 21 ≠ d + 26 by omega]
    refine ⟨hk, hlt, by simpa using hk, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun i hi' => ?_
    rw [Function.update_apply]
    by_cases h₁ : i = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hP]
    exact tab_congr fun i hi => by simp [hi]

theorem storeRanks_wp {v d : ℕ} {K : List ℕ} {r : ℕ → ℕ} {σ : HState}
    (h26 : σ.var (v + 26) = K.length) (h1 : σ.var (v + 21) = 1) (h21 : σ.arr (d + 21) = K)
    (hnd : K.Nodup) (hK : ∀ x ∈ K, x < (σ.arr (d + 10)).length)
    (h60 : σ.arr (d + 60) = tab K.length r) (hw : K.length + 1 < 2 ^ w) :
    WP w (storeRanks v d) (fun c τ => c ≤ 6 * K.length + 3 ∧
      τ.arr (d + 10) = tab (σ.arr (d + 10)).length (fun y =>
        if y ∈ K then r (K.idxOf y) else (σ.arr (d + 10))[y]?.getD 0) ∧
      Keeps (fun x => x = v + 23 ∨ x = v + 24 ∨ x = v + 25 ∨ x = v + 29)
        (· = d + 10) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set N := (σ.arr (d + 10)).length with hN
  refine (((?_ : WP w (storeRanks v d) (fun c τ => c ≤ 6 * K.length + 3 ∧
      τ.arr (d + 10) = tab N (fun y =>
        if y ∈ K then r (K.idxOf y) else (σ.arr (d + 10))[y]?.getD 0)) σ).frame').used_frame
      fun B _ => by simp [storeRanks, forLoop, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ => ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [storeRanks, forLoop, Stmt.Assigns, or_false] at h
        omega)
      (fun B h => by simpa [storeRanks, forLoop, Stmt.Writes] using h)
      (by simp [storeRanks, forLoop, Stmt.Reads]) (by simp [storeRanks, forLoop, Stmt.Prints])
      (by simp [storeRanks, forLoop, Stmt.Moves]), hf.live, hu⟩
  refine forLoop_wp_const K.length (fun k ρ => ρ.arr (d + 60) = tab K.length r ∧
      ρ.arr (d + 21) = K ∧ ρ.arr (d + 10) = tab N (fun y =>
        if y ∈ K.take k then r (K.idxOf y) else (σ.arr (d + 10))[y]?.getD 0))
    3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) h26 h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨h60, h21, by simp only [List.take_zero, List.not_mem_nil, ↓reduceIte]; exact eq_tab rfl⟩
    (fun k ρ hk ⟨h60', h21', hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, hP⟩ _ _ _ _ => ⟨by omega, by rw [hP, List.take_length]⟩)
  have hKk : (ρ.arr (d + 21))[k]?.getD 0 = K[k] := by
    rw [h21', List.getElem?_eq_getElem hk]; rfl
  have hlt : K[k] < N := hK _ (List.getElem_mem hk)
  wp_simp [hi, hKk, h60', hP, getD_tab _ hk, show d + 21 ≠ d + 10 by omega,
    show d + 60 ≠ d + 10 by omega]
  refine ⟨by simpa [h21'] using hk, by simpa using hk, by simpa using hlt, by omega, ?_⟩
  refine ⟨h21', ?_⟩
  rw [set_tab]
  refine tab_congr fun y hy => ?_
  rw [Function.update_apply]
  have htk : K.take (k + 1) = K.take k ++ [K[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  by_cases h₁ : y = K[k]
  · simp only [h₁, ↓reduceIte, htk, List.mem_append, List.mem_singleton, or_true,
      hnd.idxOf_getElem k hk]
  · simp only [h₁, ↓reduceIte, htk, List.mem_append, List.mem_singleton, or_false]

/-! ### The ranks of the pairs -/

/-- Gather the colours of `K`, rank the pairs (colour, `RES[i]`) with the keys `RES` in
`d + 25`, and store the ranks at `d + 10[K[i]]`. -/
def colTail (v d : ℕ) : Stmt :=
  .scope (d + 26) (v + 26) <| .seq (gatherCols v d) <|
  denseRank2Prog (v + 100) (v + 26) (v + 22) (v + 26) (d + 26) (d + 25) (d + 60) (d + 61)
    (d + 62) (d + 63) (d + 64) (d + 65) (storeRanks v d)

theorem colTail_wp {v d n : ℕ} {K : List ℕ} {r : ℕ → ℕ} {ρ : HState}
    (h26 : ρ.var (v + 26) = K.length) (h22 : ρ.var (v + 22) = n) (h1 : ρ.var (v + 21) = 1)
    (h21 : ρ.arr (d + 21) = K) (hnd : K.Nodup) (hKd : ∀ x ∈ K, x < (ρ.arr d).length)
    (hcol : ∀ i < K.length, (ρ.arr d)[K.getD i 0]?.getD 0 < n)
    (h25 : ρ.arr (d + 25) = tab K.length r) (hr : ∀ i < K.length, r i < K.length)
    (h10 : ∀ x ∈ K, x < (ρ.arr (d + 10)).length)
    (hl : ∀ B, d + 26 ≤ B → B < d + 100 → B ∉ ρ.live)
    (hcap : ρ.used + 6 * K.length + n + 1 < 2 ^ w) :
    WP w (colTail v d) (fun c τ => c ≤ 78 * K.length + 7 * n + 46 ∧
      τ.arr (d + 10) = tab (ρ.arr (d + 10)).length (fun y => if y ∈ K then
        rankBy (fun x => toLex ((ρ.arr d)[K.getD x 0]?.getD 0, r x)) (List.range K.length)
          (K.idxOf y) else (ρ.arr (d + 10))[y]?.getD 0) ∧
      Keeps (win v 23 112) (fun B => B = d + 10 ∨ d + 26 ≤ B ∧ B < d + 100) ρ τ ∧
      τ.live = ρ.live ∧ τ.used = ρ.used) ρ := by
  have hl26 : d + 26 ∉ ρ.live := hl _ le_rfl (by omega)
  rw [colTail, wp_scope, h26]
  refine ⟨hl26, by omega, ?_⟩
  set ρ₁ := ρ.alloc (d + 26) K.length with hρ₁
  have hU₁ : ρ₁.used = ρ.used + K.length := HState.used_alloc _ hl26 _
  rw [wp_seq]
  refine (gatherCols_wp (K := K) (by simp [hρ₁, h26]) (by simp [hρ₁, h1])
    (by simp [hρ₁, h21]) (by simpa [hρ₁] using hKd) (by simp [hρ₁]) (by omega)).mono
    fun c₁ ρ₂ ⟨hc₁, hC₂, K₂, hL₂, hU₂⟩ => ?_
  have hd₁ : ρ₁.arr d = ρ.arr d := alloc_arr_ne (by omega) _
  rw [hd₁] at hC₂
  have v₂ : ∀ y, y ≠ v + 23 → y ≠ v + 24 → y ≠ v + 25 → y ≠ v + 29 → ρ₂.var y = ρ.var y :=
    fun y h₁ h₂ h₃ h₄ => by rw [K₂.var y (by omega)]; rfl
  have a₂ : ∀ B, B ≠ d + 26 → ρ₂.arr B = ρ.arr B := fun B hB => by
    rw [K₂.arr B hB]; exact alloc_arr_ne hB _
  have hL₂' : ρ₂.live = (d + 26) :: ρ.live := by rw [hL₂]; rfl
  refine denseRank2Prog_wp (m := K.length) (N := K.length) (K₁ := n) (K₂ := K.length)
    (fun i hi => ⟨hi, hcol i hi, hr i hi⟩) (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by rw [hU₂, hU₁]; omega)
    (fun A hA => by
      rw [hL₂']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, hl _ (by omega) (by omega)⟩)
    (by rw [v₂ _ (by omega) (by omega) (by omega) (by omega), h26])
    (by rw [v₂ _ (by omega) (by omega) (by omega) (by omega), h22])
    (by rw [v₂ _ (by omega) (by omega) (by omega) (by omega), h26]) hC₂
    (by rw [a₂ _ (by omega), h25]) fun τ hτ => ?_
  have v₃ : ∀ y, y = v + 21 ∨ y = v + 26 → τ.var y = ρ.var y :=
    fun y h₁ => by
      rw [hτ.keeps.var y (by unfold ScanVars; omega), v₂ y (by omega) (by omega) (by omega)
        (by omega)]
  have a₃ : ∀ B, B ≠ d + 26 → B < d + 60 ∨ d + 65 < B → τ.arr B = ρ.arr B :=
    fun B h₁ h₂ => by rw [hτ.keeps.arr B (by omega), a₂ B h₁]
  refine (storeRanks_wp (K := K) (by rw [v₃ _ (by omega), h26])
    (by rw [v₃ _ (by omega), h1]) (by rw [a₃ _ (by omega) (by omega), h21]) hnd
    (by rw [a₃ _ (by omega) (by omega)]; exact h10) hτ.rk (by omega)).mono
    fun c₃ τ' ⟨hc₃, h10', K₃, hL₃, hU₃⟩ => ?_
  have h10τ : τ.arr (d + 10) = ρ.arr (d + 10) := a₃ _ (by omega) (by omega)
  rw [h10τ] at h10'
  have hLτ' : τ'.live = (d + 60) :: (d + 26) :: ρ.live := by rw [hL₃, hτ.live, hL₂']
  have h60' : (τ'.arr (d + 60)).length = K.length := by
    rw [K₃.arr _ (by omega), hτ.rk, length_tab]
  have h26' : ((τ'.free (d + 60)).arr (d + 26)).length = K.length := by
    rw [free_arr_ne (by omega), K₃.arr _ (by omega), hτ.keeps.arr _ (by omega), hC₂,
      length_tab]
  have hu₁ := HState.used_free τ' hLτ' (by simp [hl (d + 60) (by omega) (by omega)])
  have hu₂ := HState.used_free (τ'.free (d + 60)) (L := ρ.live) (by simp [hLτ']) hl26
  refine ⟨by omega, by rw [free_arr_ne (by omega), free_arr_ne (by omega), h10'], ?_, ?_, ?_⟩
  · exact ((((((Keeps.refl ρ).alloc (Or.inr ⟨le_rfl, by omega⟩) _).trans
      (K₂.mono (fun x h => by simp only [win]; omega) fun B (h : B = d + 26) =>
        Or.inr ⟨by omega, by omega⟩)).trans
      (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => Or.inr (by omega))).trans
      (K₃.mono (fun x h => by simp only [win]; omega) fun B h => Or.inl h)).free
      (Or.inr ⟨by omega, by omega⟩)).free (Or.inr ⟨le_rfl, by omega⟩)
  · simp [hLτ']
  · rw [hU₃, hτ.used, hU₂, hU₁, h60'] at hu₁
    rw [h26'] at hu₂
    omega

end GraphLinear.Dense.Comp
