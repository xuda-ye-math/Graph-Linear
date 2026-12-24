import GraphLinear.Dense.Glue
import GraphLinear.Routines.ListRank

/-!
# Refinement by a marked set: the ranks of the signatures

From a family `ls` of `n` lists with entries below `n`, stored as the concatenation (array
`e + 7`) and the offsets (array `e + 8`), and a colouring `col` below `n` in the array `s`,
`rankStage t v e s o` writes into the array `o` the dense ranks of the pairs
(`col x`, shortlex rank of the list `x`): the shortlex ranks go to the array `e + 9`
(`Routines.listRankBody`, arrays `e + 20, …, e + 39`), the pairs are ranked by
`Routines.denseRank2Prog` (arrays `e + 40, …, e + 45`) and the ranks are copied into `o`
(`copyArr`). It costs at most `400 n + 161 D + 205` operations for `D` entries
(`rankStage_wp`).
-/

namespace GraphLinear.Dense.RefineStage

open Machine Structured Routines

variable {w : ℕ}

/-- The ranks of the signatures into `o`. -/
def rankStage (t v e s o : ℕ) : Stmt :=
  .seq (listRankBody (v + 40) t (v + 20) t (e + 8) (e + 7) (e + 20) (e + 9)) <|
    denseRank2Prog (v + 60) t t t s (e + 9) (e + 40) (e + 41) (e + 42) (e + 43) (e + 44)
      (e + 45) (copyArr t v (e + 40) o)

/-- **The ranks of the signatures**: the array `o` receives the dense ranks of the pairs
(`col x`, `lsRank ls x`), in at most `400 n + 161 D + 205` operations; only the variables
`v + 20, …, v + 71`, the array `o`, the array `e + 9` and the arrays `e + 20, …, e + 45`
change. -/
theorem rankStage_wp {t v e s o n : ℕ} {ls : List (List ℕ)} {col : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hD : σ.var (v + 20) = ls.flatten.length) (hls : ls.length = n)
    (hM : ∀ l ∈ ls, ∀ x ∈ l, x < n) (hcol : ∀ i < n, col i < n)
    (hE : σ.arr (e + 7) = ls.flatten) (hO : σ.arr (e + 8) = tab (n + 1) (offs ls))
    (hR : (σ.arr (e + 9)).length = n) (hs : σ.arr s = tab n col) (ho : (σ.arr o).length = n)
    (hse : s < e ∨ e + 60 ≤ s) (hoe : o < e ∨ e + 60 ≤ o) (hso : s ≠ o)
    (hl : ∀ i, 20 ≤ i → i < 46 → e + i ∉ σ.live)
    (hcap : σ.used + 16 * (2 * n + ls.flatten.length + 1) < 2 ^ w) :
    WP w (rankStage t v e s o) (fun k τ => k ≤ 400 * n + 161 * ls.flatten.length + 205 ∧
      τ.arr o = tab n (fun i => rankBy (fun x => toLex (col x, lsRank ls x)) (List.range n) i) ∧
      Keeps (win v 20 72) (fun B => B = o ∨ B = e + 9 ∨ e + 20 ≤ B ∧ B < e + 46) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set D := ls.flatten.length with hDdef
  rw [rankStage, wp_seq]
  refine (listRankBody_wp (M := n) (ls := ls) hM (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun B h₁ h₂ => hl (B - e) (by omega) (by omega) |>
      fun h => by rwa [show e + (B - e) = B by omega] at h)
    (by rw [hls]; omega) (by rw [hn, hls]) hD hn (by rw [hO, hls]) hE
    (by rw [hR, hls])).mono fun c₁ σ₁ ⟨hc₁, hRES, K₁, hL₁, hU₁⟩ => ?_
  rw [hls] at hc₁ hRES
  have v₁ : ∀ x, x < v + 40 ∨ v + 59 < x → σ₁.var x = σ.var x := fun x hx =>
    K₁.var x (by omega)
  have a₁ : ∀ B, B ≠ e + 9 → B < e + 20 ∨ e + 39 < B → σ₁.arr B = σ.arr B := fun B h₁ h₂ =>
    K₁.arr B (by omega)
  refine denseRank2Prog_wp (m := n) (N := n) (K₁ := n) (K₂ := n) (k₁ := col)
    (k₂ := lsRank ls) (fun i hi => ⟨hi, hcol i hi, ?_⟩) (by omega) (by omega) (by omega)
    (by omega) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp) (by rw [hU₁]; omega)
    (fun A hA => by
      rw [hL₁]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hl 40 (by omega) (by omega), hl 41 (by omega) (by omega),
        hl 42 (by omega) (by omega), hl 43 (by omega) (by omega), hl 44 (by omega) (by omega),
        hl 45 (by omega) (by omega)])
    (by rw [v₁ _ (by omega), hn]) (by rw [v₁ _ (by omega), hn]) (by rw [v₁ _ (by omega), hn])
    (by rw [a₁ _ (by omega) (by omega), hs]) hRES fun τ hτ => ?_
  · have h := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls.getD j []))
      (List.mem_range.2 (show i < ls.length by omega))
    simpa [lsRank, hls] using h
  set r := fun i => rankBy (fun x => toLex (col x, lsRank ls x)) (List.range n) i with hr
  have v₂ : ∀ x, x < v + 40 ∨ v + 71 < x → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold ScanVars; omega), v₁ x (by omega)]
  have a₂ : ∀ B, B ≠ e + 9 → B < e + 20 ∨ e + 45 < B → τ.arr B = σ.arr B := fun B h₁ h₂ => by
    rw [hτ.keeps.arr B (by omega), a₁ B h₁ (by omega)]
  refine (copyArr_spec w t v (e + 40) o n τ (by rw [v₂ _ (by omega), hn])
    (by rw [v₂ _ (by omega), h1]) ht (by rw [hτ.rk, length_tab])
    (by rw [a₂ o (by omega) (by omega), ho]) (by omega) (by omega)).mono
    fun c₃ ρ ⟨hc₃, hoρ, hinp, X₃⟩ => ?_
  set ρ' := ρ.free (e + 40) with hρ'
  have K : Keeps (win v 20 72) (fun B => B = o ∨ B = e + 9 ∨ e + 20 ≤ B ∧ B < e + 46) σ ρ' :=
    (((K₁.mono (fun x h => by simp only [win]; omega) fun B h => by omega).trans
      (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => by omega)).trans
      ((X₃.keeps hinp).mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inl h)).free (by omega)
  have hLρ : ρ'.live = σ.live := by simp [hρ', X₃.live, hτ.live, hL₁]
  have hoρ' : ρ'.arr o = tab n r := by
    simp only [hρ', HState.free_arr, show o ≠ e + 40 by omega, ↓reduceIte, hoρ, hτ.rk]
  refine ⟨by omega, hoρ', K, hLρ, ?_⟩
  simp only [HState.used, hLρ]
  refine usedOf_congr fun B hB => ?_
  by_cases hBo : B = o
  · subst hBo; rw [hoρ', length_tab, ho]
  by_cases hB9 : B = e + 9
  · subst hB9
    have h9 : ρ'.arr (e + 9) = tab n (lsRank ls) := by
      simp only [hρ', HState.free_arr, show e + 9 ≠ e + 40 by omega, ↓reduceIte]
      rw [X₃.arr _ (by omega), hτ.keeps.arr _ (by omega), hRES]
    rw [h9, length_tab, hR]
  have hB' : B < e + 20 ∨ e + 46 ≤ B := by
    by_contra h
    exact hl (B - e) (by omega) (by omega) (by rwa [show e + (B - e) = B by omega])
  rw [K.arr B (by omega)]

end GraphLinear.Dense.RefineStage
