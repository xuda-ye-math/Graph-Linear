import GraphLinear.Dense.PropStepCopy
import GraphLinear.Routines.DenseRank2
import GraphLinear.Routines.ListRank

/-!
# One propagation step on the word RAM: the third stage

`stage3 t v d k` ranks the `N` lists of a family by length and then lexicographically
(`Routines.listRankBody`, into the array `d + 33`, scratch arrays `d + 40, …, d + 59`), copies
the `N` old colours of the kept vertices into the array `d + 34` (`cpLoop`), ranks the pairs
(old colour, list rank) (`Routines.denseRank2Prog`, into the array `d + 60`, scratch arrays
`d + 61, …, d + 65`) and runs the continuation `k` inside these scopes. `stage3_wp`: the stage
costs at most `161 (N + L + M + 1) + 72 N + 7 s + 43` operations, and the continuation starts in
a state described by `Stage3`.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Routines

variable {w : ℕ}

/-- The third stage of a step, with the continuation `k` inside its scopes. -/
def stage3 (t v d : ℕ) (k : Stmt) : Stmt :=
  .scope (d + 33) (v + 44) <|
    .seq (listRankBody (v + 80) (v + 44) (v + 68) (v + 43) (d + 32) (d + 31) (d + 40) (d + 33)) <|
    .scope (d + 34) (v + 44) <|
    .seq (cpLoop t (v + 100) (v + 101) (v + 102) (v + 44) (d + 25) (d + 34)) <|
    denseRank2Prog (v + 103) (v + 44) (v + 7) (v + 44) (d + 34) (d + 33) (d + 60) (d + 61)
      (d + 62) (d + 63) (d + 64) (d + 65) k

/-- The arrays released after the continuation of the third stage. -/
def frees3 (d : ℕ) (τ : HState) : HState := ((τ.free (d + 60)).free (d + 34)).free (d + 33)

/-- What the third stage leaves for its continuation, from the state `σ` before it: the ranks
`r` of the `N` pairs in the array `d + 60`, the frame. -/
structure Stage3 (v d N : ℕ) (r : ℕ → ℕ) (σ τ : HState) : Prop where
  rk : τ.arr (d + 60) = tab N r
  keeps : Keeps (win v 80 120) (fun B => d + 33 ≤ B ∧ B < d + 100) σ τ
  live : τ.live = (d + 60) :: (d + 34) :: (d + 33) :: σ.live
  used : τ.used = σ.used + 3 * N

/-- **The third stage** of a step, for a family `ls` of `N` lists with `L` entries below `M` and
old colours below `s`: the ranks of the pairs (old colour, shortlex rank of the list), in at most
`161 (N + L + M + 1) + 72 N + 7 s + 43` operations before the continuation. -/
theorem stage3_wp {t v d s N M : ℕ} {ls : List (List ℕ)} {k : Stmt} {Q : ℕ → HState → Prop}
    {σ : HState} (hQ : ∀ c c' ρ, c ≤ c' → Q c' ρ → Q c ρ)
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlsN : ls.length = N)
    (hlsM : ∀ l ∈ ls, ∀ x ∈ l, x < M) (hN : σ.var (v + 44) = N)
    (hL : σ.var (v + 68) = ls.flatten.length) (hM : σ.var (v + 43) = M)
    (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (d + 32) = tab (N + 1) (offs ls)) (hE : σ.arr (d + 31) = ls.flatten)
    (hKC : ∀ q < N, (σ.arr (d + 25))[q]?.getD 0 < s) (hl25 : N ≤ (σ.arr (d + 25)).length)
    (hlive : ∀ i, 33 ≤ i → i < 66 → d + i ∉ σ.live)
    (hcap : σ.used + 23 * (N + ls.flatten.length + M + s + 1) < 2 ^ w) :
    (∀ τ, Stage3 v d N (fun i => rankBy (fun x => toLex ((σ.arr (d + 25))[x]?.getD 0,
        lsRank ls x)) (List.range N) i) σ τ →
      WP w k (fun c τ' => Q (c + (161 * (N + ls.flatten.length + M + 1) + 72 * N + 7 * s + 43))
        (frees3 d τ')) τ) →
    WP w (stage3 t v d k) Q σ := by
  intro hk
  have hl33 := hlive 33 le_rfl (by omega)
  rw [stage3, wp_scope, hN]
  refine ⟨hl33, by omega, ?_⟩
  set σ₁ := σ.alloc (d + 33) N with hσ₁
  have hU₁ : σ₁.used = σ.used + N := HState.used_alloc _ hl33 _
  rw [wp_seq]
  -- the shortlex ranks
  refine (listRankBody_wp (M := M) (ls := ls) hlsM (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or]
                       exact ⟨by omega, by
                         have := hlive (B - d) (by omega) (by omega)
                         rwa [show d + (B - d) = B by omega] at this⟩)
    (by rw [hU₁, hlsN]; omega) (by simp [hσ₁, hN, hlsN]) (by simp [hσ₁, hL]) (by simp [hσ₁, hM])
    (by simp [hσ₁, hOFF, hlsN]) (by simp [hσ₁, hE]) (by simp [hσ₁, hlsN])).mono
    fun c₁ σ₂ ⟨hc₁, hRES, K₂, hL₂, hU₂⟩ => ?_
  rw [hlsN] at hc₁ hRES
  have v₂ : ∀ x, (x < v + 80 ∨ v + 99 < x) → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by omega)]; rfl
  have a₂ : ∀ B, B ≠ d + 33 → (B < d + 40 ∨ d + 59 < B) → σ₂.arr B = σ.arr B := fun B h h' => by
    rw [K₂.arr B (by omega)]; simp [hσ₁, h]
  -- the old colours
  rw [wp_scope, v₂ _ (by omega), hN]
  have hl34 : d + 34 ∉ σ₂.live := by
    rw [hL₂]; simp [hσ₁]; exact hlive 34 (by omega) (by omega)
  refine ⟨hl34, by rw [hU₂, hU₁]; omega, ?_⟩
  set σ₃ := σ₂.alloc (d + 34) N with hσ₃
  rw [wp_seq]
  refine (cpLoop_wp (N := N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp [hσ₃]; rw [v₂ _ (by omega), hN])
    (by simp [hσ₃]; rw [v₂ _ (by omega), h1])
    (by simp [hσ₃]; rw [a₂ _ (by omega) (by omega)]; exact hl25)
    (by simp [hσ₃]) (by omega)).mono fun c₂ σ₄ ⟨hc₂, hKC₄, K₄, hL₄, hU₄⟩ => ?_
  have hKC4 : σ₄.arr (d + 34) = tab N fun q => (σ.arr (d + 25))[q]?.getD 0 := by
    rw [hKC₄]
    simp only [hσ₃, HState.alloc_arr, ↓reduceIte, List.length_replicate,
      show d + 25 ≠ d + 34 by omega]
    exact tab_congr fun q hq => by simp only [hq, ↓reduceIte, a₂ (d + 25) (by omega) (by omega)]
  have v₄ : ∀ x, (x < v + 80 ∨ v + 102 < x) → σ₄.var x = σ.var x := fun x hx => by
    rw [K₄.var x (by omega)]; simp [hσ₃]; exact v₂ x (by omega)
  -- the ranks of the pairs
  have hRES4 : σ₄.arr (d + 33) = tab N (lsRank ls) := by
    rw [K₄.arr _ (by omega)]; simp [hσ₃, hRES]
  have hk₂ : ∀ i < N, lsRank ls i < N := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls.getD j []))
      (List.mem_range.2 (show i < ls.length by omega))
    simpa [lsRank, hlsN] using this
  have hU₄' : σ₄.used = σ.used + 2 * N := by
    rw [hU₄, hσ₃, HState.used_alloc _ hl34, hU₂, hU₁]; ring
  have hL₄' : σ₄.live = (d + 34) :: (d + 33) :: σ.live := by
    rw [hL₄, hσ₃, HState.alloc_live, hL₂, hσ₁, HState.alloc_live]
  refine denseRank2Prog_wp (m := N) (N := N) (K₁ := s) (K₂ := N)
    (k₁ := fun q => (σ.arr (d + 25))[q]?.getD 0) (k₂ := lsRank ls)
    (fun i hi => ⟨hi, hKC i hi, hk₂ i hi⟩) (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by rw [hU₄']; omega)
    (fun A hA => by
      rw [hL₄']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by omega, hlive _ (by omega) (by omega)⟩)
    (by rw [v₄ _ (by omega), hN]) (by rw [v₄ _ (by omega), hs]) (by rw [v₄ _ (by omega), hN])
    hKC4 hRES4 fun τ hτ => ?_
  have Kall : Keeps (win v 80 120) (fun B => d + 33 ≤ B ∧ B < d + 100) σ τ :=
    (((((Keeps.refl σ).alloc ⟨le_rfl, by omega⟩ N).trans
      (K₂.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).alloc
      ⟨by omega, by omega⟩ N).trans
      (K₄.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).trans
      (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => by omega)
  refine (hk τ ⟨hτ.rk, Kall, by rw [hτ.live, hL₄'], by rw [hτ.used, hU₄']; ring⟩).mono
    fun c τ' hq => ?_
  exact hQ _ _ _ (by omega) hq

end GraphLinear.Dense.PropStep
