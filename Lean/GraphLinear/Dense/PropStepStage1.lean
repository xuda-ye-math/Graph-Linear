import GraphLinear.Dense.PropStepCount
import GraphLinear.Routines.CountingSortRun

/-!
# One propagation step on the word RAM: the first stage

`stage1 t v d k` allocates the array `d + 20` of the cell sizes and counts the colours of the
`s` active indices (`countPass`), sorts the indices by colour with the alphabet `s`
(`Routines.sortIdxProg`, arrays `d + 21, d + 22, d + 23`), allocates the arrays `d + 24`,
`d + 25` of `s` cells, splits the sorted indices (`splitPass`) and runs the continuation `k`
inside these scopes. `stage1_wp`: the stage costs at most `54 s + 29` operations, and the
continuation starts in a state described by `Stage1`.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Routines

variable {w : ℕ}

/-- The first stage of a step, with the continuation `k` inside its scopes. -/
def stage1 (t v d : ℕ) (k : Stmt) : Stmt :=
  .scope (d + 20) (v + 7) <| .seq (countPass t v d) <|
    sortIdxProg (v + 20) (v + 7) (v + 7) (d + 6) (d + 21) (d + 22) (d + 23) <|
      .scope (d + 24) (v + 7) <| .scope (d + 25) (v + 7) <| .seq (splitPass t v d) k

/-- The arrays released after the continuation of the first stage. -/
def frees1 (d : ℕ) (τ : HState) : HState :=
  (((((τ.free (d + 25)).free (d + 24)).free (d + 22)).free (d + 23)).free (d + 21)).free (d + 20)

/-- What the first stage leaves for its continuation, from the state `σ` before it: the numbers
of the vertices of the singleton cells and of the others, the names, the codes, the list of the
other vertices and of their colours, the frame. -/
structure Stage1 (v d n s nn : ℕ) (key vtx c0 old : ℕ → ℕ) (σ τ : HState) : Prop where
  nw : τ.var (v + 43) = (wPre (sortIdx key s s) (cnt key s) key vtx s).length
  nk : τ.var (v + 44) = (kPre (sortIdx key s s) (cnt key s) key vtx s).length
  names : τ.arr (d + 3) = tab n (namePre (sortIdx key s s) (cnt key s) key vtx nn old s)
  codes : τ.arr (d + 4) = tab n (codePre (sortIdx key s s) (cnt key s) key vtx c0 s)
  kv : τ.arr (d + 24) = tab s fun q => (kPre (sortIdx key s s) (cnt key s) key vtx s).getD q 0
  kc : τ.arr (d + 25) = tab s fun q => (cPre (sortIdx key s s) (cnt key s) key s).getD q 0
  keeps : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25) σ τ
  live : τ.live = (d + 25) :: (d + 24) :: (d + 22) :: (d + 23) :: (d + 21) :: (d + 20) :: σ.live
  used : τ.used = σ.used + 6 * s

/-- **The first stage** of a step: at most `54 s + 29` operations before its continuation. -/
theorem stage1_wp {t v d n s nn : ℕ} {key vtx c0 old : ℕ → ℕ} {k : Stmt}
    {Q : ℕ → HState → Prop} {σ : HState} (hQ : ∀ c c' ρ, c ≤ c' → Q c' ρ → Q c ρ)
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1)
    (hnn : σ.var (v + 6) = nn) (hsn : s ≤ n)
    (hK : σ.arr (d + 6) = tab n key) (hV : σ.arr (d + 5) = tab n vtx)
    (hkey : ∀ i < s, key i < s) (hvn : ∀ i < s, vtx i < n)
    (hnd : ((sortIdx key s s).map vtx).Nodup) (hnW : nn + (wIdx key s).length ≤ n)
    (h3 : σ.arr (d + 3) = tab n old) (h4 : σ.arr (d + 4) = tab n c0)
    (hlive : ∀ i, 20 ≤ i → i ≤ 25 → d + i ∉ σ.live)
    (hcap : σ.used + 6 * s < 2 ^ w) (hw : 2 * n + 2 < 2 ^ w)
    (hk : ∀ τ, Stage1 v d n s nn key vtx c0 old σ τ →
      WP w k (fun c τ' => Q (c + (54 * s + 29)) (frees1 d τ')) τ) :
    WP w (stage1 t v d k) Q σ := by
  have hl20 := hlive 20 le_rfl (by omega)
  rw [stage1, wp_scope, hs]
  refine ⟨hl20, by omega, ?_⟩
  set σ₁ := σ.alloc (d + 20) s with hσ₁
  have a₁ : ∀ B, B ≠ d + 20 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  have hK₁ : ∀ i < s, (σ₁.arr (d + 6))[i]?.getD 0 = key i := fun i hi => by
    rw [a₁ _ (by omega), hK, getD_tab _ (by omega)]
  have hU₁ : σ₁.used = σ.used + s := HState.used_alloc _ hl20 _
  rw [wp_seq]
  refine (countPass_wp (key := key) ht (by simp [hσ₁, hs]) (by simp [hσ₁, h1]) hkey hK₁
    (by rw [a₁ _ (by omega), hK, length_tab]; omega)
    (by simp [hσ₁, replicate_eq_tab]) (by omega)).mono
    fun c₁ σ₂ ⟨hc₁, hC₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ x, ¬ win v 30 34 x → σ₂.var x = σ.var x := fun x hx => K₂.var x hx
  have a₂ : ∀ B, B ≠ d + 20 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB, a₁ B hB]
  -- the index sort
  have hO := sortIdx_perm (key := key) (K := s) (N := s) hkey
  refine sortIdxProg_wp (m := n) (N := s) (K := s) (key := key)
    (fun i hi => ⟨by omega, hkey i hi⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hU₂, hU₁]; omega)
    (by rw [hL₂]; simp [hσ₁]; exact hlive 21 (by omega) (by omega))
    (by rw [hL₂]; simp [hσ₁]; exact hlive 23 (by omega) (by omega))
    (by rw [hL₂]; simp [hσ₁]; exact hlive 22 (by omega) (by omega))
    (by rw [v₂ _ (by simp only [win]; omega), hs]) (by rw [v₂ _ (by simp only [win]; omega), hs])
    (by rw [a₂ _ (by omega), hK]) fun τ hτ => ?_
  have v₃ : ∀ x, ¬ win v 20 34 x → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold Scratch; simp only [win] at hx; omega), v₂ x (by
      simp only [win] at hx ⊢; omega)]
  have a₃ : ∀ B, B ≠ d + 20 → B ≠ d + 21 → B ≠ d + 22 → B ≠ d + 23 → τ.arr B = σ.arr B :=
    fun B h20 h21 h22 h23 => by
      rw [hτ.keeps.arr B (by omega), a₂ B h20]
  have hC₃ : τ.arr (d + 20) = tab s (cnt key s) := by
    rw [hτ.keeps.arr _ (by omega), hC₂]
  have hs₃ : τ.var (v + 7) = s := by rw [v₃ _ (by simp only [win]; omega), hs]
  have hL₃ : τ.live = (d + 22) :: (d + 23) :: (d + 21) :: (d + 20) :: σ.live := by
    rw [hτ.live, hL₂]; rfl
  have hU₃ : τ.used = σ.used + 4 * s := by rw [hτ.used, hU₂, hU₁]; ring
  -- the two lists
  rw [wp_scope, hs₃]
  have hl24 : d + 24 ∉ τ.live := by
    rw [hL₃]; simp; exact hlive 24 (by omega) (by omega)
  have hl25 : d + 25 ∉ τ.live := by
    rw [hL₃]; simp; exact hlive 25 (by omega) (by omega)
  refine ⟨hl24, by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, hs₃]
  refine ⟨by simp [hl25], by rw [HState.used_alloc _ hl24]; omega, ?_⟩
  set σ₄ := (τ.alloc (d + 24) s).alloc (d + 25) s with hσ₄
  have a₄ : ∀ B, B ≠ d + 24 → B ≠ d + 25 → σ₄.arr B = τ.arr B := fun B h24 h25 => by
    simp [hσ₄, h24, h25]
  have hU₄ : σ₄.used = σ.used + 6 * s := by
    rw [hσ₄, HState.used_alloc _ (by simp [hl25]), HState.used_alloc _ hl24, hU₃]; ring
  have hL₄ :
      σ₄.live = (d + 25) :: (d + 24) :: (d + 22) :: (d + 23) :: (d + 21) :: (d + 20) :: σ.live := by
    simp [hσ₄, hL₃]
  rw [wp_seq]
  refine (splitPass_wp (n := n) (nn := nn) (O := sortIdx key s s) (cf := cnt key s) (key := key)
    (vtx := vtx) (c0 := c0) (old := old) ht (length_sortIdx hkey)
    (fun i hi => List.mem_range.1 (hO.subset hi)) hnd hsn
    (fun i hi => by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega)
      (by omega), hV, getD_tab _ (by omega)])
    (fun i hi => by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega)
      (by omega), hK, getD_tab _ (by omega)])
    hvn hkey (by rw [a₄ _ (by omega) (by omega), hC₃]) (by rw [a₄ _ (by omega) (by omega), hτ.out])
    (by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega) (by omega), hV,
      length_tab]; omega)
    (by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega) (by omega), hK,
      length_tab]; omega)
    hnW hw (by simp [hσ₄, hs₃]) (by simp [hσ₄]; rw [v₃ _ (by simp only [win]; omega), h1])
    (by simp [hσ₄]; rw [v₃ _ (by simp only [win]; omega), hnn])
    (by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega) (by omega), h3])
    (by rw [a₄ _ (by omega) (by omega), a₃ _ (by omega) (by omega) (by omega) (by omega), h4])
    (by simp [hσ₄, replicate_eq_tab]) (by simp [hσ₄, replicate_eq_tab])).mono
    fun c₂ σ₅ ⟨hc₂, hS, K₅, hL₅, hU₅⟩ => ?_
  have K₁ : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25)
      σ σ₁ := (Keeps.refl σ).alloc (Or.inr (Or.inr ⟨le_rfl, by omega⟩)) s
  have K₂' : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25)
      σ σ₂ := K₁.trans (K₂.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inr (Or.inr (by omega)))
  have K₃ : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25)
      σ τ := K₂'.trans (hτ.keeps.mono (fun x h => by unfold Scratch at h; simp only [win]; omega)
        fun B h => Or.inr (Or.inr (by omega)))
  have K₄ : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25)
      σ σ₄ := (K₃.alloc (Or.inr (Or.inr ⟨by omega, by omega⟩)) s).alloc
        (Or.inr (Or.inr ⟨by omega, le_rfl⟩)) s
  have Kall : Keeps (win v 20 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ d + 20 ≤ B ∧ B ≤ d + 25)
      σ σ₅ := K₄.trans (K₅.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => by omega)
  refine (hk σ₅ ⟨hS.nw, hS.nk, hS.names, hS.codes, hS.kv, hS.kc, Kall,
    by rw [hL₅, hL₄], by rw [hU₅, hU₄]⟩).mono fun c τ' hq => ?_
  exact hQ _ _ _ (by omega) hq

end GraphLinear.Dense.PropStep
