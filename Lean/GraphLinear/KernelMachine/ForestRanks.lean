import GraphLinear.KernelMachine.ForestStep
import GraphLinear.Routines.DenseRank2

/-!
# The new ranks of one level

`levelRanks t a nv RK` finishes a level `d` of the forest of the tables once the shortlex ranks
`LR = a + 16` of the sorted lists of child ranks are known: it finds the least global rank
`gr` of (depth, mark) on the level (`minPass`), shifts the global ranks of the level by it into
`K1 = a + 17` (`k1Pass`), ranks the pairs (shifted rank, list rank) densely
(`Routines.denseRank2Prog`, into the scoped array `a + 40`, scratch arrays `a + 41, …, a + 45`,
variables `t + 60, …, t + 71`), and writes these ranks into `RK` at the vertices of the level
(`writePass`). They are the level ranks `RForest.levelRank` (`ForestRank.rankBy_level`), in at most
`100 n + 50` operations for the size `n` of the level (`levelRanks_wp`).
-/

namespace GraphLinear.KernelMachine.ForestRank

open Structured Routines

variable {w : ℕ}

/-- The new ranks of a level from the list ranks of its vertices. -/
def levelRanks (t a nv RK : ℕ) : Stmt :=
  .seq (minPass t a nv) <| .seq (k1Pass t a) <|
    denseRank2Prog (t + 60) (t + 24) (t + 24) (t + 24) (a + 17) (a + 16) (a + 40) (a + 41)
      (a + 42) (a + 43) (a + 44) (a + 45) (writePass t a RK)

variable {N : ℕ} {par mark : ℕ → ℕ}

/-- **The new ranks of a level.** -/
theorem levelRanks_wp {t a nv RK d : ℕ} {rk : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic)
    (hR : ∀ x < N, dep N par mark x = d + 1 → rk x = ext0 (forestOf N par mark).levelRank x)
    (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1)
    (hN : σ.var nv = N) (hn : σ.var (t + 24) = (lv N par d).length)
    (hlo : σ.var (t + 25) = lst N par d)
    (hQ : σ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0))
    (hG : σ.arr (a + 7) = tab N (gr N par mark))
    (hLR : σ.arr (a + 16) =
      tab (lv N par d).length (lsRank ((lvLists N par d rk).map Lists.msetSort)))
    (hK : (σ.arr (a + 17)).length = (lv N par d).length)
    (hRK : σ.arr RK = tab N rk) (hRa : RK < a ∨ a + 60 ≤ RK)
    (hl : ∀ i, 40 ≤ i → i < 46 → a + i ∉ σ.live)
    (hcap : σ.used + 8 * (N + 1) < 2 ^ w) (hw : N + 2 < 2 ^ w) :
    WP w (levelRanks t a nv RK) (fun c τ => c ≤ 100 * (lv N par d).length + 50 ∧
      τ.arr RK = tab N (fun v => if v ∈ (List.range (lv N par d).length).map
        (fun i => (bfs N par).getD (lst N par d + i) 0)
          then ext0 (forestOf N par mark).levelRank v else rk v) ∧
      Keeps (win t 28 80) (fun B => B = RK ∨ B = a + 17 ∨ a + 40 ≤ B ∧ B < a + 46) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set n := (lv N par d).length with hndef
  set ls' := (lvLists N par d rk).map Lists.msetSort with hls'
  have hlen' : ls'.length = n := by rw [hls', List.length_map, length_lvLists]
  have hpos : ∀ i < n, lst N par d + i < N ∧ (bfs N par).getD (lst N par d + i) 0 < N :=
    fun i hi => by
      obtain ⟨h₁, h₂, h₃, -⟩ := getD_lst_lt hac (d := d) hi
      exact ⟨h₁, h₂ ▸ h₃⟩
  have hu : ∀ i < n, (bfs N par).getD (lst N par d + i) 0 = (lv N par d).getD i 0 :=
    fun i hi => (getD_lst_lt hac hi).2.1
  have hud : ∀ i < n, dep N par mark ((lv N par d).getD i 0) = d :=
    fun i hi => (getD_lst_lt hac hi).2.2.2
  have hRQ : RK ≠ a + 4 := by omega
  have hR40 : RK ≠ a + 40 := by omega
  have hR17 : RK ≠ a + 17 := by omega
  have hRlt : RK < a + 40 ∨ a + 46 ≤ RK := by omega
  have h4 : a + 4 ≠ a + 17 := by omega
  have h4' : a + 4 < a + 40 ∨ a + 46 ≤ a + 4 := by omega
  have h40 : ¬ a + 40 = RK := by omega
  have hn40 : a + 40 ∉ σ.live := by
    have := hl 40 le_rfl (by omega)
    simpa using this
  have hnN : n ≤ N := by
    have := lst_le hac (d + 1)
    rw [lst_succ] at this
    omega
  -- the least global rank on the level
  rw [levelRanks, wp_seq]
  refine (minPass_wp (g := gr N par mark) (ord := fun j => (bfs N par).getD j 0) h0 h1 hN hn
    hlo hQ hG hpos (fun v hv => gr_lt hv) (by omega)).mono
    fun c₁ σ₁ ⟨hc₁, hle, hex, K₁, hL₁, hU₁⟩ => ?_
  set base := σ₁.var (t + 35) with hbase
  have v₁ : ∀ x, x < t + 28 → σ₁.var x = σ.var x := fun x hx =>
    K₁.var x (by simp only [win]; omega)
  -- the shifted ranks
  rw [wp_seq]
  refine (k1Pass_wp (base := base) (g := gr N par mark) (ord := fun j => (bfs N par).getD j 0)
    (by rw [v₁ _ (by omega), h1]) (by rw [v₁ _ (by omega), hn])
    (by rw [v₁ _ (by omega), hlo]) rfl (by rw [K₁.arr _ id, hQ]) (by rw [K₁.arr _ id, hG])
    (by rw [K₁.arr _ id, hK]) hpos (fun v hv => gr_lt hv) (by omega)).mono
    fun c₂ σ₂ ⟨hc₂, hK₂, K₂, hL₂, hU₂⟩ => ?_
  have v₂ : ∀ x, x < t + 28 → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by simp only [win]; omega), v₁ x hx]
  have ar₂ : ∀ B, B ≠ a + 17 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB, K₁.arr B id]
  have hK₂' : σ₂.arr (a + 17) =
      tab n (fun i => gr N par mark ((lv N par d).getD i 0) - base) := by
    rw [hK₂]
    exact tab_congr fun i hi => by rw [hu i hi]
  -- the order of the shifted ranks
  have hbase_le : ∀ i < n, base ≤ gr N par mark ((lv N par d).getD i 0) := fun i hi => by
    rw [← hu i hi]; exact hle i hi
  have hk₁ : ∀ i < n, ∀ j < n, gr N par mark ((lv N par d).getD i 0) - base <
      gr N par mark ((lv N par d).getD j 0) - base ↔
        mark ((lv N par d).getD i 0) < mark ((lv N par d).getD j 0) := fun i hi j hj =>
    gr_sub_lt_iff (getD_lst_lt hac hi).2.2.1 (getD_lst_lt hac hj).2.2.1
      (by rw [hud i hi, hud j hj]) (hbase_le i hi) (hbase_le j hj)
  have hk₁lt : ∀ i < n, gr N par mark ((lv N par d).getD i 0) - base < n := fun i hi => by
    obtain ⟨i₀, hi₀, he⟩ := hex (by omega)
    rw [hu i₀ hi₀] at he
    have := gr_sub_lt (par := par) (mark := mark) (getD_lst_lt hac hi).2.2.1
      (by rw [hud i hi, hud i₀ hi₀]) (he ▸ hbase_le i hi)
    rw [← he, hud i hi, ← length_lv hac d] at this
    exact this
  have hk₂lt : ∀ i < n, lsRank ls' i < n := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls'.getD j []))
      (List.mem_range.2 (show i < ls'.length by omega))
    rw [List.length_range] at this
    exact lt_of_lt_of_eq this hlen'
  -- the dense ranks of the pairs
  have hl₂ : ∀ B, a + 40 ≤ B → B < a + 46 → B ∉ σ₂.live := fun B h₁ h₂ => by
    rw [hL₂, hL₁]
    have := hl (B - a) (by omega) (by omega)
    rwa [show a + (B - a) = B by omega] at this
  refine denseRank2Prog_wp (m := n) (N := n) (K₁ := n) (K₂ := n)
    (k₁ := fun i => gr N par mark ((lv N par d).getD i 0) - base) (k₂ := lsRank ls')
    (fun i hi => ⟨hi, hk₁lt i hi, hk₂lt i hi⟩) (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by rw [hU₂, hU₁]; omega)
    (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hl₂ _ (by omega) (by omega))
    (by rw [v₂ _ (by omega), hn]) (by rw [v₂ _ (by omega), hn]) (by rw [v₂ _ (by omega), hn])
    hK₂' (by rw [ar₂ _ (by omega), hLR]) fun τ hτ => ?_
  -- the writing
  have hr : ∀ i < n, rankBy (fun x => toLex (gr N par mark ((lv N par d).getD x 0) - base,
      lsRank ls' x)) (List.range n) i =
        ext0 (forestOf N par mark).levelRank ((bfs N par).getD (lst N par d + i) 0) :=
    fun i hi => by rw [hu i hi]; exact rankBy_level hac hR hk₁ hi
  have vτ : ∀ x, x < t + 28 → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold ScanVars; omega)]
    exact v₂ x hx
  have arτ : ∀ B, B ≠ a + 17 → (B < a + 40 ∨ a + 46 ≤ B) → τ.arr B = σ.arr B :=
    fun B h₁ h₂ => by rw [hτ.keeps.arr B (by omega), ar₂ B h₁]
  refine (writePass_wp (N := N) (n := n) (lo := lst N par d)
    (f := ext0 (forestOf N par mark).levelRank) (rk := rk)
    (ord := fun j => (bfs N par).getD j 0)
    (by rw [vτ _ (by omega), h1]) (by rw [vτ _ (by omega), hn])
    (by rw [vτ _ (by omega), hlo]) (by rw [arτ _ h4 h4', hQ]) hτ.rk
    (by rw [arτ _ hR17 hRlt, hRK]) hRQ hR40 hpos hr
    (by omega)).mono fun c₃ ρ ⟨hc₃, hRKρ, K₃, hL₃, hU₃⟩ => ?_
  have hLρ : ρ.live = (a + 40) :: σ.live := by rw [hL₃, hτ.live, hL₂, hL₁]
  have hA40 : (ρ.arr (a + 40)).length = n := by
    rw [K₃.arr _ h40, hτ.rk, length_tab]
  have hfree := HState.used_free ρ hLρ hn40
  have Kall : Keeps (win t 28 80) (fun B => B = RK ∨ B = a + 17 ∨ a + 40 ≤ B ∧ B < a + 46) σ
      (ρ.free (a + 40)) :=
    ((((K₁.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => h.elim).trans
      (K₂.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inr (Or.inl h))).trans
      (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => Or.inr (Or.inr (by omega)))).trans
      (K₃.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inl h)).free
        (Or.inr (Or.inr ⟨le_rfl, by omega⟩))
  refine ⟨by omega, by simp only [HState.free_arr, hR40, ↓reduceIte, hRKρ], Kall,
    by simp [hLρ], ?_⟩
  rw [hU₃, hτ.used, hU₂, hU₁, hA40] at hfree
  omega

/-! ### One level -/

/-- The work of a level: the arrays `LR = a + 16` and `K1 = a + 17` of `n` cells, the list ranks
and the new ranks. -/
def levelWork (t a nv RK : ℕ) : Stmt :=
  .scope (a + 16) (t + 24) <| .scope (a + 17) (t + 24) <|
    .seq (levelLists t a RK) (levelRanks t a nv RK)

/-- **The work of a level**: the ranks `RK` of the vertices of the level `d` become their level
ranks, in at most `310 n + 400 m + 310` operations. -/
theorem levelWork_wp {t a nv RK d : ℕ} {rk : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic)
    (hR : ∀ x < N, dep N par mark x = d + 1 → rk x = ext0 (forestOf N par mark).levelRank x)
    (hnv : nv < t ∨ t + 80 ≤ nv) (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1)
    (hN : σ.var nv = N) (hhi : σ.var (t + 20) = lst N par (d + 1))
    (hn : σ.var (t + 24) = (lv N par d).length) (hlo : σ.var (t + 25) = lst N par d)
    (hn1 : σ.var (t + 26) = (lv N par d).length + 1)
    (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hQ : σ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0))
    (hG : σ.arr (a + 7) = tab N (gr N par mark))
    (hRK : σ.arr RK = tab N rk) (hRa : RK < a ∨ a + 60 ≤ RK)
    (hl : ∀ i, 13 ≤ i → i < 46 → a + i ∉ σ.live)
    (hcap : σ.used + 128 * (N + 1) < 2 ^ w) (hw : N + 2 < 2 ^ w) :
    WP w (levelWork t a nv RK) (fun c τ =>
      c ≤ 310 * (lv N par d).length + 400 * (lv N par (d + 1)).length + 310 ∧
      τ.arr RK = tab N (fun v => if v ∈ (List.range (lv N par d).length).map
        (fun i => (bfs N par).getD (lst N par d + i) 0)
          then ext0 (forestOf N par mark).levelRank v else rk v) ∧
      Keeps (win t 27 80) (fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set n := (lv N par d).length with hndef
  have hnN : n ≤ N := by
    have := lst_le hac (d + 1)
    rw [lst_succ] at this
    omega
  have hl' : ∀ B, a + 13 ≤ B → B < a + 46 → B ∉ σ.live := fun B h₁ h₂ => by
    have := hl (B - a) (by omega) (by omega)
    rwa [show a + (B - a) = B by omega] at this
  have h16 : RK ≠ a + 16 := by omega
  have h17 : RK ≠ a + 17 := by omega
  rw [levelWork, wp_scope, hn]
  refine ⟨hl' _ (by omega) (by omega), by omega, ?_⟩
  set σ₁ := σ.alloc (a + 16) n with hσ₁
  have hn₁ : σ₁.var (t + 24) = n := by simp [hσ₁, hn]
  have hL₁ : σ₁.live = (a + 16) :: σ.live := rfl
  have u₁ : σ₁.used = σ.used + n := HState.used_alloc _ (hl' _ (by omega) (by omega)) _
  have hn17 : a + 17 ∉ σ₁.live := by
    rw [hL₁]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hl' _ (by omega) (by omega)⟩
  rw [wp_scope, hn₁]
  refine ⟨hn17, by omega, ?_⟩
  set σ₂ := σ₁.alloc (a + 17) n with hσ₂
  have hL₂ : σ₂.live = (a + 17) :: (a + 16) :: σ.live := rfl
  have u₂ : σ₂.used = σ.used + n + n := by
    rw [hσ₂, HState.used_alloc _ hn17, u₁]
  have v₂ : ∀ x, σ₂.var x = σ.var x := fun x => rfl
  have ar₂ : ∀ B, B ≠ a + 16 → B ≠ a + 17 → σ₂.arr B = σ.arr B := fun B h₁ h₂ => by
    simp [hσ₂, hσ₁, h₁, h₂]
  rw [wp_seq]
  refine (levelLists_wp (σ := σ₂) (rk := rk) hac hR (by rw [v₂, h1]) (by rw [v₂, hhi])
    (by rw [v₂, hn]) (by rw [v₂, hlo]) (by rw [v₂, hn1]) (by rw [ar₂ _ (by omega) (by omega), hC])
    (by rw [ar₂ _ (by omega) (by omega), hQ]) (by rw [ar₂ _ h16 h17, hRK])
    (by simp [hσ₂, hσ₁, hndef]) hRa
    (fun i h₁ h₂ h₃ h₄ => by
      rw [hL₂]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, hl' _ (by omega) (by omega)⟩)
    (by rw [u₂]; omega) hw).mono fun c₁ σ₃ ⟨hc₁, hLR, K₃, hL₃, hU₃⟩ => ?_
  have v₃ : ∀ x, x < t + 27 → σ₃.var x = σ.var x := fun x hx => by
    rw [K₃.var x (by simp only [win]; omega), v₂]
  have ar₃ : ∀ B, ¬ (a + 13 ≤ B ∧ B ≤ a + 16 ∨ a + 20 ≤ B ∧ B < a + 40) → B ≠ a + 17 →
      σ₃.arr B = σ.arr B := fun B h₁ h₂ => by
    rw [K₃.arr B h₁, ar₂ B (by omega) h₂]
  refine (levelRanks_wp (σ := σ₃) (rk := rk) hac hR (by rw [v₃ _ (by omega), h0])
    (by rw [v₃ _ (by omega), h1]) (by rw [K₃.var _ (by simp only [win]; omega), v₂, hN])
    (by rw [v₃ _ (by omega), hn]) (by rw [v₃ _ (by omega), hlo])
    (by rw [ar₃ _ (by omega) (by omega), hQ]) (by rw [ar₃ _ (by omega) (by omega), hG]) hLR
    (by rw [K₃.arr _ (by omega)]; simp [hσ₂, hndef]) (by rw [ar₃ _ (by omega) h17, hRK]) hRa
    (fun i h₁ h₂ => by
      rw [hL₃, hL₂]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, hl' _ (by omega) (by omega)⟩)
    (by rw [hU₃, u₂]; omega) hw).mono fun c₂ σ₄ ⟨hc₂, hRK₄, K₄, hL₄, hU₄⟩ => ?_
  set τ := (σ₄.free (a + 17)).free (a + 16) with hτ
  have Kall : Keeps (win t 27 80) (fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46) σ τ :=
    (((((Keeps.refl σ).alloc (Or.inr ⟨by omega, by omega⟩) n).alloc
      (Or.inr ⟨by omega, by omega⟩) n).trans
      (K₃.mono (fun x h => h) fun B h => Or.inr (by omega))).trans
      (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).free
        (Or.inr ⟨by omega, by omega⟩) |>.free (Or.inr ⟨by omega, by omega⟩)
  have hLτ : τ.live = σ.live := by simp [hτ, hL₄, hL₃, hL₂]
  have hRKτ : τ.arr RK = (σ₄.arr RK) := by simp [hτ, h16, h17]
  refine ⟨by omega, by rw [hRKτ, hRK₄], Kall, hLτ, ?_⟩
  simp only [HState.used, hLτ]
  refine usedOf_congr fun B hB => ?_
  by_cases hBR : B = RK
  · subst hBR
    rw [hRKτ, hRK₄, hRK, length_tab, length_tab]
  · rw [Kall.arr B fun h => h.elim hBR fun h' => hl' B h'.1 h'.2 hB]

/-- Round `k` of the loop over the levels: the level `d = N - 1 - k`, its size `n = CNT[d]`, its
first position `lo = hi - n`, its work, and `hi := lo`. -/
def levelBody (t a nv RK : ℕ) : Stmt :=
  .seq (.alu .sub (t + 23) nv (t + 1)) <| .seq (.alu .sub (t + 23) (t + 23) (t + 21)) <|
    .seq (.load (t + 24) (a + 6) (t + 23)) <| .seq (.alu .sub (t + 25) (t + 20) (t + 24)) <|
    .seq (.alu .add (t + 26) (t + 24) (t + 1)) <|
    .seq (levelWork t a nv RK) (.alu .add (t + 20) (t + 25) t)

/-- **Round `k` of the loop over the levels**: the vertices of depth `N - 1 - k` receive their
level ranks. -/
theorem levelBody_wp {t a nv RK k : ℕ} {R0 : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic) (hk : k < N) (hnv : nv < t ∨ t + 80 ≤ nv)
    (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1) (hN : σ.var nv = N)
    (hkv : σ.var (t + 21) = k) (hhi : σ.var (t + 20) = lst N par (N - k))
    (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hQ : σ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0))
    (hCNT : σ.arr (a + 6) =
      tab N (fun e => ((List.range N).filter fun v => dep N par mark v = e).length))
    (hG : σ.arr (a + 7) = tab N (gr N par mark))
    (hRK : σ.arr RK = tab N (fun v => if N - k ≤ dep N par mark v
      then ext0 (forestOf N par mark).levelRank v else R0 v))
    (hRa : RK < a ∨ a + 60 ≤ RK) (hl : ∀ i, 13 ≤ i → i < 46 → a + i ∉ σ.live)
    (hcap : σ.used + 128 * (N + 1) < 2 ^ w) (hw : N + 2 < 2 ^ w) :
    WP w (levelBody t a nv RK) (fun c τ =>
      c ≤ 310 * (lv N par (N - 1 - k)).length + 400 * (lv N par (N - k)).length + 320 ∧
      τ.arr RK = tab N (fun v => if N - 1 - k ≤ dep N par mark v
        then ext0 (forestOf N par mark).levelRank v else R0 v) ∧
      τ.var (t + 20) = lst N par (N - 1 - k) ∧
      Keeps (fun x => x = t + 20 ∨ win t 23 80 x) (fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46)
        σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hd1 : N - 1 - k + 1 = N - k := by omega
  have hcnt := (length_lv hac (N - 1 - k)).symm
  have hlst := lst_succ (N := N) (par := par) (N - 1 - k)
  rw [hd1] at hlst
  have hle := lst_le hac (N - k)
  wp_simp [levelBody, hN, h1, hkv, hhi, hCNT, getD_tab _ (show N - 1 - k < N by omega), hcnt]
  refine ⟨by omega, by omega, by simp; omega, by omega, by omega, ?_⟩
  refine (levelWork_wp (d := N - 1 - k) (rk := fun v => if N - k ≤ dep N par mark v
      then ext0 (forestOf N par mark).levelRank v else R0 v) hac
    (fun x hx hdx => by simp only [hdx, hd1, le_refl, ↓reduceIte]) hnv ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ hRa ?_ ?_ hw).mono fun c τ ⟨hc, hRK', K, hL, hU⟩ => ?_
  · simp [h0]
  · simp [h1]
  · simp [hN, show nv ≠ t + 26 by omega, show nv ≠ t + 25 by omega, show nv ≠ t + 24 by omega,
      show nv ≠ t + 23 by omega]
  · simp [hhi, hd1]
  · simp
  · simp
    omega
  · simp
  · exact hC
  · exact hQ
  · exact hG
  · exact hRK
  · exact hl
  · simpa using hcap
  have v₀ : τ.var t = 0 := by rw [K.var _ (by simp only [win]; omega)]; simp [h0]
  have v₂₅ : τ.var (t + 25) = lst N par (N - 1 - k) := by
    rw [K.var _ (by simp only [win]; omega)]
    simp only [HState.setVar_apply]
    split_ifs <;> omega
  rw [hd1] at hc
  refine ⟨by omega, by omega, ?_, by omega, ?_, by simpa using hL, by simpa using hU⟩
  · rw [hRK']
    refine tab_congr fun v hv => ?_
    by_cases hdv : dep N par mark v = N - 1 - k
    · have hm := (mem_map_lst hac (N - 1 - k) v).2 ⟨hv, hdv⟩
      simp only [hm, ↓reduceIte, hdv, le_refl]
    · have hm : v ∉ (List.range (lv N par (N - 1 - k)).length).map
          (fun i => (bfs N par).getD (lst N par (N - 1 - k) + i) 0) := fun h =>
        hdv ((mem_map_lst hac (N - 1 - k) v).1 h).2
      simp only [hm, ↓reduceIte]
      by_cases h₂ : N - k ≤ dep N par mark v
      · simp only [h₂, ↓reduceIte, show N - 1 - k ≤ dep N par mark v by omega]
      · simp only [h₂, ↓reduceIte, show ¬ N - 1 - k ≤ dep N par mark v by omega]
  · refine (((((((Keeps.refl (V := fun x => x = t + 20 ∨ win t 23 80 x)
      (A := fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46) σ).setVar
      (Or.inr (show win t 23 80 (t + 23) by simp only [win]; omega)) _).setVar
      (Or.inr (show win t 23 80 (t + 23) by simp only [win]; omega)) _).setVar
      (Or.inr (show win t 23 80 (t + 24) by simp only [win]; omega)) _).setVar
      (Or.inr (show win t 23 80 (t + 25) by simp only [win]; omega)) _).setVar
      (Or.inr (show win t 23 80 (t + 26) by simp only [win]; omega)) _).trans
      (K.mono (fun x h => Or.inr (by simp only [win] at h ⊢; omega)) fun B h => h)).setVar
      (Or.inl rfl) _

end GraphLinear.KernelMachine.ForestRank
