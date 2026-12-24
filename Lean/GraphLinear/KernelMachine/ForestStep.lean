import GraphLinear.KernelMachine.ForestLevel
import GraphLinear.KernelMachine.ForestLevelPasses
import GraphLinear.KernelMachine.ForestPasses
import GraphLinear.Routines.ListRank
import GraphLinear.Routines.SortWithin

/-!
# The lists of child ranks of one level

`levelLists t a RK` computes, for the level `d` of the forest of the tables, the shortlex ranks
of the sorted lists of the ranks of the children of its vertices (`records lem::forest`): the
offsets of the lists (`offPass`, into the scoped array `OFF = a + 13`), the ranks of the next
level in the breadth-first order (`ePass`, into `E = a + 14`), which is the concatenation of the
lists, every list sorted (`Routines.sortWithinBody`, into `OUTE = a + 15`, scratch arrays
`a + 20, …, a + 27`), and the shortlex ranks of the sorted lists (`Routines.listRankBody`, into
the array `LR = a + 16` of the caller, scratch arrays `a + 20, …, a + 39`). The subroutines use
the variables `t + 60, …, t + 79`. The cost is at most `200 n + 400 m + 250` for the sizes `n`
and `m` of the level and of the next level (`levelLists_wp`).
-/

namespace GraphLinear.KernelMachine.ForestRank

open Structured Routines

variable {w : ℕ}

/-- The lists of child ranks of a level and their shortlex ranks. -/
def levelLists (t a RK : ℕ) : Stmt :=
  .scope (a + 13) (t + 26) <| .seq (offPass t a) <|
    .scope (a + 14) (t + 27) <| .seq (ePass t a RK) <|
    .scope (a + 15) (t + 27) <|
    .seq (sortWithinBody (t + 60) (t + 24) (t + 27) (t + 27) (a + 13) (a + 14) (a + 20) (a + 15))
      (listRankBody (t + 60) (t + 24) (t + 27) (t + 27) (a + 13) (a + 15) (a + 20) (a + 16))

variable {N : ℕ} {par mark : ℕ → ℕ}

theorem preSum_ends (hac : (forestOf N par mark).Acyclic) {d : ℕ} (R : ℕ → ℕ) {i : ℕ}
    (hi : i ≤ (lv N par d).length) :
    preSum (ends N par) (fun j => (bfs N par).getD j 0) (lst N par d) i =
      offs (lvLists N par d R) i := by
  rw [offs_lvLists hac R hi, preSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ends_succ]
  omega

/-- **The lists of child ranks of a level.** -/
theorem levelLists_wp {t a RK d : ℕ} {rk : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic)
    (hR : ∀ x < N, dep N par mark x = d + 1 → rk x = ext0 (forestOf N par mark).levelRank x)
    (h1 : σ.var (t + 1) = 1) (hhi : σ.var (t + 20) = lst N par (d + 1))
    (hn : σ.var (t + 24) = (lv N par d).length) (hlo : σ.var (t + 25) = lst N par d)
    (hn1 : σ.var (t + 26) = (lv N par d).length + 1)
    (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hQ : σ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0))
    (hRK : σ.arr RK = tab N rk) (hLR : (σ.arr (a + 16)).length = (lv N par d).length)
    (hRa : RK < a ∨ a + 60 ≤ RK)
    (hl : ∀ i, 13 ≤ i → i < 40 → i ≠ 16 → i ≠ 17 → a + i ∉ σ.live)
    (hcap : σ.used + 64 * (N + 1) < 2 ^ w) (hw : N + 2 < 2 ^ w) :
    WP w (levelLists t a RK) (fun c τ =>
      c ≤ 200 * (lv N par d).length + 400 * (lv N par (d + 1)).length + 250 ∧
      τ.arr (a + 16) =
        tab (lv N par d).length (lsRank ((lvLists N par d rk).map Lists.msetSort)) ∧
      Keeps (win t 27 80) (fun B => a + 13 ≤ B ∧ B ≤ a + 16 ∨ a + 20 ≤ B ∧ B < a + 40) σ τ ∧
      τ.live = σ.live ∧
      τ.used = σ.used) σ := by
  set n := (lv N par d).length with hndef
  set m := (lv N par (d + 1)).length with hmdef
  set ls := lvLists N par d rk with hls
  have hlen : ls.length = n := length_lvLists _ _
  have hflat : ls.flatten = (lv N par (d + 1)).map rk := flatten_lvLists d rk
  have hflen : ls.flatten.length = m := by rw [hflat, List.length_map]
  have hlst : lst N par (d + 1) = lst N par d + n := lst_succ d
  have hle₂ := lst_le hac (d + 2)
  rw [lst_succ, hlst] at hle₂
  rw [← hmdef] at hle₂
  have hpos : ∀ i < n, lst N par d + i < N ∧ (bfs N par).getD (lst N par d + i) 0 < N :=
    fun i hi => by
      obtain ⟨h₁, h₂, h₃, -⟩ := getD_lst_lt hac (d := d) hi
      exact ⟨h₁, h₂ ▸ h₃⟩
  have hpos' : ∀ k < m, lst N par (d + 1) + k < N ∧
      (bfs N par).getD (lst N par (d + 1) + k) 0 < N := fun k hk => by
    obtain ⟨h₁, h₂, h₃, -⟩ := getD_lst_lt hac (d := d + 1) hk
    exact ⟨h₁, h₂ ▸ h₃⟩
  have hpre : preSum (ends N par) (fun j => (bfs N par).getD j 0) (lst N par d) n = m := by
    have e := offs_length (ls := lvLists N par d rk)
    rw [length_lvLists] at e
    rw [preSum_ends hac rk le_rfl, e]
    exact hflen
  have hl' : ∀ B, a + 13 ≤ B → B < a + 40 → B ≠ a + 16 → B ≠ a + 17 → B ∉ σ.live :=
    fun B h₁ h₂ h₃ h₄ => by
    have := hl (B - a) (by omega) (by omega) (by omega) (by omega)
    rwa [show a + (B - a) = B by omega] at this
  -- the offsets
  rw [levelLists, wp_scope, hn1]
  refine ⟨hl' _ le_rfl (by omega) (by omega) (by omega), by omega, ?_⟩
  set σ₁ := σ.alloc (a + 13) (n + 1) with hσ₁
  have u₁ : σ₁.used = σ.used + (n + 1) :=
    HState.used_alloc _ (hl' _ le_rfl (by omega) (by omega) (by omega)) _
  rw [wp_seq]
  refine (offPass_wp (N := N) (cc := ends N par) (ord := fun j => (bfs N par).getD j 0)
    (by simp [hσ₁, h1]) (by simp [hσ₁, hn]) (by simp [hσ₁, hlo]) (by simp [hσ₁, hQ])
    (by simp [hσ₁, hC]) (by simp [hσ₁]) hpos (fun v hv => ends_le hv) (by omega)
    (by omega)).mono fun c₁ σ₂ ⟨hc₁, hOFF, h27, K₂, hL₂, hU₂⟩ => ?_
  rw [hpre] at h27
  have v₂ : ∀ x, x < t + 27 ∨ t + 35 ≤ x → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by simp only [win]; omega)]; rfl
  have ar₂ : ∀ B, B ≠ a + 13 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB]; simp [hσ₁, hB]
  have hL₂' : σ₂.live = (a + 13) :: σ.live := by rw [hL₂]; rfl
  -- the ranks of the next level
  have hn14 : a + 14 ∉ σ₂.live := by
    rw [hL₂']
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hl' _ (by omega) (by omega) (by omega) (by omega)⟩
  rw [wp_scope, h27]
  refine ⟨hn14, by rw [hU₂, u₁]; omega, ?_⟩
  set σ₃ := σ₂.alloc (a + 14) m with hσ₃
  have hRK₃ : σ₃.arr RK = tab N rk := by
    simp only [hσ₃, HState.alloc_arr, show RK ≠ a + 14 by omega, ↓reduceIte,
      ar₂ _ (show RK ≠ a + 13 by omega), hRK]
  rw [wp_seq]
  refine (ePass_wp (N := N) (rk := rk) (ord := fun j => (bfs N par).getD j 0)
    (hi := lst N par (d + 1)) (by simp [hσ₃, v₂, h1]) (by simp [hσ₃, h27])
    (by simp [hσ₃, v₂, hhi]) (by simp [hσ₃, ar₂, hQ]) hRK₃
    (by simp [hσ₃]) (by omega) hpos' (by omega)).mono
    fun c₂ σ₄ ⟨hc₂, hE, K₄, hL₄, hU₄⟩ => ?_
  rw [tab_lv hac (d + 1) rk, ← hflat] at hE
  have v₄ : ∀ x, x < t + 27 ∨ t + 35 ≤ x → σ₄.var x = σ.var x := fun x hx => by
    rw [K₄.var x (by simp only [win]; omega)]; exact v₂ x hx
  have h27' : σ₄.var (t + 27) = m := by rw [K₄.var _ (by simp only [win]; omega)]; simpa [hσ₃]
  have ar₄ : ∀ B, B ≠ a + 13 → B ≠ a + 14 → σ₄.arr B = σ.arr B := fun B h₁ h₂ => by
    rw [K₄.arr B h₂]; simp [hσ₃, h₂, ar₂ B h₁]
  have hOFF₄ : σ₄.arr (a + 13) = tab (ls.length + 1) (offs ls) := by
    rw [K₄.arr _ (by omega)]
    simp only [hσ₃, HState.alloc_arr, show a + 13 ≠ a + 14 by omega, ↓reduceIte, hOFF, hlen]
    exact tab_congr fun i hi => preSum_ends hac rk (by omega)
  have hL₄' : σ₄.live = (a + 14) :: (a + 13) :: σ.live := by rw [hL₄, ← hL₂']; rfl
  have u₄ : σ₄.used = σ.used + (n + 1) + m := by
    rw [hU₄, hσ₃, HState.used_alloc _ hn14, hU₂, u₁]
  -- the sorted lists
  have hn15 : a + 15 ∉ σ₄.live := by
    rw [hL₄']
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, hl' _ (by omega) (by omega) (by omega) (by omega)⟩
  rw [wp_scope, h27']
  refine ⟨hn15, by rw [u₄]; omega, ?_⟩
  set σ₅ := σ₄.alloc (a + 15) m with hσ₅
  have hL₅ : σ₅.live = (a + 15) :: (a + 14) :: (a + 13) :: σ.live := by
    rw [hσ₅, HState.alloc_live, hL₄']
  have u₅ : σ₅.used = σ.used + (n + 1) + m + m := by
    rw [hσ₅, HState.used_alloc _ hn15, u₄]
  have hl₅ : ∀ B, a + 20 ≤ B → B < a + 40 → B ∉ σ₅.live := fun B h₁ h₂ => by
    rw [hL₅]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hl' _ (by omega) (by omega) (by omega) (by omega)⟩
  rw [wp_seq]
  refine (sortWithinBody_wp (M := m) (ls := ls) (lt_of_mem_lvLists hac hR) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => hl₅ B h₁ (by omega)) (by rw [u₅, hlen, hflen]; omega)
    (by simp [hσ₅, v₄, hn, hlen]) (by simp [hσ₅, h27', hflen]) (by simp [hσ₅, h27'])
    (by simp [hσ₅, hOFF₄]) (by simp [hσ₅, hE]) (by simp [hσ₅, hflen])).mono
    fun c₃ σ₆ ⟨hc₃, hOUT, K₆, hL₆, hU₆⟩ => ?_
  -- the shortlex ranks
  set ls' := ls.map Lists.msetSort with hls'
  have hlen' : ls'.length = n := by rw [hls', List.length_map, hlen]
  have hflen' : ls'.flatten.length = m := by
    rw [← offs_length, hls', offs_map_msetSort, List.length_map, offs_length, hflen]
  have hM' : ∀ l ∈ ls', ∀ x ∈ l, x < m := by
    intro l hl x hx
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    rw [Lists.msetSort, Multiset.mem_sort, Multiset.mem_coe] at hx
    exact lt_of_mem_lvLists hac hR l₀ hl₀ x hx
  have v₆ : ∀ x, x < t + 27 → σ₆.var x = σ.var x := fun x hx => by
    rw [K₆.var x (by omega)]; simpa [hσ₅] using v₄ x (Or.inl hx)
  have h27₆ : σ₆.var (t + 27) = m := by rw [K₆.var _ (by omega)]; simpa [hσ₅] using h27'
  have hOFF₆ : σ₆.arr (a + 13) = tab (ls'.length + 1) (offs ls') := by
    rw [K₆.arr _ (by omega)]
    simp only [hσ₅, HState.alloc_arr, show a + 13 ≠ a + 15 by omega, ↓reduceIte, hOFF₄, hlen,
      hlen']
    exact tab_congr fun i _ => (offs_map_msetSort ls i).symm
  have hLR₆ : (σ₆.arr (a + 16)).length = ls'.length := by
    rw [K₆.arr _ (by omega)]
    simp only [hσ₅, HState.alloc_arr, show a + 16 ≠ a + 15 by omega, ↓reduceIte,
      ar₄ _ (show a + 16 ≠ a + 13 by omega) (by omega), hLR, hlen']
  refine (listRankBody_wp (M := m) (ls := ls') hM' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun B h₁ h₂ => by rw [hL₆]; exact hl₅ B h₁ (by omega))
    (by rw [hU₆, u₅, hlen', hflen']; omega) (by rw [v₆ _ (by omega), hn, hlen'])
    (by rw [h27₆, hflen']) h27₆ hOFF₆ hOUT hLR₆).mono
    fun c₄ σ₇ ⟨hc₄, hRES, K₇, hL₇, hU₇⟩ => ?_
  rw [hlen, hflen] at hc₃
  rw [hlen', hflen'] at hc₄
  rw [hlen'] at hRES
  set τ := ((σ₇.free (a + 15)).free (a + 14)).free (a + 13) with hτ
  have Kall : Keeps (win t 27 80)
      (fun B => a + 13 ≤ B ∧ B ≤ a + 16 ∨ a + 20 ≤ B ∧ B < a + 40) σ τ :=
    ((((((((Keeps.refl σ).alloc (Or.inl ⟨le_rfl, by omega⟩) (n + 1)).trans
      (K₂.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).alloc
        (Or.inl ⟨by omega, by omega⟩) m).trans
      (K₄.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)).alloc
        (Or.inl ⟨by omega, by omega⟩) m).trans
      (K₆.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).trans
      (K₇.mono (fun x h => by simp only [win]; omega) fun B h => by omega)).free
        (Or.inl ⟨by omega, by omega⟩) |>.free (Or.inl ⟨by omega, by omega⟩)
        |>.free (Or.inl ⟨le_rfl, by omega⟩)
  have hLτ : τ.live = σ.live := by
    simp [hτ, hL₇, hL₆, hL₅]
  refine ⟨by omega, by simp [hτ, hRES], Kall, hLτ, ?_⟩
  simp only [HState.used, hLτ]
  refine usedOf_congr fun B hB => ?_
  by_cases hB16 : B = a + 16
  · subst hB16
    simp [hτ, hRES, hLR]
  · have hB' : ¬ (a + 13 ≤ B ∧ B ≤ a + 16 ∨ a + 20 ≤ B ∧ B < a + 40) := fun h => by
      rcases h with h | h
      · exact hl' B h.1 (by omega) hB16 (by omega) hB
      · exact hl' B (by omega) h.2 (by omega) (by omega) hB
    rw [Kall.arr B hB']

end GraphLinear.KernelMachine.ForestRank
