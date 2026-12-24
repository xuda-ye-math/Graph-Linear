import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.SeedPhases
import GraphLinear.Structured.Scopes

/-!
# The kernel procedure on the machine: the seed names

The program `seedNamesWith FR t a k` of the stage `seedNames` (`kernel def::seeds`), parametric
in a routine `FR` that ranks a rooted forest level by level (`SeedPhases.ForestRankSpec`, the
contract of `records lem::forest`): it puts the depth `r = ℓ²` and two zeros into its window of
variables, allocates the array `1013` of the names, allocates the eight scratch arrays
`1100, …, 1107` of `n` cells, builds the forest of the unfoldings of the retained candidates and
ranks it (`SeedPhases.seedBuild`, `SeedPhases.seedRank`), releases the scratch arrays and runs
its continuation.

`seedNamesWith_spec`: when the first test passes, the stage meets its contract in at most
`8000 (n + m + 1)` operations. The nested scopes of the scratch arrays are handled by
`wp_scopes_post` (the postcondition is on the state after the releases, `frees`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines

namespace SeedNames

variable {w : ℕ}

/-! ### Nested scopes with a postcondition on the state -/

/-- The state after the releases of the arrays of the list `L` at the end of `scopes L`. -/
def frees (τ : HState) (L : List (ℕ × ℕ)) : HState := L.foldr (fun p ρ => ρ.free p.1) τ

theorem frees_cons (τ : HState) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    frees τ (p :: L) = (frees τ L).free p.1 := rfl

theorem frees_var : ∀ (τ : HState) (L : List (ℕ × ℕ)), (frees τ L).var = τ.var
  | _, [] => rfl
  | τ, p :: L => by rw [frees_cons, HState.free_var, frees_var τ L]

theorem frees_inp : ∀ (τ : HState) (L : List (ℕ × ℕ)), (frees τ L).inp = τ.inp
  | _, [] => rfl
  | τ, p :: L => by rw [frees_cons, HState.free_inp, frees_inp τ L]

theorem frees_out : ∀ (τ : HState) (L : List (ℕ × ℕ)), (frees τ L).out = τ.out
  | _, [] => rfl
  | τ, p :: L => by rw [frees_cons, HState.free_out, frees_out τ L]

theorem frees_tape : ∀ (τ : HState) (L : List (ℕ × ℕ)), (frees τ L).tape = τ.tape
  | _, [] => rfl
  | τ, p :: L => by rw [frees_cons, HState.free_tape, frees_tape τ L]

theorem frees_head : ∀ (τ : HState) (L : List (ℕ × ℕ)), (frees τ L).head = τ.head
  | _, [] => rfl
  | τ, p :: L => by rw [frees_cons, HState.free_head, frees_head τ L]

theorem frees_arr_of_not_mem : ∀ (τ : HState) (L : List (ℕ × ℕ)) (B : ℕ),
    B ∉ L.map Prod.fst → (frees τ L).arr B = τ.arr B
  | _, [], _, _ => rfl
  | τ, p :: L, B, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    simp only [frees_cons, HState.free_arr, h.1, ↓reduceIte, frees_arr_of_not_mem τ L B h.2]

/-- The releases restore the live arrays below the scratch arrays and free their cells. -/
theorem frees_live_used : ∀ (τ : HState) (L : List (ℕ × ℕ)) (M : List ℕ),
    (L.map Prod.fst).Nodup → (∀ p ∈ L, p.1 ∉ M) →
    τ.live = (L.map Prod.fst).reverse ++ M →
    (frees τ L).live = M ∧
      (frees τ L).used + (L.map fun p => (τ.arr p.1).length).sum = τ.used
  | τ, [], M, _, _, h => by simp [frees, h]
  | τ, p :: L, M, hnd, hM, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpM := hM p (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := frees_live_used τ L (p.1 :: M) hnd.2 (fun q hq => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩), hM q (List.mem_cons_of_mem _ hq)⟩)
      (by rw [h]; simp)
    have hu := HState.used_free (frees τ L) ih1 hpM
    rw [frees_arr_of_not_mem τ L p.1 hnd.1] at hu
    refine ⟨by rw [frees_cons, HState.free_live, ih1]; rfl, ?_⟩
    rw [frees_cons, List.map_cons, List.sum_cons]
    omega

/-- **Nested scopes** with a postcondition on the state after the releases. -/
theorem wp_scopes_post {s : Stmt} : ∀ (L : List (ℕ × ℕ)) (σ : HState) (P : ℕ → HState → Prop),
    (L.map Prod.fst).Nodup → (∀ p ∈ L, p.1 ∉ σ.live) →
    σ.used + (L.map fun p => σ.var p.2).sum < 2 ^ w →
    WP w s (fun c τ => P (c + (L.map fun p => σ.var p.2 + 1).sum) (frees τ L)) (allocs σ L) →
    WP w (scopes L s) P σ
  | [], σ, P, _, _, _, h => by simpa [scopes, allocs, frees] using h
  | p :: L, σ, P, hnd, hl, hcap, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hl p (List.mem_cons_self ..)
    show WP w (.scope p.1 p.2 (scopes L s)) _ σ
    rw [wp_scope]
    simp only [List.map_cons, List.sum_cons] at hcap h
    refine ⟨hp, by omega, ?_⟩
    refine wp_scopes_post L (σ.alloc p.1 (σ.var p.2)) (fun c τ => P (c + σ.var p.2 + 1)
      (τ.free p.1)) hnd.2 (fun q hq => ?_) ?_ ?_
    · simp only [HState.alloc_live, List.mem_cons, not_or]
      exact ⟨fun e => hnd.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩), hl q (List.mem_cons_of_mem _ hq)⟩
    · rw [HState.used_alloc _ hp]
      simp only [HState.alloc_var]
      omega
    · rw [allocs_cons] at h
      simp only [HState.alloc_var]
      refine h.mono fun c τ hq => ?_
      rw [frees_cons] at hq
      rwa [show c + (σ.var p.2 + 1 + (L.map fun p => σ.var p.2 + 1).sum) =
        c + (L.map fun p => σ.var p.2 + 1).sum + σ.var p.2 + 1 by omega] at hq

theorem allocs_arr_mem : ∀ (L : List (ℕ × ℕ)) (σ : HState), (L.map Prod.fst).Nodup →
    ∀ p ∈ L, (allocs σ L).arr p.1 = List.replicate (σ.var p.2) 0
  | [], _, _, p, hp => absurd hp (by simp)
  | q :: L, σ, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [allocs_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [allocs_arr_of_not_mem L _ _ hnd.1]
      simp
    · rw [allocs_arr_mem L _ hnd.2 p hp]
      rfl

/-! ### The program -/

/-- The eight scratch arrays of the stage, of `n` cells (the variable `t`) each. -/
def scr (t a : ℕ) : List (ℕ × ℕ) :=
  [(a + 1100, t), (a + 1101, t), (a + 1102, t), (a + 1103, t), (a + 1104, t), (a + 1105, t),
    (a + 1106, t), (a + 1107, t)]

theorem scr_nodup (t a : ℕ) : ((scr t a).map Prod.fst).Nodup := by
  simp [scr]

theorem mem_scr {t a B : ℕ} : B ∈ (scr t a).map Prod.fst ↔ a + 1100 ≤ B ∧ B < a + 1108 := by
  simp only [scr, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

end SeedNames

open SeedNames

/-- **The program of the stage `seedNames`**, for a routine `FR` that ranks a rooted forest: the
depth `r = ℓ²` in `t + 1401`, zero in `t + 1402` and in the node count `t + 1403`, the array
`1013` of `n` cells, the eight scratch arrays, the build and the ranking phases, and the
continuation. -/
def seedNamesWith (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 1401) (t + 999) (t + 999)) <|
  .seq (.const (t + 1402) 0) <| .seq (.const (t + 1403) 0) <|
  .scope (a + 1013) t <|
  .seq (scopes (scr t a) (.seq (SeedPhases.seedBuild t a) (SeedPhases.seedRank FR t a))) k

/-- **The contract of the stage `seedNames`**, for a routine `FR` that meets the contract of the
ranking of a rooted forest. -/
theorem seedNamesWith_spec {FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt} (hFR : SeedPhases.ForestRankSpec FR)
    (R : Procs) (hR : R.seedNames = seedNamesWith FR) :
    StageSpec (fun _ _ es _ _ t a => seedNames es R t a) fun G _ ℓ => FirstTest G ℓ := by
  intro n G _ es ℓ U loc t a w hes hF hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT', hh⟩ := hp
  -- the facts read by the stage
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [seedNames, seedNamesShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [seedNames, seedNamesShape])
  have hℓv : σ.var (t + 999) = ℓ :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [seedNames, seedNamesShape])
  have hNc : σ.var (t + 1220) = numCandidates G ℓ :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [seedNames, seedNamesShape])
  have a04 : σ.arr (a + 1004) = tab (n + 1) (koff G (rows es)) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have a06 : σ.arr (a + 1006) = atab G (rows es) fun h => vnum G ((kernel G).head h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have a07 : σ.arr (a + 1007) = atab G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have a10 : σ.arr (a + 1010) = List.ofFn fun v => leafCount G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have a11 : σ.arr (a + 1011) = klist G (candidates G ℓ) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have a12 : σ.arr (a + 1012) = kflags G (retained G ℓ) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [seedNames, seedNamesShape])
  have hres : a + 1013 ∉ σ.live := hdead _ ⟨1013, Or.inr (by simp [seedNames, seedNamesShape]), rfl⟩
  have hsc : ∀ i < 200, a + 1100 + i ∉ σ.live := fun i hi =>
    hdead _ ⟨1100 + i, Or.inl (by simp [seedNames, seedNamesShape, sc]; omega), by omega⟩
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hAle : (arcs G (rows es)).length ≤ 2 * es.length := SeedSetup.length_arcs_le
  have hcap' : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hℓ2 : ℓ * ℓ < 2 ^ w := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · rw [h0]; exact Nat.two_pow_pos w
    · rw [← pow_two]
      exact (Nat.pow_le_pow_right hpos (by norm_num)).trans_lt hℓ
  show WP w (R.seedNames t a k) (fun c τ' => Q c τ'.out) σ
  rw [hR, seedNamesWith, wp_seq, wp_alu, wp_seq, wp_const, wp_seq, wp_const, wp_scope]
  simp only [AluOp.eval, hℓv]
  refine ⟨hℓ2, Nat.two_pow_pos w, Nat.two_pow_pos w, by simpa using hres, by simp; omega, ?_⟩
  set σ₁ := (((σ.setVar (t + 1401) (ℓ * ℓ)).setVar (t + 1402) 0).setVar (t + 1403) 0).alloc
    (a + 1013) ((((σ.setVar (t + 1401) (ℓ * ℓ)).setVar (t + 1402) 0).setVar (t + 1403) 0).var t)
    with hσ₁
  have v₁ : ∀ x, x ≠ t + 1401 → x ≠ t + 1402 → x ≠ t + 1403 → σ₁.var x = σ.var x := by
    intro x h₁ h₂ h₃
    simp [hσ₁, h₁, h₂, h₃]
  have v₁t : σ₁.var t = n := by rw [v₁ t (by omega) (by omega) (by omega), hn]
  have a₁ : ∀ B, B ≠ a + 1013 → σ₁.arr B = σ.arr B := fun B hB => by simp [hσ₁, hB]
  have a₁13 : σ₁.arr (a + 1013) = List.replicate n 0 := by simp [hσ₁, hn]
  have l₁ : σ₁.live = (a + 1013) :: σ.live := rfl
  have u₁ : σ₁.used = σ.used + n := by
    rw [hσ₁, HState.used_alloc _ (by simpa using hres)]
    simp [hn]
  have o₁ : σ₁.inp = σ.inp ∧ σ₁.out = σ.out ∧ σ₁.tape = σ.tape ∧ σ₁.head = σ.head :=
    ⟨rfl, rfl, rfl, rfl⟩
  have r₁ : σ₁.var (t + 1401) = ℓ * ℓ ∧ σ₁.var (t + 1402) = 0 ∧ σ₁.var (t + 1403) = 0 := by
    simp [hσ₁]
  clear_value σ₁
  clear hσ₁
  have hsum : ((scr t a).map fun p => σ₁.var p.2).sum = 8 * n := by
    simp [scr, v₁t]
    ring
  have hsum1 : ((scr t a).map fun p => σ₁.var p.2 + 1).sum = 8 * (n + 1) := by
    simp [scr, v₁t]
    ring
  have hscl : ∀ p ∈ scr t a, p.1 ∉ σ₁.live := by
    intro p hp
    have hp' := mem_scr.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
    rw [l₁, List.mem_cons, not_or]
    refine ⟨by omega, ?_⟩
    have := hsc (p.1 - (a + 1100)) (by omega)
    rwa [show a + 1100 + (p.1 - (a + 1100)) = p.1 by omega] at this
  rw [wp_seq]
  refine wp_scopes_post (scr t a) σ₁ _ (scr_nodup t a) hscl (by rw [hsum, u₁]; omega) ?_
  rw [hsum1]
  set ρ₀ := allocs σ₁ (scr t a) with hρ₀
  have v₀ : ρ₀.var = σ₁.var := allocs_var _ _
  have a₀ : ∀ B, ¬ (a + 1100 ≤ B ∧ B < a + 1108) → ρ₀.arr B = σ₁.arr B := fun B hB =>
    allocs_arr_of_not_mem _ _ _ fun h => hB (mem_scr.1 h)
  have a₀s : ∀ B, a + 1100 ≤ B → B < a + 1108 → ρ₀.arr B = tab n fun _ => 0 := by
    intro B hB₁ hB₂
    have hm : (B, t) ∈ scr t a := by
      simp only [scr, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true]
      omega
    rw [allocs_arr_mem _ _ (scr_nodup t a) _ hm, v₁t, replicate_eq_tab]
  have l₀ : ρ₀.live = ((scr t a).map Prod.fst).reverse ++ σ₁.live := allocs_live _ _
  have u₀ : ρ₀.used = σ₁.used + 8 * n := by
    rw [hρ₀, allocs_used _ _ (scr_nodup t a) hscl, hsum]
  have o₀ : ρ₀.inp = σ.inp ∧ ρ₀.out = σ.out ∧ ρ₀.tape = σ.tape ∧ ρ₀.head = σ.head := by
    rw [hρ₀, allocs_inp, allocs_out, allocs_tape, allocs_head]
    exact o₁
  clear_value ρ₀
  clear hρ₀
  have hnil : ∀ f : SeedForest.Nd → ℕ, f SeedForest.z = 0 → ∀ B, a + 1100 ≤ B → B < a + 1108 →
      ρ₀.arr B = SeedBuild.nodeTab n [] f := fun f hf B h₁ h₂ => by
    rw [a₀s B h₁ h₂, SeedBuild.nodeTab]
    exact tab_congr fun _ _ => by simp [hf]
  have hE : SeedBuild.Env t a n (arcs G (rows es)).length (SeedKernel.kmodel G (rows es) ℓ)
      (koff G (rows es)) ρ₀ :=
    ⟨by rw [v₀, v₁t], by rw [v₀, v₁ _ (by omega) (by omega) (by omega), h1],
      by rw [v₀, r₁.1]; simp [SeedKernel.kmodel, seedRadius, pow_two],
      by rw [v₀, r₁.2.1],
      by rw [a₀ _ (by omega), a₁ _ (by omega), a04],
      fun j => by rw [a₀ _ (by omega), a₁ _ (by omega), a06]; rfl,
      by rw [a₀ _ (by omega), a₁ _ (by omega), a06]; simp [atab],
      fun j => by rw [a₀ _ (by omega), a₁ _ (by omega), a07]; rfl,
      by rw [a₀ _ (by omega), a₁ _ (by omega), a07]; simp [atab],
      fun v => by rw [a₀ _ (by omega), a₁ _ (by omega), a10]; rfl,
      by rw [a₀ _ (by omega), a₁ _ (by omega), a10]; simp⟩
  have hN0 : SeedBuild.Nodes a n [] ρ₀ :=
    ⟨hnil SeedForest.Nd.par rfl (a + 1100) (by simp) (by simp),
      hnil SeedForest.Nd.mark rfl (a + 1101) (by simp) (by simp),
      hnil SeedForest.Nd.dep rfl (a + 1102) (by simp) (by simp),
      hnil SeedForest.Nd.vx rfl (a + 1103) (by simp) (by simp),
      hnil SeedForest.Nd.ex rfl (a + 1104) (by simp) (by simp)⟩
  rw [wp_seq]
  refine (SeedPhases.seedBuild_wp hG hF hE hN0 (by rw [v₀, r₁.2.2])
    (by rw [a₀ _ (by omega), a₁ _ (by omega), a11])
    (by rw [a₀ _ (by omega), a₁ _ (by omega), a12])
    (by rw [v₀, v₁ _ (by omega) (by omega) (by omega), hNc]; simp [numCandidates, klist])
    (by omega) (by rw [seedRadius, pow_two]; exact hℓ2)).mono
    fun c₁ ρ₁ hB₁ => ?_
  obtain ⟨hc₁, hN₁, hm₁, hK₁, hl₁, hu₁⟩ := hB₁
  have v₀₁ : ∀ x, ¬ (t + 1403 ≤ x ∧ x < t + 1442) → ρ₁.var x = ρ₀.var x := hK₁.var
  have a₀₁ : ∀ B, ¬ (a + 1100 ≤ B ∧ B < a + 1105) → ρ₁.arr B = ρ₀.arr B := hK₁.arr
  have hl₁' : ∀ i < 60, a + 1200 + i ∉ ρ₁.live := by
    intro i hi h
    rw [hl₁, l₀, l₁, List.mem_append, List.mem_reverse, List.mem_cons] at h
    rcases h with h | h | h
    · have := mem_scr.1 h
      omega
    · omega
    · exact hsc (100 + i) (by omega) (by rwa [show a + 1100 + (100 + i) = a + 1200 + i by omega])
  have hz : ∀ B, a + 1105 ≤ B → B < a + 1108 → ρ₁.arr B = tab n fun _ => 0 := fun B h₁ h₂ => by
    rw [a₀₁ _ (by omega), a₀s _ (by omega) h₂]
  have hcapR : ρ₁.used + 256 * (n + 1) < 2 ^ w := by rw [hu₁, u₀, u₁]; linarith
  have hw4 : 4096 * (n + 1) < 2 ^ w := by linarith
  refine (SeedPhases.seedRank_wp (w := w) hFR hG hF hN₁ (by rw [v₀₁ t (by omega), v₀, v₁t])
    (by rw [v₀₁ _ (by omega), v₀, v₁ _ (by omega) (by omega) (by omega), h1]) hm₁
    (hz _ (by simp) (by simp)) (hz _ (by simp) (by simp)) (hz _ (by simp) (by simp))
    (by rw [a₀₁ _ (by omega), a₀ _ (by omega), a₁13, replicate_eq_tab]) hl₁'
    hcapR hw4).mono
    fun c₂ ρ₂ hB₂ => ?_
  obtain ⟨hc₂, hO₂, hS₂, hL5, hL6, hL7, hK₂, hl₂, hu₂⟩ := hB₂
  have v₁₂ : ∀ x, ¬ SeedPhases.rankV t x → ρ₂.var x = ρ₁.var x := hK₂.var
  have a₁₂ : ∀ B, ¬ SeedPhases.rankW a B → ρ₂.arr B = ρ₁.arr B := hK₂.arr
  -- the releases of the scratch arrays
  obtain ⟨hlτ, huτ⟩ := frees_live_used ρ₂ (scr t a) σ₁.live (scr_nodup t a) hscl
    (by rw [hl₂, hl₁, l₀])
  have hlen : ∀ B, a + 1100 ≤ B → B < a + 1108 → (ρ₂.arr B).length = n := by
    intro B h₁ h₂
    by_cases h5 : B < a + 1105
    · rw [a₁₂ B (by simp only [SeedPhases.rankW]; omega)]
      have e : ∀ L f, (SeedBuild.nodeTab n L f).length = n := fun _ _ => length_tab _ _
      rcases (show B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102 ∨ B = a + 1103 ∨ B = a + 1104 by
        omega) with rfl | rfl | rfl | rfl | rfl
      · rw [hN₁.par, e]
      · rw [hN₁.mark, e]
      · rw [hN₁.dep, e]
      · rw [hN₁.vx, e]
      · rw [hN₁.ex, e]
    · rcases (show B = a + 1105 ∨ B = a + 1106 ∨ B = a + 1107 by omega) with rfl | rfl | rfl
      · exact hL5
      · exact hL6
      · exact hL7
  have hlsum : ((scr t a).map fun p => (ρ₂.arr p.1).length).sum = 8 * n := by
    simp only [scr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hlen _ (by simp) (by simp), hlen _ (by simp) (by simp), hlen _ (by simp) (by simp),
      hlen _ (by simp) (by simp), hlen _ (by simp) (by simp), hlen _ (by simp) (by simp),
      hlen _ (by simp) (by simp), hlen _ (by simp) (by simp)]
    ring
  have hVL : ((VL G es ℓ U).map Prod.fst).Nodup := by
    unfold VL
    simp
  have hsyn : ∀ x, ¬ win t 1400 1700 x → (frees ρ₂ (scr t a)).var x = σ.var x := by
    intro x hx
    simp only [win] at hx
    rw [frees_var, v₁₂ x (by simp only [SeedPhases.rankV]; omega), v₀₁ x (by omega), v₀,
      v₁ x (by omega) (by omega) (by omega)]
  refine (hk (fun h => h) (frees ρ₂ (scr t a))
    ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c τ' hq => ?_
  · have hi' : p.1 = 1013 := by simpa [seedNames, seedNamesShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp
      (mem_FLK (p := is 1013 (ktab G fun x => bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1)))
        (by unfold FLK; mem_tac)) hi'
    show (frees ρ₂ (scr t a)).arr (a + 1013) = _
    rw [frees_arr_of_not_mem _ _ _ fun h => by have := mem_scr.1 h; omega]
    exact hO₂
  · have hx' : p.1 = 1400 := by simpa [seedNames, seedNamesShape] using hx
    obtain rfl := eq_of_fst_eq hVL hp (show (1400, #(seeds G ℓ)) ∈ VL G es ℓ U by
      unfold VL; mem_tac) hx'
    show (frees ρ₂ (scr t a)).var (t + 1400) = _
    rw [frees_var]
    exact hS₂
  · rw [frees_inp, hK₂.inp, hK₁.inp, o₀.1]
  · refine ⟨hsyn, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hB' : ¬ (a + 1100 ≤ B ∧ B < a + 1300) ∧ B ≠ a + 1013 := by
        refine ⟨fun h => hB ⟨B - a, Or.inl ?_, by omega⟩, fun h => hB ⟨1013, Or.inr ?_, h⟩⟩
        · simp only [seedNames, seedNamesShape, sc, List.mem_range'_1]
          omega
        · simp [seedNames, seedNamesShape]
      rw [frees_arr_of_not_mem _ _ _ fun h => by have := mem_scr.1 h; omega,
        a₁₂ B (by simp only [SeedPhases.rankW]; omega), a₀₁ B (by omega), a₀ B (by omega),
        a₁ B hB'.2]
    · rw [hlτ, l₁]
      simp [seedNames, seedNamesShape, Shape.new]
    · change _ = σ.used + n
      rw [hu₂, hu₁, u₀, u₁] at huτ
      rw [hlsum] at huτ
      omega
    · rw [frees_out, hK₂.out, hK₁.out, o₀.2.1]
    · rw [frees_tape, hK₂.tape, hK₁.tape, o₀.2.2.1]
    · rw [frees_head, hK₂.head, hK₁.head, o₀.2.2.2]
  · refine hQ _ _ _ ?_ (by simpa using hq)
    have e : (((σ.setVar (t + 1401) (ℓ * ℓ)).setVar (t + 1402) 0).setVar (t + 1403) 0).var t =
        n := by
      simp [hn]
    rw [e]
    change _ ≤ 8000 * (n + es.length + 1) + c
    omega

end GraphLinear.KernelMachine
