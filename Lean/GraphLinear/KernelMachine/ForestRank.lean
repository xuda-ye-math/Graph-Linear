import GraphLinear.KernelMachine.ForestRanks
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The ranking of a rooted forest on the word RAM

`forestRankP t a nv PAR MK RK` writes into `RK` the level ranks `RForest.levelRank` of the forest
`forestOf N par mark` of a table of parents `PAR` and a table of marks `MK` (`records lem::forest`),
with `N` in the variable `nv`:

1. the parent keys (`keyPass`) and their counting sort (`Routines.sortIdxProg`): the children of
   every vertex form a block of the sorted vertices;
2. the breadth-first order `ORD` and the depths `DV` (`rootPass`, `bfsPass`), and the number of
   vertices of each depth (`cntPass`);
3. the global dense ranks `GR` of the pairs (depth, mark) (`Routines.denseRank2Prog`);
4. the levels from the deepest up (`levelLoop`): every level is a contiguous block of the
   breadth-first order whose children form the next block, and its ranks are computed from the
   ranks of the next level (`levelBody`).

The variables are `t, …, t + 79` and the scratch arrays `a, …, a + 59`; the cost is at most
`4000 (N + 1)` (`forestRank_wp`). The marks are only bounded by `N`; the dense ranks of a level
use the global ranks of (depth, mark) shifted by their least value on the level, which stay below
the size of the level, so that the work of all levels is linear.
-/

namespace GraphLinear.KernelMachine

open Structured Routines ForestRank

variable {w : ℕ}

namespace ForestRank

variable {N : ℕ} {par mark : ℕ → ℕ}

/-- The loop over the levels, from the deepest up: `hi := N`, then the rounds `k < N`. -/
def levelLoop (t a nv RK : ℕ) : Stmt :=
  .seq (.alu .add (t + 20) nv t) <| .seq (.const (t + 21) 0) <|
    .seq (.alu .lt (t + 22) (t + 21) nv) <| .loop (t + 22) <|
      .seq (levelBody t a nv RK) <| .seq (.alu .add (t + 21) (t + 21) (t + 1))
        (.alu .lt (t + 22) (t + 21) nv)

theorem lst_eq_sum (e : ℕ) : lst N par e = ∑ d ∈ Finset.range e, (lv N par d).length := by
  induction e with
  | zero => simp [lst]
  | succ e ih => rw [lst_succ, ih, Finset.sum_range_succ]

/-- The sizes of the levels add up to `N`, and so do the sizes of the levels after the first,
at most. -/
theorem sum_lv_le (hac : (forestOf N par mark).Acyclic) :
    ∑ k ∈ Finset.range N, (lv N par (N - 1 - k)).length = N ∧
      ∑ k ∈ Finset.range N, (lv N par (N - k)).length ≤ N := by
  have hN : lst N par N = N := by rw [lst_N, length_bfs hac]
  have h1 : ∑ k ∈ Finset.range N, (lv N par (N - 1 - k)).length = N := by
    rw [Finset.sum_range_reflect (fun d => (lv N par d).length) N, ← lst_eq_sum, hN]
  refine ⟨h1, ?_⟩
  have e : ∑ k ∈ Finset.range N, (lv N par (N - k)).length =
      ∑ k ∈ Finset.range N, (lv N par (N - 1 - k + 1)).length :=
    Finset.sum_congr rfl fun k hk => by
      rw [show N - 1 - k + 1 = N - k by have := Finset.mem_range.1 hk; omega]
  rw [e, Finset.sum_range_reflect (fun d => (lv N par (d + 1)).length) N]
  have h2 := lst_eq_sum (N := N) (par := par) (N + 1)
  rw [Finset.sum_range_succ', lst_succ, hN, lv_eq_nil hac, List.length_nil] at h2
  omega

/-- **The loop over the levels** gives every vertex its level rank, in at most `1040 N + 4`
operations. -/
theorem levelLoop_wp {t a nv RK : ℕ} {σ : HState} (hac : (forestOf N par mark).Acyclic)
    (hnv : nv < t ∨ t + 80 ≤ nv) (h0 : σ.var t = 0) (h1 : σ.var (t + 1) = 1)
    (hN : σ.var nv = N) (hC : σ.arr (a + 2) = tab (N + 1) (ends N par))
    (hQ : σ.arr (a + 4) = tab N (fun j => (bfs N par).getD j 0))
    (hCNT : σ.arr (a + 6) =
      tab N (fun e => ((List.range N).filter fun v => dep N par mark v = e).length))
    (hG : σ.arr (a + 7) = tab N (gr N par mark)) (hRK : (σ.arr RK).length = N)
    (hRa : RK < a ∨ a + 60 ≤ RK) (hl : ∀ i, 13 ≤ i → i < 46 → a + i ∉ σ.live)
    (hcap : σ.used + 128 * (N + 1) < 2 ^ w) (hw : N + 2 < 2 ^ w) :
    WP w (levelLoop t a nv RK) (fun c τ => c ≤ 1040 * N + 4 ∧
      τ.arr RK = tab N (ext0 (forestOf N par mark).levelRank) ∧
      Keeps (win t 20 80) (fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set R0 : ℕ → ℕ := fun v => (σ.arr RK)[v]?.getD 0 with hR0
  have hlstN : lst N par N = N := by rw [lst_N, length_bfs hac]
  obtain ⟨s₁, s₂⟩ := sum_lv_le hac
  wp_simp [levelLoop, hN, h0]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_le (c := t + 22) N (fun k ρ => ρ.var (t + 21) = k ∧
      ρ.var (t + 22) = (if k < N then 1 else 0) ∧ ρ.var (t + 20) = lst N par (N - k) ∧
      ρ.arr RK = tab N (fun v => if N - k ≤ dep N par mark v
        then ext0 (forestOf N par mark).levelRank v else R0 v) ∧
      Keeps (win t 20 80) (fun B => B = RK ∨ a + 13 ≤ B ∧ B < a + 46) σ ρ ∧
      ρ.live = σ.live ∧ ρ.used = σ.used)
    (fun k => 310 * (lv N par (N - 1 - k)).length + 400 * (lv N par (N - k)).length + 322)
    ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, hf, -⟩
    rw [hf]
    by_cases h : k < N <;> simp [h] <;> omega
  · rintro k ρ hk ⟨hkv, -, hhi, hRKρ, K, hL, hU⟩
    have hvar : ∀ x, ¬ win t 20 80 x → ρ.var x = σ.var x := K.var
    have harr : ∀ B, ¬ (B = RK ∨ a + 13 ≤ B ∧ B < a + 46) → ρ.arr B = σ.arr B := K.arr
    rw [wp_seq]
    refine (levelBody_wp (R0 := R0) hac hk hnv
      (by rw [hvar _ (by simp only [win]; omega), h0])
      (by rw [hvar _ (by simp only [win]; omega), h1])
      (by rw [hvar _ (by simp only [win]; omega), hN]) hkv hhi
      (by rw [harr _ (by omega), hC]) (by rw [harr _ (by omega), hQ])
      (by rw [harr _ (by omega), hCNT]) (by rw [harr _ (by omega), hG]) hRKρ hRa
      (by rw [hL]; exact hl) (by rw [hU]; exact hcap) hw).mono
      fun c ρ' ⟨hc, hRK', h20, K', hL', hU'⟩ => ?_
    have h1' : ρ'.var (t + 1) = 1 := by
      rw [K'.var _ (by simp only [win]; omega), hvar _ (by simp only [win]; omega), h1]
    have hN' : ρ'.var nv = N := by
      rw [K'.var _ (by simp only [win]; omega), hvar _ (by simp only [win]; omega), hN]
    have h21 : ρ'.var (t + 21) = k := by
      rw [K'.var _ (by simp only [win]; omega), hkv]
    have hnv21 : nv ≠ t + 21 := by omega
    have e : N - (k + 1) = N - 1 - k := by omega
    wp_simp [h1', hN', h21, hnv21]
    refine ⟨by omega, by split_ifs <;> omega, by omega, by rw [e, h20], by rw [e, hRK'],
      ?_, by rw [hL', hL], by rw [hU', hU]⟩
    exact ((K.trans (K'.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => h)).setVar
      (show win t 20 80 (t + 21) by simp only [win]; omega) _).setVar
      (show win t 20 80 (t + 22) by simp only [win]; omega) _
  · rintro c ρ hc ⟨-, -, -, hRKρ, K, hL, hU⟩
    refine ⟨?_, ?_, K, hL, hU⟩
    · have e : ∑ k ∈ Finset.range N, (310 * (lv N par (N - 1 - k)).length +
          400 * (lv N par (N - k)).length + 322 + 1) =
          310 * ∑ k ∈ Finset.range N, (lv N par (N - 1 - k)).length +
          400 * ∑ k ∈ Finset.range N, (lv N par (N - k)).length + 323 * N := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        simp
        ring
      omega
    · rw [hRKρ]
      exact tab_congr fun v hv => by simp
  · refine ⟨by simp, by simp [show nv ≠ t + 21 by omega], by simp [hlstN], ?_,
      (((Keeps.refl σ).setVar (show win t 20 80 (t + 20) by simp only [win]; omega) _).setVar
        (show win t 20 80 (t + 21) by simp only [win]; omega) _).setVar
        (show win t 20 80 (t + 22) by simp only [win]; omega) _, by simp, by simp⟩
    simp only [HState.setVar_arr, Nat.sub_zero]
    rw [eq_tab hRK]
    refine tab_congr fun v hv => ?_
    have := dep_lt hac hv
    simp [show ¬ N ≤ dep N par mark v by omega, hR0]

end ForestRank

/-- The program that ranks the vertices of a rooted forest level by level
(`records lem::forest`). The variable `nv` holds the number of vertices; `PAR`, `MK`, `RK` are
the arrays of the parents, the marks and the ranks. -/
def forestRankP (t a nv PAR MK RK : ℕ) : Stmt :=
  .seq (.const t 0) <| .seq (.const (t + 1) 1) <| .seq (.alu .add (t + 2) nv (t + 1)) <|
    .scope a nv <| .seq (keyPass t a nv PAR) <|
    sortIdxProg (t + 60) nv (t + 2) a (a + 1) (a + 2) (a + 3) <|
    .scope (a + 4) nv <| .scope (a + 5) nv <| .seq (rootPass t a) <| .seq (bfsPass t a nv) <|
    .scope (a + 6) nv <| .seq (cntPass t a nv) <|
    denseRank2Prog (t + 60) nv nv (t + 2) (a + 5) MK (a + 7) (a + 8) (a + 9) (a + 10) (a + 11)
      (a + 12) (levelLoop t a nv RK)

/-- The ranking of a rooted forest without the count of the used cells: the ranks, the cost, the
frame and the live arrays. -/
theorem forestRank_core {w t a nv PAR MK RK N : ℕ} {par mark : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic) (hmk : ∀ v < N, mark v ≤ N)
    (hnv : ¬ win t 0 80 nv) (hN : σ.var nv = N) (hP : σ.arr PAR = tab N par)
    (hM : σ.arr MK = tab N mark) (hR : (σ.arr RK).length = N)
    (hd : ∀ B ∈ [PAR, MK, RK], ¬ (a ≤ B ∧ B < a + 60)) (hRK : RK ≠ PAR ∧ RK ≠ MK)
    (hl : ∀ i < 60, a + i ∉ σ.live) (hcap : σ.used + 256 * (N + 1) < 2 ^ w)
    (hw : 4096 * (N + 1) < 2 ^ w) :
    WP w (forestRankP t a nv PAR MK RK) (fun c τ => c ≤ 4000 * (N + 1) ∧
      τ.arr RK = tab N (ext0 (forestOf N par mark).levelRank) ∧
      Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ τ ∧
      τ.live = σ.live) σ := by
  have hnv' : nv < t ∨ t + 80 ≤ nv := by simp only [win] at hnv; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
  obtain ⟨hdP, hdM, hdR⟩ := hd
  have hl' : ∀ B, a ≤ B → B < a + 60 → B ∉ σ.live := fun B h₁ h₂ => by
    have := hl (B - a) (by omega)
    rwa [show a + (B - a) = B by omega] at this
  have hw2 : N + 2 < 2 ^ w := by omega
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n2 : nv ≠ t + 2 := by omega
  have nl : ∀ {B : ℕ} (L : List ℕ), a ≤ B → B < a + 60 → B ∉ L → B ∉ L ++ σ.live :=
    fun L h₁ h₂ h₃ h => (List.mem_append.1 h).elim h₃ (hl' _ h₁ h₂)
  have hsl : (sortIdx (pk N par) (N + 1) N).length = N := length_sortIdx fun i _ => pk_lt N par i
  wp_simp [forestRankP, hN, n0, n1, n2]
  refine ⟨by omega, by omega, hl' a le_rfl (by omega), by omega, ?_⟩
  set σ₀ := ((σ.setVar t 0).setVar (t + 1) 1).setVar (t + 2) (N + 1) with hσ₀
  have K₀ : Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ σ₀ :=
    (((Keeps.refl σ).setVar (by simp only [win]; omega) _).setVar (by simp only [win]; omega)
      _).setVar (by simp only [win]; omega) _
  have L₀ : σ₀.live = σ.live := rfl
  have U₀ : σ₀.used = σ.used := by simp [hσ₀]
  set σ₁ := σ₀.alloc a N with hσ₁
  have L₁ : σ₁.live = [a] ++ σ.live := rfl
  have U₁ : σ₁.used = σ.used + N := by
    rw [hσ₁, HState.used_alloc _ (by rw [L₀]; exact hl' a le_rfl (by omega)), U₀]
  have KK₁ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₁ :=
    (Keeps.refl σ₀).alloc ⟨le_rfl, by omega⟩ N
  -- the parent keys
  refine (keyPass_wp (N := N) (par := par) (by omega) (by omega) (by simp [hσ₁, hσ₀])
    (by simp [hσ₁, hσ₀]) (by simp [hσ₁, hσ₀]) (by simp [hσ₁, hσ₀, hN, n0, n1, n2])
    (by simp [hσ₁, hσ₀, show PAR ≠ a by omega, hP]) (by simp [hσ₁]) hw2).mono
    fun c₁ σ₂ ⟨hc₁, hKEY, K₂, L₂, U₂⟩ => ?_
  have KK₂ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₂ :=
    KK₁.trans (K₂.mono (fun x h => by simp only [win] at h; omega) fun B h => by omega)
  have v₂ : ∀ x, (x < t + 3 ∨ x = nv) → σ₂.var x = σ₀.var x := fun x hx =>
    KK₂.var x (by omega)
  -- the counting sort by parent keys
  refine sortIdxProg_wp (m := N) (N := N) (K := N + 1) (key := pk N par)
    (fun i hi => ⟨hi, pk_lt N par i⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by rw [U₂, U₁]; omega)
    (by rw [L₂, L₁]; exact nl [a] (by omega) (by omega) (by simp))
    (by rw [L₂, L₁]; exact nl [a] (by omega) (by omega) (by simp))
    (by rw [L₂, L₁]; exact nl [a] (by omega) (by omega) (by simp))
    (by rw [v₂ nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by rw [v₂ (t + 2) (by omega)]; simp [hσ₀]) hKEY fun τ₃ hτ₃ => ?_
  have KK₃ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ τ₃ :=
    KK₂.trans (hτ₃.keeps.mono (fun x h => by unfold Scratch at h; omega) fun B h => by omega)
  have N₃ : τ₃.var nv = N := by
    rw [KK₃.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2]
  have L₃ : τ₃.live = [a + 2, a + 3, a + 1, a] ++ σ.live := by rw [hτ₃.live, L₂, L₁]; rfl
  have U₃ : τ₃.used = σ.used + N + 2 * N + (N + 1) := by rw [hτ₃.used, U₂, U₁]
  -- the queue and the depths
  have f₄ : a + 4 ∉ τ₃.live := by rw [L₃]; exact nl _ (by omega) (by omega) (by simp)
  rw [wp_scope, N₃]
  refine ⟨f₄, by rw [U₃]; omega, ?_⟩
  have f₅ : a + 5 ∉ (τ₃.alloc (a + 4) N).live := by
    rw [HState.alloc_live, L₃]; exact nl ((a + 4) :: _) (by omega) (by omega) (by simp)
  rw [wp_scope, HState.alloc_var, N₃]
  refine ⟨f₅, by rw [HState.used_alloc _ f₄, U₃]; omega, ?_⟩
  set σ₄ := (τ₃.alloc (a + 4) N).alloc (a + 5) N with hσ₄
  have L₄ : σ₄.live = [a + 5, a + 4, a + 2, a + 3, a + 1, a] ++ σ.live := by
    rw [hσ₄, HState.alloc_live, HState.alloc_live, L₃]; rfl
  have U₄ : σ₄.used = σ.used + 6 * N + 1 := by
    rw [hσ₄, HState.used_alloc _ f₅, HState.used_alloc _ f₄, U₃]
    omega
  have KK₄ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₄ :=
    (KK₃.alloc (B := a + 4) ⟨by omega, by omega⟩ N).alloc (B := a + 5) ⟨by omega, by omega⟩ N
  have hrN : (blk N par 0).length ≤ N := by
    unfold blk; exact (List.length_filter_le _ _).trans (by simp)
  rw [wp_seq]
  refine (rootPass_wp (N := N) (r := (blk N par 0).length) (cc := ends N par)
    (out := fun j => (sortIdx (pk N par) (N + 1) N)[j]?.getD 0)
    (by rw [KK₄.var t (by omega)]; simp [hσ₀]) (by rw [KK₄.var (t + 1) (by omega)]; simp [hσ₀])
    (by simp [hσ₄, hτ₃.ends]; rfl) (by rw [ends_eq]; simp) hrN
    (by simp [hσ₄, hτ₃.out]; exact eq_tab hsl) (by simp [hσ₄, replicate_eq_tab])
    (by omega)).mono fun c₄ σ₅ ⟨hc₄, hQ₅, h7₅, K₅, L₅, U₅⟩ => ?_
  have KK₅ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₅ :=
    KK₄.trans (K₅.mono (fun x h => by simp only [win] at h; omega) fun B h => by omega)
  rw [wp_seq]
  refine (bfsPass_wp (N := N) (par := par) (mark := mark) hac (by omega)
    (by rw [KK₅.var (t + 1) (by omega)]; simp [hσ₀])
    (by rw [KK₅.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by rw [K₅.arr _ (by omega)]; simp [hσ₄, hτ₃.ends]; rfl)
    (by rw [K₅.arr _ (by omega)]; simp [hσ₄, hτ₃.out])
    (by
      rw [hQ₅]
      refine tab_congr fun j hj => ?_
      rw [ordF, tl_zero]
      split_ifs with h
      · rw [getD_out_root h, getD_bfs_root hac h]
      · rfl)
    (by rw [K₅.arr _ (by omega), dvF_tl_zero hac]; simp [hσ₄, replicate_eq_tab])
    (by rw [h7₅, tl_zero]) hw2).mono fun c₅ σ₆ ⟨hc₅, hQ₆, hD₆, K₆, L₆, U₆⟩ => ?_
  have KK₆ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₆ :=
    KK₅.trans (K₆.mono (fun x h => by simp only [win] at h; omega) fun B h => by omega)
  have N₆ : σ₆.var nv = N := by rw [KK₆.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2]
  -- the sizes of the levels
  have f₆ : a + 6 ∉ σ₆.live := by rw [L₆, L₅, L₄]; exact nl _ (by omega) (by omega) (by simp)
  have u₆ : σ₆.used = σ.used + 6 * N + 1 := by rw [U₆, U₅, U₄]
  rw [wp_scope, N₆]
  refine ⟨f₆, by omega, ?_⟩
  set σ₇ := σ₆.alloc (a + 6) N with hσ₇
  have L₇ : σ₇.live = [a + 6, a + 5, a + 4, a + 2, a + 3, a + 1, a] ++ σ.live := by
    rw [hσ₇, HState.alloc_live, L₆, L₅, L₄]; rfl
  have U₇ : σ₇.used = σ.used + 7 * N + 1 := by rw [hσ₇, HState.used_alloc _ f₆, u₆]; omega
  have KK₇ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₇ :=
    KK₆.alloc (B := a + 6) ⟨by omega, by omega⟩ N
  rw [wp_seq]
  refine (cntPass_wp (N := N) (dv := dep N par mark) (by omega)
    (by rw [KK₇.var (t + 1) (by omega)]; simp [hσ₀])
    (by rw [KK₇.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by simp [hσ₇, hD₆]) (fun v hv => dep_lt hac hv) (by simp [hσ₇, replicate_eq_tab])
    (by omega)).mono fun c₆ σ₈ ⟨hc₆, hCNT₈, K₈, L₈, U₈⟩ => ?_
  have KK₈ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ σ₈ :=
    KK₇.trans (K₈.mono (fun x h => by simp only [win] at h; omega) fun B h => by omega)
  -- the global ranks of (depth, mark)
  refine denseRank2Prog_wp (m := N) (N := N) (K₁ := N) (K₂ := N + 1) (k₁ := dep N par mark)
    (k₂ := mark) (fun i hi => ⟨hi, dep_lt hac hi, by have := hmk i hi; omega⟩) (by omega)
    (by omega) (by omega) (by omega) (by simp) (by simp) (by simp; omega)
    (by rw [U₈, U₇]; omega)
    (fun A hA => by
      rw [L₈, L₇]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact nl _ (by omega) (by omega) (by simp))
    (by rw [KK₈.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by rw [KK₈.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by rw [KK₈.var (t + 2) (by omega)]; simp [hσ₀])
    (by rw [K₈.arr _ (by omega)]; simp [hσ₇, hD₆])
    (by rw [KK₈.arr MK (by omega)]; simp [hσ₀, hM]) fun τ₉ hτ₉ => ?_
  have KK₉ : Keeps (fun x => t + 3 ≤ x ∧ x < t + 80) (fun B => a ≤ B ∧ B < a + 60) σ₀ τ₉ :=
    KK₈.trans (hτ₉.keeps.mono (fun x h => by unfold ScanVars at h; omega) fun B h => by omega)
  have L₉ : τ₉.live = [a + 7, a + 6, a + 5, a + 4, a + 2, a + 3, a + 1, a] ++ σ.live := by
    rw [hτ₉.live, L₈, L₇]; rfl
  have U₉ : τ₉.used = σ.used + 8 * N + 1 := by rw [hτ₉.used, U₈, U₇]; omega
  have ar₉ : ∀ B, B = a + 2 ∨ B = a + 4 ∨ B = a + 6 → τ₉.arr B = σ₈.arr B := fun B hB =>
    hτ₉.keeps.arr B (by omega)
  -- the levels
  refine (levelLoop_wp (N := N) (par := par) (mark := mark) hac hnv'
    (by rw [KK₉.var t (by omega)]; simp [hσ₀]) (by rw [KK₉.var (t + 1) (by omega)]; simp [hσ₀])
    (by rw [KK₉.var nv (by omega)]; simp [hσ₀, hN, n0, n1, n2])
    (by rw [ar₉ _ (by omega), K₈.arr _ (by omega)]; simp [hσ₇]
        rw [K₆.arr _ (by omega), K₅.arr _ (by omega)]; simp [hσ₄, hτ₃.ends]; rfl)
    (by rw [ar₉ _ (by omega), K₈.arr _ (by omega)]; simp [hσ₇, hQ₆])
    (by rw [ar₉ _ (by omega), hCNT₈])
    (by rw [hτ₉.rk]; rfl)
    (by rw [KK₉.arr RK (by omega)]; simpa [hσ₀] using hR) (by omega)
    (fun i h₁ h₂ => by rw [L₉]; exact nl _ (by omega) (by omega) (by simp; omega))
    (by rw [U₉]; omega) hw2).mono fun c₇ ρ ⟨hc₇, hRKρ, Kρ, Lρ, Uρ⟩ => ?_
  -- the release of the arrays
  have Kin : Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ ρ :=
    (K₀.trans (KK₉.mono (fun x h => by simp only [win]; omega) fun B h => Or.inr h)).trans
      (Kρ.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)
  have hA : ∀ i < 60, (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) (a + i) :=
    fun i hi => Or.inr ⟨by omega, by omega⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp [show RK ≠ a by omega, show RK ≠ a + 1 by omega, show RK ≠ a + 2 by omega,
      show RK ≠ a + 3 by omega, show RK ≠ a + 4 by omega, show RK ≠ a + 5 by omega,
      show RK ≠ a + 6 by omega, show RK ≠ a + 7 by omega, hRKρ]
  · have k := (Kin.free (B := a + 7) (hA 7 (by omega))).free (B := a + 6) (hA 6 (by omega))
    have k := (k.free (B := a + 5) (hA 5 (by omega))).free (B := a + 4) (hA 4 (by omega))
    have k := (k.free (B := a + 2) (hA 2 (by omega))).free (B := a + 3) (hA 3 (by omega))
    exact (k.free (B := a + 1) (hA 1 (by omega))).free (B := a) (Or.inr ⟨le_rfl, by omega⟩)
  · simp [Lρ, L₉]

/-- **The contract of the ranking of a rooted forest**: the array `RK` receives the level
ranks `RForest.levelRank` of the forest of the tables, in at most `4000 (N + 1)` operations,
with the variables `t, …, t + 79` and the scratch arrays `a, …, a + 59`. -/
theorem forestRank_wp {w t a nv PAR MK RK N : ℕ} {par mark : ℕ → ℕ} {σ : HState}
    (hac : (forestOf N par mark).Acyclic) (hmk : ∀ v < N, mark v ≤ N)
    (hnv : ¬ win t 0 80 nv) (hN : σ.var nv = N) (hP : σ.arr PAR = tab N par)
    (hM : σ.arr MK = tab N mark) (hR : (σ.arr RK).length = N)
    (hd : ∀ B ∈ [PAR, MK, RK], ¬ (a ≤ B ∧ B < a + 60)) (hRK : RK ≠ PAR ∧ RK ≠ MK)
    (hl : ∀ i < 60, a + i ∉ σ.live) (hcap : σ.used + 256 * (N + 1) < 2 ^ w)
    (hw : 4096 * (N + 1) < 2 ^ w) :
    WP w (forestRankP t a nv PAR MK RK) (fun c σ' => c ≤ 4000 * (N + 1) ∧
      σ'.arr RK = tab N (ext0 (forestOf N par mark).levelRank) ∧
      Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ :=
  (forestRank_core hac hmk hnv hN hP hM hR hd hRK hl hcap hw).mono fun _ τ ⟨hc, hRK', K, hL⟩ =>
    ⟨hc, hRK', K, hL, by
      simp only [HState.used, hL]
      refine usedOf_congr fun B hB => ?_
      by_cases hBR : B = RK
      · subst hBR
        rw [hRK', length_tab, hR]
      · refine congrArg List.length (K.arr B fun h => h.elim hBR fun h' => ?_)
        have := hl (B - a) (by omega)
        rw [show a + (B - a) = B by omega] at this
        exact this hB⟩

end GraphLinear.KernelMachine
