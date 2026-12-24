import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.FPass
import GraphLinear.KernelMachine.Functional
import GraphLinear.Forest.Ranks
import GraphLinear.Routines.DenseRank

/-!
# The kernel procedure on the machine: the ranks of the decorations

The stage `decoRanks` gives the level ranks `1021` of the decoration forest and the ranks `1022`
of the decorated trees at the core vertices among the core vertices (`coreRank`, zero off the
core). Its program `decoRanksWith FR` is parametric in a routine `FR` that ranks a rooted forest
level by level (`ForestRankSpec`, the contract of `records lem::forest`):

1. a marks array of ones (`FPass.fill`) and `FR` on the decoration parents `1002`, into `1021`;
2. the keys `KEY[v] = 1021[v]` at the core vertices (core degree `1000[v] ≠ 0`) and `n`
   elsewhere (`FPass.sel`), their dense ranks (`denseRankProg`), and these ranks at the core
   vertices, zero elsewhere, into `1022` (`FPass.sel`).

The core vertices are roots of the decoration forest, so at depth `0` their level ranks order
them as their codes (`coreRank_eq_rankIn_levelRank`), and the keys `n` of the other vertices lie
above all level ranks (`coreRank_eq_rankBy`). The contract `decoRanksWith_spec` holds without
hypothesis on the graph, in at most `4100 (n + 1)` operations.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Structured Structured.Incidence Decomp HEGraph Kernel Routines

/-! ### Tables -/

/-- A table over `Fin n` is the table of its extension by zero. -/
private theorem ofFn_eq_tab {n : ℕ} (f : Fin n → ℕ) : List.ofFn f = tab n (ext0 f) := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.length_ofFn] at h₁
  simp [tab, ext0, h₁]

/-! ### The contract of the ranking of a rooted forest -/

/-- **The contract of a routine that ranks a rooted forest level by level**
(`records lem::forest`): with the variable base `t` and the array base `a`, the variable `nv`
holding the number `N` of vertices and the arrays `PAR`, `MK`, `RK` of the parents (`u + 1`
for the parent `u`, `0` at a root), the marks and the ranks, the array `RK` receives the level
ranks of `forestOf N par mark` in at most `4000 (N + 1)` operations, with the variables
`t, …, t + 79` and the scratch arrays `a, …, a + 59`. -/
def ForestRankSpec (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) : Prop :=
  ∀ {w t a nv PAR MK RK N : ℕ} {par mark : ℕ → ℕ} {σ : HState},
    (forestOf N par mark).Acyclic → (∀ v < N, mark v ≤ N) → ¬ win t 0 80 nv →
    σ.var nv = N → σ.arr PAR = tab N par → σ.arr MK = tab N mark →
    (σ.arr RK).length = N → (∀ B ∈ [PAR, MK, RK], ¬ (a ≤ B ∧ B < a + 60)) →
    RK ≠ PAR ∧ RK ≠ MK → (∀ i < 60, a + i ∉ σ.live) → σ.used + 256 * (N + 1) < 2 ^ w →
    4096 * (N + 1) < 2 ^ w →
    WP w (FR t a nv PAR MK RK) (fun c σ' => c ≤ 4000 * (N + 1) ∧
      σ'.arr RK = tab N (ext0 (forestOf N par mark).levelRank) ∧
      Keeps (win t 0 80) (fun B => B = RK ∨ a ≤ B ∧ B < a + 60) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ

/-! ### The ranks of the decorated trees at the core vertices -/

section Math

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The core vertices are roots of the decoration forest. -/
theorem depth_decoForest_of_mem_core {v : Fin n} (hv : v ∈ core G) :
    (decoForest G).depth v = 0 := by
  rw [Forest.RForest.depth_eq_zero_iff, ← Forest.RForest.mem_roots, decoForest_roots]
  exact mem_union_left _ hv

/-- **The ranks of the decorated trees among the core vertices are the ranks of their level
ranks**: the core vertices are roots, and at one depth the level ranks order the vertices as
their codes. -/
theorem coreRank_eq_rankIn_levelRank {v : Fin n} (hv : v ∈ core G) :
    coreRank G v = Rank.rankIn ((core G).image (decoForest G).levelRank)
      ((decoForest G).levelRank v) := by
  have h : ∀ x ∈ core G, ∀ y ∈ core G,
      (decoForest G).levelRank x < (decoForest G).levelRank y ↔ decoCode G x < decoCode G y :=
    fun x hx y hy => Forest.RForest.levelRank_lt_iff (decoForest_acyclic G)
      ((depth_decoForest_of_mem_core G hx).trans (depth_decoForest_of_mem_core G hy).symm)
  rw [coreRank]
  convert (Rank.rankIn_image_eq_of_lt_iff h hv).symm using 2
  ext
  simp

/-- The level ranks of the decoration forest are below `n`. -/
theorem levelRank_decoForest_lt (v : Fin n) : (decoForest G).levelRank v < n :=
  (Forest.RForest.levelRank_lt_card v).trans_le
    ((card_filter_le _ _).trans (by simp))

/-- The keys of the second ranking: the level rank at the core vertices, `n` elsewhere. -/
noncomputable def coreKey (v : ℕ) : ℕ :=
  if ext0 (coreDeg G) v = 0 then n else ext0 (decoForest G).levelRank v

theorem coreKey_lt (v : ℕ) : coreKey G v < n + 1 := by
  unfold coreKey
  split_ifs
  · omega
  · unfold ext0
    split_ifs with h
    · exact Nat.lt_succ_of_lt (levelRank_decoForest_lt G _)
    · omega

/-- **The dense ranks of the keys give the ranks of the decorated trees at the core
vertices.** -/
theorem coreRank_eq_rankBy (v : Fin n) :
    (if ext0 (coreDeg G) v = 0 then 0 else rankBy (coreKey G) (List.range n) v) =
      bit (v ∈ core G) * coreRank G v := by
  rw [ext0_val]
  by_cases hv : v ∈ core G
  · have hd : coreDeg G v ≠ 0 := by have := two_le_coreDeg G hv; omega
    simp only [hd, ↓reduceIte, bit, hv, one_mul]
    rw [coreRank_eq_rankIn_levelRank G hv, rankBy, Rank.rankIn, Rank.rankIn]
    have hk : coreKey G v = (decoForest G).levelRank v := by
      simp [coreKey, ext0_val, hd]
    rw [hk]
    congr 1
    ext x
    simp only [mem_filter, mem_image, List.mem_toFinset, List.mem_range]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
      have hcu : ext0 (coreDeg G) u ≠ 0 := by
        intro h0
        have := levelRank_decoForest_lt G v
        simp only [coreKey, h0, ↓reduceIte] at hlt
        omega
      have hu' : coreDeg G ⟨u, hu⟩ ≠ 0 := by simpa [ext0, hu] using hcu
      refine ⟨⟨⟨u, hu⟩, mem_core_of_coreDeg_ne_zero G hu', ?_⟩, hlt⟩
      simp [coreKey, ext0, hu, hu']
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
      have hu' : coreDeg G u ≠ 0 := by have := two_le_coreDeg G hu; omega
      refine ⟨⟨u.val, u.2, ?_⟩, ?_⟩ <;> simp [coreKey, ext0_val, hu', hlt]
  · simp [hv, bit, coreDeg_eq_zero G hv]

end Math

/-! ### The program -/

/-- The body of the stage `decoRanks`, inside the scopes of `1021` and `1022`: the marks `1160`
(ones) and the level ranks into `1021` by `FR` (scratch arrays `1100, …, 1159`); the keys
`1161`, their dense ranks `1162` (work arrays `1163, …, 1165`) and the ranks at the core
vertices into `1022`. Variables `t + 2000, …, t + 2143`. -/
def decoBody (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) (t a : ℕ) : Stmt :=
  .seq (.scope (a + 1160) t <| .seq (FPass.fill (t + 2000) t (t + 4) (a + 1160) (t + 4))
      (FR (t + 2010) (a + 1100) t (a + 1002) (a + 1160) (a + 1021))) <|
    .scope (a + 1161) t <|
      .seq (FPass.sel (t + 2100) t (t + 4) (a + 1000) (a + 1021) (a + 1161) t) <|
      .seq (.alu .add (t + 2110) t (t + 4)) <| .seq (.const (t + 2111) 0) <|
        denseRankProg (t + 2120) t (t + 2110) (a + 1161) (a + 1162) (a + 1163) (a + 1164)
          (a + 1165) (FPass.sel (t + 2140) t (t + 4) (a + 1000) (a + 1162) (a + 1022) (t + 2111))

/-- **The program of the stage `decoRanks`**, for a routine `FR` that ranks a rooted forest:
allocate `1021` and `1022` (`n` cells each), run the body and the continuation. -/
def decoRanksWith (FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt) (t a : ℕ) (k : Stmt) : Stmt :=
  .scope (a + 1021) t <| .scope (a + 1022) t <| .seq (decoBody FR t a) k

section Body

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt}
  {w t a : ℕ}

/-- The sets of the variables and of the arrays that the body may change. -/
abbrev decoArrs (a B : ℕ) : Prop := B = a + 1021 ∨ B = a + 1022 ∨ a + 1100 ≤ B ∧ B < a + 1300

set_option maxRecDepth 8192 in
/-- **The body of the stage `decoRanks`**: the level ranks in `1021`, the ranks of the keys at
the core vertices in `1022`, in at most `4100 (n + 1)` operations. -/
theorem decoBody_wp (hFR : ForestRankSpec FR) {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hcd : σ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (hpar : σ.arr (a + 1002) = tab n (ext0 (dpar G))) (h21 : (σ.arr (a + 1021)).length = n)
    (h22 : (σ.arr (a + 1022)).length = n) (hl : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live)
    (hcap : σ.used + 300 * (n + 1) < 2 ^ w) (hw : 4096 * (n + 1) < 2 ^ w) :
    WP w (decoBody FR t a) (fun c τ => c ≤ 4100 * (n + 1) ∧
      τ.arr (a + 1021) = tab n (ext0 (decoForest G).levelRank) ∧
      τ.arr (a + 1022) = tab n (fun v => if ext0 (coreDeg G) v = 0 then 0
        else rankBy (coreKey G) (List.range n) v) ∧
      Keeps (win t 2000 2300) (decoArrs a) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have l60 := hl 1160 (by omega) (by omega)
  have l61 := hl 1161 (by omega) (by omega)
  unfold decoBody
  rw [wp_seq, wp_scope, hn]
  refine ⟨l60, by omega, ?_⟩
  set σ₁ := σ.alloc (a + 1160) n with hσ₁
  have u₁ : σ₁.used = σ.used + n := HState.used_alloc _ l60 _
  rw [wp_seq]
  refine (FPass.fill_wp (N := n) (by simp [hσ₁, hn]) (by simp [hσ₁, h1]) (by simp [σ₁])
    (by omega) (by omega) (by omega) (by omega)).mono fun c₁ σ₂ ⟨hc₁, hMK, K₂, L₂, U₂⟩ => ?_
  have v₂ : ∀ x, x < t + 2000 → σ₂.var x = σ.var x := fun x hx => by
    rw [K₂.var x (by simp only [win]; omega)]; rfl
  have a₂ : ∀ B, B ≠ a + 1160 → σ₂.arr B = σ.arr B := fun B hB => by
    rw [K₂.arr B hB]; simp [hσ₁, hB]
  have hac : (forestOf n (ext0 (dpar G)) fun _ => 1).Acyclic := by
    rw [← decoForest_eq_forestOf]; exact decoForest_acyclic G
  refine (hFR (t := t + 2010) (a := a + 1100) (nv := t) (N := n) (par := ext0 (dpar G))
    (mark := fun _ => 1) hac (fun v hv => by omega) (by simp only [win]; omega)
    (by rw [v₂ t (by omega), hn]) (by rw [a₂ _ (by omega), hpar])
    (by rw [hMK, show σ₁.var (t + 4) = 1 by simp [hσ₁, h1]])
    (by rw [a₂ _ (by omega), h21])
    (fun B hB => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hB; omega)
    ⟨by omega, by omega⟩
    (fun i hi => by
      rw [L₂]; simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or]
      exact ⟨by omega, by simpa [Nat.add_assoc] using hl (1100 + i) (by omega) (by omega)⟩)
    (by rw [U₂, u₁]; omega) hw).mono fun c₂ σ₃ ⟨hc₂, hRK, K₃, L₃, U₃⟩ => ?_
  rw [← decoForest_eq_forestOf] at hRK
  set σ₄ := σ₃.free (a + 1160) with hσ₄
  have L₃' : σ₃.live = (a + 1160) :: σ.live := by rw [L₃, L₂]; rfl
  have hMK₃ : (σ₃.arr (a + 1160)).length = n := by
    rw [K₃.arr _ (by omega), hMK, length_tab]
  have u₄ : σ₄.used = σ.used := by
    have := HState.used_free σ₃ L₃' l60
    rw [hMK₃, U₃, U₂, u₁] at this; rw [hσ₄]; omega
  have L₄ : σ₄.live = σ.live := by simp [hσ₄, L₃']
  have v₄ : ∀ x, x < t + 2000 → σ₄.var x = σ.var x := fun x hx => by
    simp only [hσ₄, HState.free_var]
    rw [K₃.var x (by simp only [win]; omega), v₂ x hx]
  have a₄ : ∀ B, B < a + 1021 ∨ (a + 1021 < B ∧ B < a + 1100) ∨ a + 1300 ≤ B →
      σ₄.arr B = σ.arr B := fun B hB => by
    simp only [hσ₄, HState.free_arr, show B ≠ a + 1160 by omega, ↓reduceIte]
    rw [K₃.arr B (by omega), a₂ B (by omega)]
  rw [wp_scope, v₄ t (by omega), hn]
  refine ⟨by rw [L₄]; exact l61, by omega, ?_⟩
  set σ₅ := σ₄.alloc (a + 1161) n with hσ₅
  have u₅ : σ₅.used = σ.used + n := by rw [HState.used_alloc _ (by rw [L₄]; exact l61), u₄]
  rw [wp_seq]
  refine (FPass.sel_wp (N := n) (c := ext0 (coreDeg G)) (s := ext0 (decoForest G).levelRank)
    (by simp [hσ₅, v₄ t (by omega), hn]) (by simp [hσ₅, v₄ (t + 4) (by omega), h1])
    (by simp only [hσ₅, HState.alloc_arr, show a + 1000 ≠ a + 1161 by omega, ↓reduceIte];
        rw [a₄ _ (by omega), hcd])
    (by simp only [hσ₅, HState.alloc_arr, show a + 1021 ≠ a + 1161 by omega, ↓reduceIte,
          σ₄, HState.free_arr, show a + 1021 ≠ a + 1160 by omega]; exact hRK)
    (by simp [σ₅]) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).mono fun c₃ σ₆ ⟨hc₃, hKEY, K₆, L₆, U₆⟩ => ?_
  have v₆ : ∀ x, x < t + 2000 → σ₆.var x = σ.var x := fun x hx => by
    rw [K₆.var x (by simp only [win]; omega)]; exact v₄ x hx
  have hKEY' : σ₆.arr (a + 1161) = tab n (coreKey G) := by
    rw [hKEY]
    refine tab_congr fun i _ => ?_
    simp [coreKey, σ₅, v₄ t (by omega), hn]
  rw [wp_seq, wp_alu, v₆ t (by omega), v₆ (t + 4) (by omega), hn, h1]
  simp only [AluOp.eval]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  set σ₇ := (σ₆.setVar (t + 2110) (n + 1)).setVar (t + 2111) 0 with hσ₇
  have L₇ : σ₇.live = (a + 1161) :: σ.live := by simp [hσ₇, L₆, σ₅, L₄]
  have u₇ : σ₇.used = σ.used + n := by simp [hσ₇, U₆, u₅]
  have a₇ : ∀ B, B ≠ a + 1161 → B < a + 1021 ∨ (a + 1022 < B ∧ B < a + 1100) ∨
      a + 1300 ≤ B → σ₇.arr B = σ.arr B := fun B h₁ h₂ => by
    simp only [hσ₇, HState.setVar_arr]
    rw [K₆.arr B h₁]
    simp only [hσ₅, HState.alloc_arr, h₁, ↓reduceIte]
    exact a₄ B (by omega)
  refine denseRankProg_wp (m := n) (N := n) (K := n + 1) (key := coreKey G)
    (fun i hi => ⟨hi, coreKey_lt G i⟩) (by omega) (by omega) (by omega) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by rw [u₇]; omega)
    (fun A hA => by
      rw [L₇]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by simpa [Nat.add_assoc] using hl _ (by omega) (by omega)⟩)
    (by simp [hσ₇, v₆ t (by omega), hn]) (by simp [σ₇])
    (by simp only [hσ₇, HState.setVar_arr]; exact hKEY') fun τ hτ => ?_
  have vτ : ∀ x, x < t + 2120 → τ.var x = σ₇.var x := fun x hx =>
    hτ.keeps.var x (by unfold ScanVars; omega)
  have aτ : ∀ B, B ≠ a + 1162 → B ≠ a + 1163 → B ≠ a + 1164 → B ≠ a + 1165 →
      τ.arr B = σ₇.arr B := fun B h₁ h₂ h₃ h₄ => hτ.keeps.arr B (by omega)
  refine (FPass.sel_wp (N := n) (c := ext0 (coreDeg G))
    (s := fun i => rankBy (coreKey G) (List.range n) i)
    (by rw [vτ t (by omega)]; simp [hσ₇, v₆ t (by omega), hn])
    (by rw [vτ (t + 4) (by omega)]; simp [hσ₇, v₆ (t + 4) (by omega), h1])
    (by rw [aτ _ (by omega) (by omega) (by omega) (by omega), a₇ _ (by omega) (by omega), hcd])
    hτ.rk
    (by rw [aτ _ (by omega) (by omega) (by omega) (by omega)]
        simp only [hσ₇, HState.setVar_arr]
        rw [K₆.arr _ (by omega)]
        simp only [hσ₅, HState.alloc_arr, show a + 1022 ≠ a + 1161 by omega, ↓reduceIte, σ₄,
          HState.free_arr, show a + 1022 ≠ a + 1160 by omega]
        rw [K₃.arr _ (by omega), a₂ _ (by omega), h22])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono
    fun c₄ σ₈ ⟨hc₄, h22', K₈, L₈, U₈⟩ => ?_
  have hz : τ.var (t + 2111) = 0 := by rw [vτ _ (by omega)]; simp [σ₇]
  rw [hz] at h22'
  set ρ := (σ₈.free (a + 1162)).free (a + 1161) with hρ
  have L₈' : σ₈.live = (a + 1162) :: (a + 1161) :: σ.live := by rw [L₈, hτ.live, L₇]
  have k₃ : Keeps (win t 2000 2300) (decoArrs a) σ σ₃ :=
    (((Keeps.refl σ).alloc (Or.inr (Or.inr ⟨by omega, by omega⟩)) n).trans
      (K₂.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inr (Or.inr (by omega)))).trans
      (K₃.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => by omega)
  have k₆ : Keeps (win t 2000 2300) (decoArrs a) σ σ₆ :=
    ((k₃.free (Or.inr (Or.inr ⟨by omega, by omega⟩))).alloc
      (Or.inr (Or.inr ⟨by omega, by omega⟩)) n).trans
      (K₆.mono (fun x h => by simp only [win] at h ⊢; omega)
        fun B h => Or.inr (Or.inr (by omega)))
  have k₇ : Keeps (win t 2000 2300) (decoArrs a) σ σ₇ :=
    (k₆.setVar ⟨by omega, by omega⟩ _).setVar ⟨by omega, by omega⟩ _
  have k₈ : Keeps (win t 2000 2300) (decoArrs a) σ σ₈ :=
    (k₇.trans (hτ.keeps.mono (fun x h => by unfold ScanVars at h; simp only [win]; omega)
        fun B h => by omega)).trans
      (K₈.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inr (Or.inl h))
  have Kall : Keeps (win t 2000 2300) (decoArrs a) σ ρ :=
    (k₈.free (Or.inr (Or.inr ⟨by omega, by omega⟩))).free (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hRKlen : (σ₈.arr (a + 1162)).length = n := by
    rw [K₈.arr _ (by omega), hτ.rk, length_tab]
  have hKEYlen : ((σ₈.free (a + 1162)).arr (a + 1161)).length = n := by
    simp only [HState.free_arr, show a + 1161 ≠ a + 1162 by omega, ↓reduceIte]
    rw [K₈.arr _ (by omega), aτ _ (by omega) (by omega) (by omega) (by omega)]
    simp only [hσ₇, HState.setVar_arr]
    rw [hKEY, length_tab]
  have uρ : ρ.used = σ.used := by
    have e₁ := HState.used_free σ₈ L₈' (by
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by simpa [Nat.add_assoc] using hl 1162 (by omega) (by omega)⟩)
    have e₂ := HState.used_free (σ₈.free (a + 1162)) (A := a + 1161) (L := σ.live)
      (by simp [L₈']) l61
    rw [hRKlen, U₈, hτ.used, u₇] at e₁
    rw [hKEYlen] at e₂
    rw [hρ]
    omega
  refine ⟨by omega, ?_, ?_, Kall, by simp [hρ, L₈'], uρ⟩
  · simp only [hρ, HState.free_arr, show a + 1021 ≠ a + 1161 by omega,
      show a + 1021 ≠ a + 1162 by omega, ↓reduceIte]
    rw [K₈.arr _ (by omega), aτ _ (by omega) (by omega) (by omega) (by omega)]
    simp only [hσ₇, HState.setVar_arr]
    rw [K₆.arr _ (by omega)]
    simp only [hσ₅, HState.alloc_arr, show a + 1021 ≠ a + 1161 by omega, ↓reduceIte, σ₄,
      HState.free_arr, show a + 1021 ≠ a + 1160 by omega]
    exact hRK
  · simp only [hρ, HState.free_arr, show a + 1022 ≠ a + 1161 by omega,
      show a + 1022 ≠ a + 1162 by omega, ↓reduceIte]
    exact h22'

end Body

/-! ### The contract -/

set_option maxRecDepth 8192 in
/-- **The contract of the stage `decoRanks`** for the programs `R` whose program of the stage is
`decoRanksWith FR`, for a routine `FR` with the contract of the ranking of a rooted forest. It
holds without hypothesis on the graph. -/
theorem decoRanksWith_spec {FR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt} (hFR : ForestRankSpec FR)
    (R : Procs) (hR : R.decoRanks = decoRanksWith FR) :
    StageSpec (fun _ _ es _ _ t a => decoRanks es R t a) fun _ _ _ => True := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -, -⟩ := hp
  have hcd : σ.arr (a + 1000) = List.ofFn fun v => coreDeg G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [decoRanks, decoRanksShape])
  have hpar : σ.arr (a + 1002) = List.ofFn (dpar G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [decoRanks, decoRanksShape])
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (show 0 ∈ [0, 4] by decide)
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (show 4 ∈ [0, 4] by decide)
  have hsc : ∀ i, 1100 ≤ i → i < 1300 → i ∈ (decoRanks es R t a).scratch := fun i h₁ h₂ => by
    simp only [decoRanks, decoRanksShape, sc, List.mem_range'_1]
    omega
  have d21 : a + 1021 ∉ σ.live := hdead _ ⟨1021, Or.inr (by simp [decoRanks, decoRanksShape]), rfl⟩
  have d22 : a + 1022 ∉ σ.live := hdead _ ⟨1022, Or.inr (by simp [decoRanks, decoRanksShape]), rfl⟩
  have dsc : ∀ i, 1100 ≤ i → i < 1300 → a + i ∉ σ.live := fun i h₁ h₂ =>
    hdead _ ⟨i, Or.inl (hsc i h₁ h₂), rfl⟩
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  show WP w (R.decoRanks t a k) _ σ
  rw [hR, decoRanksWith, wp_scope, hn]
  refine ⟨d21, by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.alloc_var, hn, HState.alloc_live, List.mem_cons, not_or]
  refine ⟨⟨by omega, d22⟩, by rw [HState.used_alloc _ d21]; omega, ?_⟩
  set σ₂ := (σ.alloc (a + 1021) n).alloc (a + 1022) n with hσ₂
  have L₂ : σ₂.live = (a + 1022) :: (a + 1021) :: σ.live := rfl
  have u₂ : σ₂.used = σ.used + n + n := by
    rw [hσ₂, HState.used_alloc _ (by simp; omega), HState.used_alloc _ d21]
  have a₂ : ∀ B, B ≠ a + 1021 → B ≠ a + 1022 → σ₂.arr B = σ.arr B := fun B h₁ h₂ => by
    simp [hσ₂, h₁, h₂]
  rw [wp_seq]
  refine (decoBody_wp G hFR (FR := FR) (t := t) (a := a) (σ := σ₂) (by simp [hσ₂, hn])
    (by simp [hσ₂, h1]) (by rw [a₂ _ (by omega) (by omega), hcd, ofFn_eq_tab])
    (by rw [a₂ _ (by omega) (by omega), hpar, ofFn_eq_tab]) (by simp [hσ₂]) (by simp [hσ₂])
    (fun i h₁ h₂ => by
      rw [L₂]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, dsc i h₁ h₂⟩)
    (by rw [u₂]; omega) (by omega)).mono fun c τ ⟨hc, h21, h22, K, L, U'⟩ => ?_
  have h21' : τ.arr (a + 1021) = List.ofFn (decoForest G).levelRank := by
    rw [h21, ofFn_eq_tab]
  have h22' : τ.arr (a + 1022) = List.ofFn fun v => bit (v ∈ core G) * coreRank G v := by
    rw [h22, ofFn_eq_tab]
    refine tab_congr fun i hi => ?_
    rw [show ext0 (fun v => bit (v ∈ core G) * coreRank G v) i =
      bit (⟨i, hi⟩ ∈ core G) * coreRank G ⟨i, hi⟩ by simp [ext0, hi]]
    exact coreRank_eq_rankBy G ⟨i, hi⟩
  have hgive : Holds t a (FL G es ℓ loc) (VL G es ℓ U) (decoRanks es R t a).giveA
      (decoRanks es R t a).giveV τ := by
    refine ⟨fun p hp hi => ?_, fun p hp hx => by simp [decoRanks, decoRanksShape] at hx⟩
    have hq1 : is 1021 (List.ofFn (decoForest G).levelRank) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    have hq2 : is 1022 (List.ofFn fun v => bit (v ∈ core G) * coreRank G v) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    simp only [decoRanks, decoRanksShape, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq1 hi
      exact h21'
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq2 hi
      exact h22'
  have harrs : ∀ B, decoArrs a B → (decoRanks es R t a).arrs a B := by
    rintro B (rfl | rfl | ⟨h₁, h₂⟩)
    · exact ⟨1021, Or.inr (by simp [decoRanks, decoRanksShape]), rfl⟩
    · exact ⟨1022, Or.inr (by simp [decoRanks, decoRanksShape]), rfl⟩
    · exact ⟨B - a, Or.inl (hsc _ (by omega) (by omega)), by omega⟩
  refine (hk (fun h => h) τ ⟨hgive, K.inp, ?_⟩).mono fun c' τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, K.out, K.tape, K.head⟩
    · rw [K.var x hx]; rfl
    · rw [K.arr B fun h => hB (harrs B h)]
      exact a₂ B (fun h => hB (harrs B (Or.inl h))) fun h => hB (harrs B (Or.inr (Or.inl h)))
    · rw [L, L₂]; rfl
    · rw [U', u₂]; simp only [decoRanks]; ring
  · change c + c' + n + 1 + n + 1 ≤ 6000 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
