import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.TreeTravData
import GraphLinear.Routines.Radix

/-!
# The stage `treeTrav`: the traversals of the decorated trees

The program `treeTravP t a k`:

1. counts the vertices in the core or with a parent (`coreCountPass`), which is the total
   length `T` of the traversals (`countOf_eq`);
2. allocates `OFF = a + 1032` (`n + 1` cells) and `TR = a + 1033` (`T` cells);
3. sorts the vertices by level rank (array `1021`) and then stably by parent number (array
   `1002`) with `Routines.radix2Prog` (variables `t + 2730, …, t + 2735`, arrays
   `a + 1100, …, a + 1104`), so that the children of every vertex form a block in the order of
   the traversal (`blocks_trKs`);
4. with a stack `a + 1105`, writes the traversal of the tree at every core vertex (array `1000`)
   into `TR` and the offsets into `OFF` (`TreeTrav.walk_wp`), releases its scratch arrays and
   runs `k`.

`treeTrav_spec` is the contract of the stage, with the cost `71 n + 25 T + 52 ≤ 600 (n + m + 1)`.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines
open TreeTrav

variable {w : ℕ}

/-- The work of the stage inside the scopes of `OFF` and `TR`: the radix sort of the vertices,
then the walk with the stack `a + 1105`. -/
def treeTravBody (t a : ℕ) : Stmt :=
  radix2Prog (t + 2730) t (t + 2726) t (a + 1002) (a + 1021) (a + 1100) (a + 1101) (a + 1102)
    (a + 1103) (a + 1104) (.scope (a + 1105) t (walk t a))

/-- The program of the stage `treeTrav`. -/
def treeTravP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (coreCountPass t a) <| .seq (.alu .add (t + 2726) t (t + 4)) <|
  .scope (a + 1032) (t + 2726) <| .scope (a + 1033) (t + 2720) <| .seq (treeTravBody t a) k

/-! ### What the body may touch -/

theorem treeTravBody_assigns {t a x : ℕ} (h : (treeTravBody t a).Assigns x) :
    t + 2730 ≤ x ∧ x < t + 2760 := by
  simp only [treeTravBody, walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Assigns, or_false, false_or] at h
  omega

theorem treeTravBody_writes {t a B : ℕ} (h : (treeTravBody t a).Writes B) :
    B = a + 1032 ∨ B = a + 1033 ∨ a + 1100 ≤ B ∧ B < a + 1106 := by
  simp only [treeTravBody, walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Writes, or_false, false_or] at h
  omega

theorem treeTravBody_pushes {t a B : ℕ} : ¬ (treeTravBody t a).Pushes B := by
  simp [treeTravBody, walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Pushes]

theorem treeTravBody_quiet {t a : ℕ} : ¬ (treeTravBody t a).Reads ∧
    ¬ (treeTravBody t a).Prints ∧ ¬ (treeTravBody t a).Moves := by
  simp [treeTravBody, walk, mainRound, dfs, popRound, pushLoop, pushRound, forLoop,
    radix2Prog, sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Reads, Stmt.Prints, Stmt.Moves]

/-! ### The body -/

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- **The body of the stage**: `TR` receives the traversals of the decorated trees and `OFF`
their offsets, in at most `62 n + 24 T + 44` operations. -/
theorem treeTravBody_wp {t a : ℕ} {σ : HState} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hK : σ.var (t + 2726) = n + 1) (hCD : σ.arr (a + 1000) = List.ofFn fun v => coreDeg G v)
    (hDP : σ.arr (a + 1002) = List.ofFn (dpar G))
    (hLR : σ.arr (a + 1021) = List.ofFn (decoForest G).levelRank)
    (hTR : σ.arr (a + 1033) = List.replicate (trs G).flatten.length 0)
    (hOFF : (σ.arr (a + 1032)).length = n + 1)
    (hl : ∀ i, 1100 ≤ i → i < 1106 → a + i ∉ σ.live)
    (hcap : σ.used + 6 * n + 1 < 2 ^ w) (hw : 4 * n + 4 < 2 ^ w) :
    WP w (treeTravBody t a) (fun c τ => c ≤ 62 * n + 24 * (trs G).flatten.length + 44 ∧
      τ.arr (a + 1033) = (trs G).flatten ∧ τ.arr (a + 1032) = tab (n + 1) (offs (trs G))) σ := by
  set T := (trs G).flatten.length with hT
  have hTn : T ≤ n := by
    rw [hT, ← countOf_eq]
    exact countOf_le _ _ _
  have l0 := hl 1100 (by norm_num) (by norm_num)
  have l1 := hl 1101 (by norm_num) (by norm_num)
  have l2 := hl 1102 (by norm_num) (by norm_num)
  have l3 := hl 1103 (by norm_num) (by norm_num)
  have l4 := hl 1104 (by norm_num) (by norm_num)
  have l5 := hl 1105 (by norm_num) (by norm_num)
  unfold treeTravBody
  refine radix2Prog_wp (m := n) (N := n) (K₁ := n + 1) (K₂ := n) (k₁ := ext0 (dpar G))
    (k₂ := ext0 (decoForest G).levelRank)
    (fun i hi => ⟨hi, dpar_lt G i, levelRank_lt G hi⟩) (by omega) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (by simp) (by simp) (by simp) (by omega)
    (by simp [l0, l1, l2, l3, l4]) hn hK hn (by rw [hDP, ofFn_eq_tab])
    (by rw [hLR, ofFn_eq_tab]) fun τ hτ => ?_
  have nS : ∀ x, x < t + 2730 → ¬ Scratch (t + 2730) x := fun x hx h => by
    unfold Scratch at h; omega
  have nA : ∀ B, B ≠ a + 1100 → B ≠ a + 1101 → B ≠ a + 1102 → B ≠ a + 1103 → B ≠ a + 1104 →
      ¬ (B = a + 1100 ∨ B = a + 1101 ∨ B = a + 1102 ∨ B = a + 1103 ∨ B = a + 1104) := by
    intro B h0 h1 h2 h3 h4 h
    rcases h with h | h | h | h | h <;> contradiction
  have tn : τ.var t = n := by rw [hτ.keeps.var _ (nS _ (by omega)), hn]
  have t1 : τ.var (t + 4) = 1 := by rw [hτ.keeps.var _ (nS _ (by omega)), h1]
  have tCD : τ.arr (a + 1000) = tab n (ext0 fun v => coreDeg G v) := by
    rw [hτ.keeps.arr _ (nA _ (by omega) (by omega) (by omega) (by omega) (by omega)), hCD,
      ofFn_eq_tab]
  have tTR : τ.arr (a + 1033) = List.replicate T 0 := by
    rw [hτ.keeps.arr _ (nA _ (by omega) (by omega) (by omega) (by omega) (by omega)), hTR]
  have tOFF : (τ.arr (a + 1032)).length = n + 1 := by
    rw [hτ.keeps.arr _ (nA _ (by omega) (by omega) (by omega) (by omega) (by omega)), hOFF]
  have hOl : (τ.arr (a + 1104)).length = n := by
    rw [hτ.out₂, length_csort fun x _ => dpar_lt G x,
      length_sortIdx fun i hi => levelRank_lt G hi]
  rw [wp_scope]
  refine ⟨by rw [hτ.live]; simp [l5], by rw [hτ.used, tn]; omega, ?_⟩
  refine (walk_wp (N := n) (T := T) (Tr := trTr G) (ks := trKs G)
    (cf := ext0 fun v => coreDeg G v) (fun u hu => trTr_eq G hu) (fun u hu x hx => trKs_lt G hu hx)
    (fun v _ => length_trTr_le G v) (by simpa [hτ.ends₂, hτ.out₂] using blocks_trKs G)
    (by simp [hOl]) (by simp [tn]) (by simp [t1]) (by simpa using tCD)
    (by rw [fam_eq_trs]) (by simpa using tTR) (by simpa using tOFF) (by simp [tn])
    (by omega)).mono fun c ρ ⟨hc, hTRρ, hOFρ⟩ => ?_
  rw [fam_eq_trs] at hTRρ hOFρ
  simp only [HState.free_arr]
  simp only [show a + 1033 ≠ a + 1100 by omega, show a + 1033 ≠ a + 1101 by omega,
    show a + 1033 ≠ a + 1102 by omega, show a + 1033 ≠ a + 1103 by omega,
    show a + 1033 ≠ a + 1104 by omega, show a + 1033 ≠ a + 1105 by omega,
    show a + 1032 ≠ a + 1100 by omega, show a + 1032 ≠ a + 1101 by omega,
    show a + 1032 ≠ a + 1102 by omega, show a + 1032 ≠ a + 1103 by omega,
    show a + 1032 ≠ a + 1104 by omega, show a + 1032 ≠ a + 1105 by omega, ↓reduceIte]
  exact ⟨by omega, hTRρ, hOFρ⟩

/-! ### The contract -/

/-- The contract of the stage `treeTrav`. -/
theorem treeTrav_spec (R : Procs) (hR : R.treeTrav = treeTravP) :
    StageSpec (fun G _ es _ _ t a => treeTrav G es R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hTq, hh⟩ := hp
  have hCD : σ.arr (a + 1000) = List.ofFn fun v => coreDeg G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (show 1000 ∈ [1000, 1002, 1021] by decide)
  have hDP : σ.arr (a + 1002) = List.ofFn (dpar G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (show 1002 ∈ [1000, 1002, 1021] by decide)
  have hLR : σ.arr (a + 1021) = List.ofFn (decoForest G).levelRank :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (show 1021 ∈ [1000, 1002, 1021] by decide)
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (show 0 ∈ [0, 4] by decide)
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (show 4 ∈ [0, 4] by decide)
  have hd : ∀ i, (i ∈ sc ∨ i ∈ [1032, 1033]) → a + i ∉ σ.live := fun i hi => hdead _ ⟨i, hi, rfl⟩
  have hsc : ∀ i, 1100 ≤ i → i < 1300 → i ∈ sc := fun i h₁ h₂ => by
    simp only [sc, List.mem_range'_1]; omega
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  set T := (trs G).flatten.length with hT
  have hTn : T ≤ n := by
    rw [hT, ← countOf_eq]
    exact countOf_le _ _ _
  change WP w (R.treeTrav t a k) _ σ
  rw [hR, treeTravP, wp_seq]
  refine ((coreCountPass_wp (f := ext0 fun v => coreDeg G v) (g := ext0 (dpar G)) hn h1
    (by rw [hCD, ofFn_eq_tab]) (by rw [hDP, ofFn_eq_tab]) (by omega)).frame').mono
    fun c₁ σ₁ ⟨⟨hc₁, hT₁⟩, hf₁⟩ => ?_
  rw [countOf_eq, ← hT] at hT₁
  have v₁ : ∀ x, ¬ (t + 2720 ≤ x ∧ x < t + 2725) → σ₁.var x = σ.var x := fun x hx =>
    hf₁.var x fun h => hx (by
      simp only [coreCountPass, coreCountRound, forLoop, Stmt.Assigns, or_false] at h
      omega)
  have a₁ : ∀ B, σ₁.arr B = σ.arr B := fun B =>
    hf₁.arr B (by simp [coreCountPass, coreCountRound, forLoop, Stmt.Writes])
  have q₁ : ¬ (coreCountPass t a).Reads ∧ ¬ (coreCountPass t a).Prints ∧
      ¬ (coreCountPass t a).Moves := by
    simp [coreCountPass, coreCountRound, forLoop, Stmt.Reads, Stmt.Prints, Stmt.Moves]
  have u₁ : σ₁.used = σ.used := by simp only [HState.used, hf₁.live]; rw [funext a₁]
  have n₁ : σ₁.var t = n := by rw [v₁ _ (by omega), hn]
  have o₁ : σ₁.var (t + 4) = 1 := by rw [v₁ _ (by omega), h1]
  have d32 : a + 1032 ∉ σ₁.live := by rw [hf₁.live]; exact hd 1032 (Or.inr (by simp))
  have d33 : a + 1033 ∉ σ₁.live := by rw [hf₁.live]; exact hd 1033 (Or.inr (by simp))
  rw [wp_seq, wp_alu]
  refine ⟨by simp only [AluOp.eval, n₁, o₁]; omega, ?_⟩
  simp only [AluOp.eval, n₁, o₁]
  set σ₂ := σ₁.setVar (t + 2726) (n + 1) with hσ₂
  rw [wp_scope]
  refine ⟨by simpa [hσ₂] using d32, by simp [hσ₂, u₁]; omega, ?_⟩
  set σ₃ := σ₂.alloc (a + 1032) (σ₂.var (t + 2726)) with hσ₃
  have u₃ : σ₃.used = σ.used + (n + 1) := by
    rw [hσ₃, HState.used_alloc _ (by simpa [hσ₂] using d32)]
    simp [hσ₂, u₁]
  rw [wp_scope]
  refine ⟨by simpa [hσ₃, hσ₂] using d33, by rw [u₃]; simp [hσ₃, hσ₂, hT₁]; omega, ?_⟩
  set σ₄ := σ₃.alloc (a + 1033) (σ₃.var (t + 2720)) with hσ₄
  have u₄ : σ₄.used = σ.used + (n + 1) + T := by
    rw [hσ₄, HState.used_alloc _ (by simpa [hσ₃, hσ₂] using d33), u₃]
    simp [hσ₃, hσ₂, hT₁]
  have hTR4 : σ₄.arr (a + 1033) = List.replicate T 0 := by simp [hσ₄, hσ₃, hσ₂, hT₁]
  rw [wp_seq]
  refine (((treeTravBody_wp G (σ := σ₄) (by simp [hσ₄, hσ₃, hσ₂, n₁])
    (by simp [hσ₄, hσ₃, hσ₂, o₁]) (by simp [hσ₄, hσ₃, hσ₂]) (by simp [hσ₄, hσ₃, hσ₂, a₁, hCD])
    (by simp [hσ₄, hσ₃, hσ₂, a₁, hDP]) (by simp [hσ₄, hσ₃, hσ₂, a₁, hLR])
    hTR4 (by simp [hσ₄, hσ₃, hσ₂])
    (fun i h₁ h₂ => by
      simp only [hσ₄, hσ₃, HState.alloc_live, hσ₂, HState.setVar_live, hf₁.live, List.mem_cons,
        not_or]
      exact ⟨by omega, by omega, hd i (Or.inl (hsc i h₁ (by omega)))⟩)
    (by rw [u₄]; omega) (by omega)).frame').used_frame fun _ _ => treeTravBody_pushes).mono
    fun c τ ⟨⟨⟨hc, hTRτ, hOFτ⟩, hf⟩, hu⟩ => ?_
  have hq := treeTravBody_quiet (t := t) (a := a)
  have v₃ : σ₃.var (t + 2720) = T := by simp [hσ₃, hσ₂, hT₁]
  have v₂ : σ₂.var (t + 2726) = n + 1 := by simp [hσ₂]
  have nB : ∀ B, ¬ (treeTrav G es R t a).arrs a B → B ≠ a + 1032 ∧ B ≠ a + 1033 ∧
      ¬ (a + 1100 ≤ B ∧ B < a + 1106) := fun B hB =>
    ⟨fun h => hB ⟨1032, Or.inr (by simp [treeTrav, treeTravShape]), h⟩,
      fun h => hB ⟨1033, Or.inr (by simp [treeTrav, treeTravShape]), h⟩,
      fun h => hB ⟨B - a, Or.inl (hsc _ (by omega) (by omega)), by omega⟩⟩
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq' => hQ _ _ _ ?_ (by simpa using hq')
  · have hi' : p.1 = 1032 ∨ p.1 = 1033 := by simpa [treeTrav, treeTravShape] using hi
    rcases hi' with hi' | hi'
    · have hm : is 1032 (tab (n + 1) (offs (trs G))) ∈ FL G es ℓ loc :=
        mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hm hi'
      exact hOFτ
    · have hm : is 1033 (trs G).flatten ∈ FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hm hi'
      exact hTRτ
  · simp [treeTrav, treeTravShape] at hx
  · rw [hf.inp hq.1]
    simp [hσ₄, hσ₃, hσ₂, hf₁.inp q₁.1]
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : ¬ (t + 2720 ≤ x ∧ x < t + 2800) := hx
      rw [hf.var x fun h => hx' (by have := treeTravBody_assigns h; omega)]
      simp only [hσ₄, hσ₃, hσ₂, HState.alloc_var, HState.setVar_apply,
        show x ≠ t + 2726 by omega, ↓reduceIte]
      exact v₁ x (by omega)
    · obtain ⟨b1, b2, b3⟩ := nB B hB
      rw [hf.arr B fun h => by
        rcases treeTravBody_writes h with h | h | h
        · exact b1 h
        · exact b2 h
        · exact b3 h]
      simp [hσ₄, hσ₃, hσ₂, b1, b2, a₁]
    · rw [hf.live]
      simp [hσ₄, hσ₃, hσ₂, hf₁.live, Shape.new, treeTrav, treeTravShape]
    · rw [hu, u₄]
      change _ = σ.used + (n + 1 + T)
      omega
    · rw [hf.out hq.2.1]
      simp [hσ₄, hσ₃, hσ₂, hf₁.out q₁.2.1]
    · rw [(hf.tape hq.2.2).1]
      simp [hσ₄, hσ₃, hσ₂, (hf₁.tape q₁.2.2).1]
    · rw [(hf.tape hq.2.2).2]
      simp [hσ₄, hσ₃, hσ₂, (hf₁.tape q₁.2.2).2]
  · rw [v₃, v₂]
    change _ ≤ 600 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
