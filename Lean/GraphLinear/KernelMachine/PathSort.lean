import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.PathSortData
import GraphLinear.Routines.Radix

/-!
# The stage `pathSort`: the path list

The program `pathSortP t a k`:

1. counts the kept arcs (`PathSort.pcountPass`) into `t + 2800`;
2. allocates the result `R = a + 1034` with this many cells;
3. writes the keys `ps (tl j)` and `ps (hd j)` of the arcs into `a + 1110`, `a + 1111`
   (`PathSort.keyPass`);
4. sorts the arcs stably by the word ranks (array `1023`, `Routines.sortIdxProg`), then by the
   keys of the heads and of the tails (`Routines.csortProg` twice), with the scratch variables
   `t + 2820, …, t + 2825` and the arrays `a + 1112, …, a + 1118`;
5. writes the kept arcs in this order into `R` (`PathSort.outPass`), releases its scratch arrays
   and runs `k`.

`pathSort_spec` is the contract of the stage: by `PathSort.pathList_map_arcIdx`, `R` holds the
path list as arc indices, in at most `114 A + 14 b + 58 ≤ 600 (n + m + 1)` operations for `A`
kernel arcs and `b` branch vertices.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines
open PathSort

variable {w : ℕ}

/-- The work of the stage inside the scope of `R`: the keys, the three stable sorts and the
output of the kept arcs. -/
def pathSortBody (t a : ℕ) : Stmt :=
  .scope (a + 1110) (t + 1000) <| .scope (a + 1111) (t + 1000) <| .seq (keyPass t a) <|
  sortIdxProg (t + 2820) (t + 1000) (t + 1000) (a + 1023) (a + 1112) (a + 1113) (a + 1114) <|
  csortProg (t + 2820) (t + 1000) (t + 1001) (a + 1114) (a + 1111) (a + 1115) (a + 1116) <|
  csortProg (t + 2820) (t + 1000) (t + 1001) (a + 1116) (a + 1110) (a + 1117) (a + 1118) <|
  outPass t a

/-- The program of the stage `pathSort`. -/
def pathSortP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (pcountPass t a) <| .scope (a + 1034) (t + 2800) <| .seq (pathSortBody t a) k

/-! ### What the body may touch -/

theorem pathSortBody_assigns {t a x : ℕ} (h : (pathSortBody t a).Assigns x) :
    t + 2800 ≤ x ∧ x < t + 2900 := by
  simp only [pathSortBody, keyPass, keyRound, outPass, outRound, chosenCode, forLoop,
    sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Assigns, or_false, false_or] at h
  omega

theorem pathSortBody_writes {t a B : ℕ} (h : (pathSortBody t a).Writes B) :
    B = a + 1034 ∨ a + 1110 ≤ B ∧ B < a + 1119 := by
  simp only [pathSortBody, keyPass, keyRound, outPass, outRound, chosenCode, forLoop,
    sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Writes, or_false, false_or] at h
  omega

theorem pathSortBody_pushes {t a B : ℕ} : ¬ (pathSortBody t a).Pushes B := by
  simp [pathSortBody, keyPass, keyRound, outPass, outRound, chosenCode, forLoop,
    sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Pushes]

theorem pathSortBody_quiet {t a : ℕ} : ¬ (pathSortBody t a).Reads ∧
    ¬ (pathSortBody t a).Prints ∧ ¬ (pathSortBody t a).Moves := by
  simp [pathSortBody, keyPass, keyRound, outPass, outRound, chosenCode, forLoop,
    sortIdxProg, csortProg, csortBody, iotaPass, iotaRound, countPass, countRound,
    prefixPass, prefixRound, placePass, placeRound, Stmt.Reads, Stmt.Prints, Stmt.Moves]

/-! ### The body -/

/-- **The body of the stage**: `R` receives the kept arcs in the order of the three stable
sorts, in at most `96 A + 14 b + 53` operations. -/
theorem pathSortBody_wp {t a A N nb : ℕ} {D : PData} {k₃ : ℕ → ℕ} {σ : HState}
    (hD : D.At A N a σ) (hA : σ.var (t + 1000) = A) (hnb : σ.var (t + 1001) = nb)
    (h1 : σ.var (t + 4) = 1) (hW : σ.arr (a + 1023) = tab A k₃) (hk₃ : ∀ i < A, k₃ i < A)
    (hk₁ : ∀ j < A, D.ps (D.tl j) < nb) (hk₂ : ∀ j < A, D.ps (D.hd j) < nb)
    (hR : σ.arr (a + 1034) = List.replicate ((List.range A).filter D.chosen).length 0)
    (hl : ∀ i, 1110 ≤ i → i < 1119 → a + i ∉ σ.live)
    (hcap : σ.used + 7 * A + 2 * nb < 2 ^ w) (hw : 2 * A + nb + 2 < 2 ^ w) :
    WP w (pathSortBody t a) (fun c τ => c ≤ 96 * A + 14 * nb + 53 ∧
      τ.arr (a + 1034) = (csort (fun j => D.ps (D.tl j)) nb
        (csort (fun j => D.ps (D.hd j)) nb (sortIdx k₃ A A))).filter D.chosen) σ := by
  set k₁ : ℕ → ℕ := fun j => D.ps (D.tl j) with hk₁d
  set k₂ : ℕ → ℕ := fun j => D.ps (D.hd j) with hk₂d
  set L₃ := sortIdx k₃ A A with hL₃
  set L₂ := csort k₂ nb L₃ with hL₂
  set M := csort k₁ nb L₂ with hM
  have hS₃ := sortIdx_perm hk₃
  have hm₃ : ∀ x ∈ L₃, x < A := fun x hx => List.mem_range.1 (hS₃.mem_iff.1 hx)
  have hS₂ := csort_perm (key := k₂) (K := nb) (l := L₃) fun x hx => hk₂ x (hm₃ x hx)
  have hm₂ : ∀ x ∈ L₂, x < A := fun x hx => hm₃ x (hS₂.mem_iff.1 hx)
  have hS₁ := csort_perm (key := k₁) (K := nb) (l := L₂) fun x hx => hk₁ x (hm₂ x hx)
  have hm₁ : ∀ x ∈ M, x < A := fun x hx => hm₂ x (hS₁.mem_iff.1 hx)
  have hlen₃ : L₃.length = A := length_sortIdx hk₃
  have hlen₂ : L₂.length = A := by rw [hS₂.length_eq, hlen₃]
  have hlen₁ : M.length = A := by rw [hS₁.length_eq, hlen₂]
  have hcnt : (M.filter D.chosen).length = ((List.range A).filter D.chosen).length :=
    ((hS₁.trans (hS₂.trans hS₃)).filter _).length_eq
  have l10 := hl 1110 (by norm_num) (by norm_num)
  have l11 := hl 1111 (by norm_num) (by norm_num)
  have l12 := hl 1112 (by norm_num) (by norm_num)
  have l13 := hl 1113 (by norm_num) (by norm_num)
  have l14 := hl 1114 (by norm_num) (by norm_num)
  have l15 := hl 1115 (by norm_num) (by norm_num)
  have l16 := hl 1116 (by norm_num) (by norm_num)
  have l17 := hl 1117 (by norm_num) (by norm_num)
  have l18 := hl 1118 (by norm_num) (by norm_num)
  rw [pathSortBody, wp_scope]
  refine ⟨l10, by rw [hA]; omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [l11], by rw [HState.used_alloc _ l10]; simp [hA]; omega, ?_⟩
  rw [wp_seq]
  set σ₂ := (σ.alloc (a + 1110) (σ.var (t + 1000))).alloc (a + 1111)
    ((σ.alloc (a + 1110) (σ.var (t + 1000))).var (t + 1000)) with hσ₂
  have u₂ : σ₂.used = σ.used + A + A := by
    rw [hσ₂, HState.used_alloc _ (by simp [l11]), HState.used_alloc _ l10]
    simp [hA]
  have hD₂ : D.At A N a σ₂ := hD.of_arr fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hσ₂]
  refine (((keyPass_wp (N := N) hD₂ (by simp [hσ₂, hA]) (by simp [hσ₂, h1])
    (by simp [hσ₂, hA]) (by simp [hσ₂, hA]) (by omega)).frame').used_frame
    fun _ _ => by simp [keyPass, keyRound, forLoop, Stmt.Pushes]).mono
    fun c₁ σ₃ ⟨⟨⟨hc₁, hK₁, hK₂⟩, hf₁⟩, u₃⟩ => ?_
  have v₃ : ∀ x, ¬ (t + 2830 ≤ x ∧ x ≤ t + 2835) → σ₃.var x = σ₂.var x := fun x hx =>
    hf₁.var x fun h => hx (by
      simp only [keyPass, keyRound, forLoop, Stmt.Assigns, or_false, false_or] at h; omega)
  have a₃ : ∀ B, B ≠ a + 1110 → B ≠ a + 1111 → σ₃.arr B = σ₂.arr B := fun B h₁ h₂ =>
    hf₁.arr B fun h => by
      simp only [keyPass, keyRound, forLoop, Stmt.Writes, or_false, false_or] at h; omega
  have liv₃ : σ₃.live = (a + 1111) :: (a + 1110) :: σ.live := by rw [hf₁.live]; simp [hσ₂]
  have hD₃ : D.At A N a σ₃ := hD₂.of_arr fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact a₃ _ (by omega) (by omega)
  have vA : σ₃.var (t + 1000) = A := by rw [v₃ _ (by omega)]; simp [hσ₂, hA]
  have vB : σ₃.var (t + 1001) = nb := by rw [v₃ _ (by omega)]; simp [hσ₂, hnb]
  have vO : σ₃.var (t + 4) = 1 := by rw [v₃ _ (by omega)]; simp [hσ₂, h1]
  have aW : σ₃.arr (a + 1023) = tab A k₃ := by rw [a₃ _ (by omega) (by omega)]; simp [hσ₂, hW]
  have aR : σ₃.arr (a + 1034) = List.replicate ((List.range A).filter D.chosen).length 0 := by
    rw [a₃ _ (by omega) (by omega)]; simp [hσ₂, hR]
  refine sortIdxProg_wp (m := A) (N := A) (K := A) (key := k₃) (fun i hi => ⟨hi, hk₃ i hi⟩)
    (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [u₃, u₂]; omega) (by simp [liv₃, l12])
    (by simp [liv₃, l14]) (by simp [liv₃, l13]) vA vA aW fun τ₁ hτ₁ => ?_
  have nS : ∀ x, x < t + 2820 → ¬ Scratch (t + 2820) x := fun x hx h => by
    unfold Scratch at h; omega
  have k₁v : ∀ x, x < t + 2820 → τ₁.var x = σ₃.var x := fun x hx => hτ₁.keeps.var x (nS x hx)
  have k₁a : ∀ B, B ≠ a + 1112 → B ≠ a + 1113 → B ≠ a + 1114 → τ₁.arr B = σ₃.arr B :=
    fun B h₁ h₂ h₃ => hτ₁.keeps.arr B fun h => by rcases h with h | h | h <;> contradiction
  refine csortProg_wp (m := A) (K := nb) (key := k₂) (l := L₃)
    (fun x hx => ⟨hm₃ x hx, hk₂ x (hm₃ x hx)⟩) (by omega) (Or.inl (by omega))
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hτ₁.used, u₃, u₂, hlen₃]; omega) (by simp [hτ₁.live, liv₃, l16])
    (by simp [hτ₁.live, liv₃, l15]) (by rw [k₁v _ (by omega), vA, hlen₃])
    (by rw [k₁v _ (by omega), vB]) hτ₁.out
    (by rw [k₁a _ (by omega) (by omega) (by omega), hK₂]) fun τ₂ hτ₂ => ?_
  have k₂v : ∀ x, x < t + 2820 → τ₂.var x = σ₃.var x := fun x hx =>
    (hτ₂.keeps.var x (nS x hx)).trans (k₁v x hx)
  have k₂a : ∀ B, B ≠ a + 1112 → B ≠ a + 1113 → B ≠ a + 1114 → B ≠ a + 1115 → B ≠ a + 1116 →
      τ₂.arr B = σ₃.arr B := fun B h₁ h₂ h₃ h₄ h₅ =>
    (hτ₂.keeps.arr B fun h => by rcases h with h | h <;> contradiction).trans (k₁a B h₁ h₂ h₃)
  refine csortProg_wp (m := A) (K := nb) (key := k₁) (l := L₂)
    (fun x hx => ⟨hm₂ x hx, hk₁ x (hm₂ x hx)⟩) (by omega) (Or.inl (by omega))
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hτ₂.used, hτ₁.used, u₃, u₂, hlen₃]; omega)
    (by simp [hτ₂.live, hτ₁.live, liv₃, l18]) (by simp [hτ₂.live, hτ₁.live, liv₃, l17])
    (by rw [k₂v _ (by omega), vA, hlen₂]) (by rw [k₂v _ (by omega), vB]) hτ₂.out
    (by rw [k₂a _ (by omega) (by omega) (by omega) (by omega) (by omega), hK₁])
    fun τ₃ hτ₃ => ?_
  have k₃v : ∀ x, x < t + 2820 → τ₃.var x = σ₃.var x := fun x hx =>
    (hτ₃.keeps.var x (nS x hx)).trans (k₂v x hx)
  have k₃a : ∀ B, B ≠ a + 1112 → B ≠ a + 1113 → B ≠ a + 1114 → B ≠ a + 1115 → B ≠ a + 1116 →
      B ≠ a + 1117 → B ≠ a + 1118 → τ₃.arr B = σ₃.arr B := fun B h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    (hτ₃.keeps.arr B fun h => by rcases h with h | h <;> contradiction).trans
      (k₂a B h₁ h₂ h₃ h₄ h₅)
  have hDτ : D.At A N a τ₃ := hD₃.of_arr fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k₃a _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (outPass_wp (M := M) hDτ (by rw [k₃v _ (by omega), vA]) (by rw [k₃v _ (by omega), vO])
    hτ₃.out hlen₁ hm₁ (by rw [k₃a _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), aR, hcnt]) (by omega)).mono fun c τ ⟨hc, hRτ⟩ => ?_
  simp only [HState.free_arr]
  simp only [show a + 1034 ≠ a + 1110 by omega, show a + 1034 ≠ a + 1111 by omega,
    show a + 1034 ≠ a + 1112 by omega, show a + 1034 ≠ a + 1113 by omega,
    show a + 1034 ≠ a + 1114 by omega, show a + 1034 ≠ a + 1115 by omega,
    show a + 1034 ≠ a + 1116 by omega, show a + 1034 ≠ a + 1117 by omega,
    show a + 1034 ≠ a + 1118 by omega, ↓reduceIte]
  refine ⟨?_, hRτ⟩
  simp only [HState.alloc_var, hA]
  omega

/-! ### The contract -/

/-- The contract of the stage `pathSort`. -/
theorem pathSort_spec (R : Procs) (hR : R.pathSort = pathSortP) :
    StageSpec (fun G _ es ℓ loc t a => pathSort G es ℓ loc R t a)
      fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hTq, hh⟩ := hp
  set Rr := rows es with hRr
  set B := branchList G loc ℓ with hBd
  set A := (arcs G Rr).length with hAd
  set nb := #(branchSet G) with hnbd
  set D := pdata G Rr B with hDd
  have hG : Peel.IsRowsOf G Rr := Peel.isRowsOf_row_half hes
  have hB := branchList_nodup G loc ℓ
  have hsh : ∀ i ∈ [1005, 1006, 1007, 1023, 1024, 1025, 1030],
      i ∈ (pathSort G es ℓ loc R t a).needA := fun i hi => hi
  have a05 : σ.arr (a + 1005) = atab G Rr fun h => h.1.fst.val :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1005 (by simp))
  have a06 : σ.arr (a + 1006) = atab G Rr fun h => vnum G ((kernel G).head h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1006 (by simp))
  have a07 : σ.arr (a + 1007) = atab G Rr fun h => arcIdx G Rr ((kernel G).opp h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1007 (by simp))
  have a23 : σ.arr (a + 1023) = atab G Rr fun h => wordRank G (storedWord G h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1023 (by simp))
  have a24 : σ.arr (a + 1024) = atab G Rr fun h => bit (word G h = storedWord G h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1024 (by simp))
  have a25 : σ.arr (a + 1025) = atab G Rr fun h => bit (IsStored G h) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1025 (by simp))
  have a30 : σ.arr (a + 1030) = ktab G fun x => B.idxOf x :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (hsh 1030 (by simp))
  have hvs : ∀ x ∈ [0, 4, 1000, 1001], x ∈ (pathSort G es ℓ loc R t a).needV := fun x hx => hx
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (hvs 0 (by simp))
  have h1 : σ.var (t + 4) = 1 := hH.var_eq (x := 4) (by unfold VL; mem_tac) (hvs 4 (by simp))
  have hA : σ.var (t + 1000) = A :=
    hH.var_eq (x := 1000) (by unfold VL; mem_tac) (hvs 1000 (by simp))
  have hnb : σ.var (t + 1001) = nb :=
    hH.var_eq (x := 1001) (by unfold VL; mem_tac) (hvs 1001 (by simp))
  have hDσ : D.At A n a σ :=
    ⟨by rw [a05, atab_eq_tab]; rfl, by rw [a06, atab_eq_tab]; rfl,
      by rw [a07, atab_eq_tab]; rfl, by rw [a24, atab_eq_tab]; rfl,
      by rw [a25, atab_eq_tab]; rfl, by rw [a30, ktab_eq_tab]; rfl,
      fun j hj => by simp only [hDd, pdata, anum_eq G hj]; exact (arcs G Rr)[j].1.fst.2,
      fun j hj => by simp only [hDd, pdata, anum_eq G hj]; exact ((kernel G).head _).1.2,
      fun j hj => by simp only [hDd, pdata, anum_eq G hj]; exact arcIdx_lt G hG _⟩
  have hAm : A ≤ 2 * es.length := length_arcs_rows_le es
  have hnbn : nb ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hd : ∀ i, (i ∈ sc ∨ i ∈ [1034]) → a + i ∉ σ.live := fun i hi => hdead _ ⟨i, hi, rfl⟩
  have hsc : ∀ i, 1100 ≤ i → i < 1300 → i ∈ sc := fun i h₁ h₂ => by
    simp only [sc, List.mem_range'_1]; omega
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hP : (pathList G Rr B).length = ((List.range A).filter D.chosen).length :=
    length_pathList hG
  have hPA : (pathList G Rr B).length ≤ A := by
    rw [hP]; exact (List.length_filter_le _ _).trans (by simp)
  change WP w (R.pathSort t a k) _ σ
  rw [hR, pathSortP, wp_seq]
  refine ((pcountPass_wp hDσ hA h1 (by omega)).frame').mono fun c₁ σ₁ ⟨⟨hc₁, hP₁⟩, hf₁⟩ => ?_
  rw [← hP] at hP₁
  have v₁ : ∀ x, ¬ (t + 2800 ≤ x ∧ x ≤ t + 2810) → σ₁.var x = σ.var x := fun x hx =>
    hf₁.var x fun h => hx (by
      simp only [pcountPass, chosenCode, forLoop, Stmt.Assigns, or_false] at h
      omega)
  have a₁ : ∀ B, σ₁.arr B = σ.arr B := fun B =>
    hf₁.arr B (by simp [pcountPass, chosenCode, forLoop, Stmt.Writes])
  have q₁ : ¬ (pcountPass t a).Reads ∧ ¬ (pcountPass t a).Prints ∧ ¬ (pcountPass t a).Moves := by
    simp [pcountPass, chosenCode, forLoop, Stmt.Reads, Stmt.Prints, Stmt.Moves]
  have u₁ : σ₁.used = σ.used := by simp only [HState.used, hf₁.live]; rw [funext a₁]
  have d34 : a + 1034 ∉ σ₁.live := by rw [hf₁.live]; exact hd 1034 (Or.inr (by simp))
  rw [wp_scope]
  refine ⟨d34, by rw [u₁, hP₁]; omega, ?_⟩
  set σ₂ := σ₁.alloc (a + 1034) (σ₁.var (t + 2800)) with hσ₂
  have u₂ : σ₂.used = σ.used + (pathList G Rr B).length := by
    rw [hσ₂, HState.used_alloc _ d34, u₁, hP₁]
  have e₂ : ∀ B', B' ≠ a + 1034 → σ₂.arr B' = σ.arr B' := fun B' h => by simp [hσ₂, h, a₁]
  have hW : σ₂.arr (a + 1023) = tab A (anum G Rr fun h => wordRank G (storedWord G h)) := by
    rw [e₂ _ (by omega), a23, atab_eq_tab]
  rw [wp_seq]
  refine (((pathSortBody_wp (N := n) (nb := nb) (D := D) (σ := σ₂)
    (hDσ.of_arr fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact e₂ _ (by omega))
    (by simp [hσ₂, v₁ _ (by omega : ¬ (t + 2800 ≤ t + 1000 ∧ t + 1000 ≤ t + 2810)), hA])
    (by simp [hσ₂, v₁ _ (by omega : ¬ (t + 2800 ≤ t + 1001 ∧ t + 1001 ≤ t + 2810)), hnb])
    (by simp [hσ₂, v₁ _ (by omega : ¬ (t + 2800 ≤ t + 4 ∧ t + 4 ≤ t + 2810)), h1]) hW
    (fun i hi => by rw [anum_eq G hi]; exact wordRank_lt hG _)
    (fun j hj => by
      rw [ps_tl B hj, hnbd, ← length_branchList hB]
      exact List.idxOf_lt_length_of_mem (hB.2 _))
    (fun j hj => by
      rw [ps_hd B hj, hnbd, ← length_branchList hB]
      exact List.idxOf_lt_length_of_mem (hB.2 _))
    (by simp [hσ₂, hP₁, hP])
    (fun i h₁ h₂ => by
      simp only [hσ₂, HState.alloc_live, hf₁.live, List.mem_cons, not_or]
      exact ⟨by omega, hd i (Or.inl (hsc i (by omega) (by omega)))⟩)
    (by rw [u₂]; omega) (by omega)).frame').used_frame fun _ _ => pathSortBody_pushes).mono
    fun c τ ⟨⟨⟨hc, hRτ⟩, hf⟩, hu⟩ => ?_
  have hq := pathSortBody_quiet (t := t) (a := a)
  have nB : ∀ B', ¬ (pathSort G es ℓ loc R t a).arrs a B' → B' ≠ a + 1034 ∧
      ¬ (a + 1110 ≤ B' ∧ B' < a + 1119) := fun B' hB' =>
    ⟨fun h => hB' ⟨1034, Or.inr (by simp [pathSort, pathSortShape]), h⟩,
      fun h => hB' ⟨B' - a, Or.inl (hsc _ (by omega) (by omega)), by omega⟩⟩
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq' => hQ _ _ _ ?_ (by simpa using hq')
  · have hi' : p.1 = 1034 := by simpa [pathSort, pathSortShape] using hi
    have hm : is 1034 ((pathList G (rows es) (branchList G loc ℓ)).map (arcIdx G (rows es))) ∈
        FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hm hi'
    show τ.arr (a + 1034) = _
    rw [hRτ]
    exact (pathList_map_arcIdx hG hB).symm
  · simp [pathSort, pathSortShape] at hx
  · rw [hf.inp hq.1]
    simp [hσ₂, hf₁.inp q₁.1]
  · refine ⟨fun x hx => ?_, fun B' hB' => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : ¬ (t + 2800 ≤ x ∧ x < t + 2900) := hx
      rw [hf.var x fun h => hx' (pathSortBody_assigns h)]
      simp only [hσ₂, HState.alloc_var]
      exact v₁ x (by omega)
    · obtain ⟨b1, b2⟩ := nB B' hB'
      rw [hf.arr B' fun h => by
        rcases pathSortBody_writes h with h | h
        · exact b1 h
        · exact b2 h]
      exact e₂ B' b1
    · rw [hf.live]
      simp [hσ₂, hf₁.live, Shape.new, pathSort, pathSortShape]
    · rw [hu, u₂]
      rfl
    · rw [hf.out hq.2.1]
      simp [hσ₂, hf₁.out q₁.2.1]
    · rw [(hf.tape hq.2.2).1]
      simp [hσ₂, (hf₁.tape q₁.2.2).1]
    · rw [(hf.tape hq.2.2).2]
      simp [hσ₂, (hf₁.tape q₁.2.2).2]
  · have v₂ : σ₁.var (t + 2800) = (pathList G Rr B).length := hP₁
    simp only [v₂]
    change _ ≤ 600 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
