import GraphLinear.Routines.ListLoop
import GraphLinear.Routines.DenseRank2

/-!
# Shortlex ranks of a family of lists on the word RAM

`listRankBody` computes the shortlex ranks (records lem::lists, `Lists.listRank`) of a family of
`N` lists of total length `L` with entries below `M`, stored as the offsets
`OFF = [offs 0, …, offs N]` and the concatenation `E` of the lists, into an array `RES` of length
`N` given by the caller: `RES[i] = lsRank ls i` (`lsRank_eq_listRank`). It costs at most
`161 (N + L + M + 1)` operations, all allocations and zero-fillings included
(`listRankBody_wp`). It

1. computes the list, position and length of every entry (`setupPass`);
2. sorts the entries by (position, value) with two counting sorts (`radix2Prog`);
3. ranks the prefixes of the lists position by position (`rankPhase`), each position in time
   linear in the number of lists that are long enough;
4. ranks the pairs (length, rank of the whole list) (`denseRank2Prog`) and copies the ranks to
   `RES` (`copyRes`).

The routine uses the variables `t, …, t + 19` and the arrays `a, …, a + 19`, and frees all its
arrays before it ends.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- One round of `copyRes`: `RES[j] := RK[j]`. -/
def copyResRound (t nv a RES : ℕ) : Stmt :=
  .seq (.load (t + 3) (a + 14) t) <| .seq (.store RES t (t + 3)) <|
    .seq (.alu .add t t (t + 18)) (.alu .lt (t + 1) t nv)

/-- Copy the ranks to the result array. -/
def copyRes (t nv a RES : ℕ) : Stmt :=
  .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv) (.loop (t + 1) (copyResRound t nv a RES))

theorem copyRes_wp {t nv a RES N : ℕ} {r : ℕ → ℕ} (hw : N + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 18 < nv) (hRES : RES ≠ a + 14) {σ : HState} (h0 : σ.var nv = N)
    (h18 : σ.var (t + 18) = 1) (hRK : σ.arr (a + 14) = tab N r) (hR : (σ.arr RES).length = N) :
    WP w (copyRes t nv a RES) (fun c σ' => c = 5 * N + 3 ∧ σ'.arr RES = tab N r ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 3) (fun B => B = RES) σ σ' ∧ σ'.live = σ.live ∧
      σ'.used = σ.used) σ := by
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n3 : nv ≠ t + 3 := by omega
  set f₀ : ℕ → ℕ := fun j => (σ.arr RES)[j]?.getD 0
  refine (((?_ : WP w (copyRes t nv a RES) (fun c σ' => c = 5 * N + 3 ∧
    σ'.arr RES = tab N r) σ).frame').used_frame
    fun B _ => by simp [copyRes, copyResRound, Stmt.Pushes]).mono
    fun c σ' ⟨⟨⟨hc, hR'⟩, hf⟩, hu⟩ => ⟨hc, hR', hf.keeps (fun x h => by
        simp only [copyRes, copyResRound, Stmt.Assigns, false_or] at h; omega)
      (fun B h => by
        simp only [copyRes, copyResRound, Stmt.Writes, false_or, or_false] at h; exact h)
      (by simp [copyRes, copyResRound, Stmt.Reads])
      (by simp [copyRes, copyResRound, Stmt.Prints])
      (by simp [copyRes, copyResRound, Stmt.Moves]), hf.live, hu⟩
  wp_simp [copyRes, h0, n0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const N (fun j τ => τ.var t = j ∧
      τ.var (t + 1) = (if j < N then 1 else 0) ∧ τ.var nv = N ∧ τ.var (t + 18) = 1 ∧
      τ.arr (a + 14) = tab N r ∧
      τ.arr RES = tab N (fun i => if i < j then r i else f₀ i)) 4 ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro j τ hj ⟨ht, h1, h0, h18, hRK, hR⟩
    wp_simp [copyResRound, ht, h0, h18, hRK, hR, n0, n1, n3, hRES, hRES.symm,
      getD_tab _ hj, length_tab, set_tab]
    refine ⟨hj, hj, by omega, by split_ifs <;> omega, tab_congr fun i _ => ?_⟩
    rw [Function.update_apply]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> omega
  · rintro τ ⟨-, -, -, -, -, hR⟩
    exact ⟨by ring, hR.trans (tab_congr fun i hi => by simp [hi])⟩
  · simp [h0, h18, hRK, n0, n1]
    exact eq_tab hR

/-- The shortlex ranks of a family of lists, into the array `RES`. -/
def listRankBody (t nv lv mv OFF E a RES : ℕ) : Stmt :=
  .scope a lv <| .scope (a + 1) lv <| .scope (a + 2) nv <|
    .seq (setupPass t nv OFF a (a + 1) (a + 2)) <|
    radix2Prog t lv lv mv (a + 1) E (a + 3) (a + 4) (a + 5) (a + 6) (a + 7) <|
    .scope (a + 8) nv <| .scope (a + 9) nv <| .scope (a + 10) nv <|
    .seq (rankPhase t nv lv a E) <| .seq (.alu .add (t + 19) lv (t + 18)) <|
    denseRank2Prog t nv (t + 19) nv (a + 2) (a + 8) (a + 14) (a + 15) (a + 16) (a + 17) (a + 18)
      (a + 19) (copyRes t nv a RES)

theorem listRankBody_wp {t nv lv mv OFF E a RES M : ℕ} {ls : List (List ℕ)}
    (hM : ∀ l ∈ ls, ∀ x ∈ l, x < M) (hnv : nv < t ∨ t + 19 < nv) (hlv : lv < t ∨ t + 19 < lv)
    (hmv : mv < t ∨ t + 19 < mv) (hOFF : OFF < a ∨ a + 19 < OFF) (hE : E < a ∨ a + 19 < E)
    (hRES : RES < a ∨ a + 19 < RES) (hRE : RES ≠ E) {σ : HState}
    (hl : ∀ B, a ≤ B → B ≤ a + 19 → B ∉ σ.live)
    (hcap : σ.used + 16 * (ls.length + ls.flatten.length + M + 1) < 2 ^ w)
    (h0 : σ.var nv = ls.length) (h1 : σ.var lv = ls.flatten.length) (h2 : σ.var mv = M)
    (hOFFv : σ.arr OFF = tab (ls.length + 1) (offs ls)) (hEv : σ.arr E = ls.flatten)
    (hRESv : (σ.arr RES).length = ls.length) :
    WP w (listRankBody t nv lv mv OFF E a RES) (fun c σ' =>
      c ≤ 161 * (ls.length + ls.flatten.length + M + 1) ∧
      σ'.arr RES = tab ls.length (lsRank ls) ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 19) (fun B => B = RES ∨ a ≤ B ∧ B ≤ a + 19) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have hM' := lt_of_mem_family hM
  have hEtab : σ.arr E = tab ls.flatten.length (valOf ls) := hEv.trans (eq_tab rfl)
  wp_simp [listRankBody, h0, h1, hl a le_rfl (by omega), HState.used_alloc]
  have hla := hl a le_rfl (by omega)
  have hla1 := hl (a + 1) (by omega) (by omega)
  have hla2 := hl (a + 2) (by omega) (by omega)
  rw [HState.used_alloc _ (by simp [hla1]), HState.used_alloc _ hla]
  refine ⟨by omega, hla1, by omega, hla2, by omega, ?_⟩
  set σ₃ := ((σ.alloc a ls.flatten.length).alloc (a + 1) ls.flatten.length).alloc (a + 2)
    ls.length with hσ₃
  have hL₃ : σ₃.live = (a + 2) :: (a + 1) :: a :: σ.live := by simp [hσ₃]
  have hU₃ : σ₃.used = σ.used + ls.flatten.length + ls.flatten.length + ls.length := by
    rw [hσ₃, HState.used_alloc _ (by simp [hla2]), HState.used_alloc _ (by simp [hla1]),
      HState.used_alloc _ hla]
  have nO : ∀ i, i ≤ 19 → OFF ≠ a + i := fun i hi => by omega
  have nE : ∀ i, i ≤ 19 → E ≠ a + i := fun i hi => by omega
  have nR : ∀ i, i ≤ 19 → RES ≠ a + i := fun i hi => by omega
  have nO0 : OFF ≠ a := by omega
  have nE0 : E ≠ a := by omega
  have nR0 : RES ≠ a := by omega
  have hOFF₃ : σ₃.arr OFF = tab (ls.length + 1) (offs ls) := by
    simp [hσ₃, nO, nO0, hOFFv]
  have hE₃ : σ₃.arr E = tab ls.flatten.length (valOf ls) := by
    simp only [hσ₃, HState.alloc_arr]
    simp [nE, nE0, hEtab]
  have hnv₃ : σ₃.var nv = ls.length := by simp [hσ₃, h0]
  -- the entries
  refine (setupPass_wp (by omega) (by omega) (nO0 ·.symm) (fun h => nO 1 (by omega) h.symm)
    (fun h => nO 2 (by omega) h.symm) (by omega) (by omega) (by omega) hnv₃ hOFF₃
    (by simp [hσ₃]) (by simp [hσ₃]) (by simp [hσ₃])).mono
    fun c₁ σ₄ ⟨hc₁, hLST, hPOS, hLEN, K₄, hL₄, hU₄⟩ => ?_
  have v₄ : ∀ x, ¬ (t ≤ x ∧ x ≤ t + 11) → σ₄.var x = σ.var x := fun x hx => by
    rw [K₄.var x hx]; simp [hσ₃]
  have hE₄ : σ₄.arr E = tab ls.flatten.length (valOf ls) := by
    rw [K₄.arr _ (by omega)]; exact hE₃
  have hlv₄ : σ₄.var lv = ls.flatten.length := by rw [v₄ _ (by omega), h1]
  have hmv₄ : σ₄.var mv = M := by rw [v₄ _ (by omega), h2]
  have hnv₄ : σ₄.var nv = ls.length := by rw [v₄ _ (by omega), h0]
  have hL₄' : σ₄.live = (a + 2) :: (a + 1) :: a :: σ.live := hL₄.trans hL₃
  refine radix2Prog_wp (m := ls.flatten.length) (N := ls.flatten.length)
    (K₁ := ls.flatten.length) (K₂ := M) (k₁ := posOf ls) (k₂ := valOf ls)
    (fun i hi => ⟨hi, posOf_lt_length hi, hM' i hi⟩) (by omega) (by omega) (by omega)
    (by omega) (by simp) (by simp) (by simp [nE]) (by rw [hU₄, hU₃]; omega)
    (fun A hA => by
      rw [hL₄']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by omega, by omega, hl _ (by omega) (by omega)⟩)
    hlv₄ hlv₄ hmv₄ hPOS hE₄ fun τ hτ => ?_
  have v₅ : ∀ x, ¬ (t ≤ x ∧ x ≤ t + 11) → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold Scratch; omega), v₄ x hx]
  have hL₅ : τ.live = (a + 6) :: (a + 7) :: (a + 4) :: (a + 5) :: (a + 3) :: (a + 2) ::
      (a + 1) :: a :: σ.live := by rw [hτ.live, hL₄']
  have hU₅ : τ.used = σ.used + 6 * ls.flatten.length + ls.length + M := by
    rw [hτ.used, hU₄, hU₃]; ring
  have hnot : ∀ B, a + 8 ≤ B → B ≤ a + 19 → B ∉ τ.live := by
    intro B h₁ h₂
    rw [hL₅]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hl B (by omega) (by omega)⟩
  have hnv₅ : τ.var nv = ls.length := by rw [v₅ _ (by omega), h0]
  wp_simp [hnv₅, hnot (a + 8) le_rfl (by omega), HState.used_alloc]
  have hla8 := hnot (a + 8) le_rfl (by omega)
  have hla9 := hnot (a + 9) (by omega) (by omega)
  have hla10 := hnot (a + 10) (by omega) (by omega)
  rw [HState.used_alloc _ (by simp [hla9]), HState.used_alloc _ hla8]
  refine ⟨by omega, hla9, by omega, hla10, by omega, ?_⟩
  set τ₃ := ((τ.alloc (a + 8) ls.length).alloc (a + 9) ls.length).alloc (a + 10) ls.length
    with hτ₃
  have hL₆ : τ₃.live = (a + 10) :: (a + 9) :: (a + 8) :: τ.live := by simp [hτ₃]
  have hU₆ : τ₃.used = τ.used + 3 * ls.length := by
    rw [hτ₃, HState.used_alloc _ (by simp [hla10]), HState.used_alloc _ (by simp [hla9]),
      HState.used_alloc _ hla8]
    ring
  have arr₆ : ∀ B, B ≠ a + 8 → B ≠ a + 9 → B ≠ a + 10 → τ₃.arr B = τ.arr B := by
    intro B h₁ h₂ h₃; simp [hτ₃, h₁, h₂, h₃]
  have hn₆ : ∀ B, a + 11 ≤ B → B ≤ a + 19 → B ∉ τ₃.live := by
    intro B h₁ h₂
    rw [hL₆]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hnot B (by omega) (by omega)⟩
  have hτa : τ.arr a = tab ls.flatten.length (lstOf ls) := by
    rw [hτ.keeps.arr _ (by omega)]; exact hLST
  have hτE : τ.arr E = tab ls.flatten.length (valOf ls) := by
    rw [hτ.keeps.arr _ (by omega)]; exact hE₄
  refine (rankPhase_wp (M := M) hM (by omega) (by omega) (by omega) (by omega)
    (hn₆ _ le_rfl (by omega)) (hn₆ _ (by omega) (by omega)) (hn₆ _ (by omega) (by omega))
    (by rw [hU₆, hU₅]; omega) (by simp [hτ₃, hnv₅])
    (by simp only [hτ₃, HState.alloc_var]; rw [v₅ _ (by omega), h1])
    (by rw [arr₆ _ (by omega) (by omega) (by omega)]; exact hτ.out₂)
    (by rw [arr₆ _ (by omega) (by omega) (by omega)]; exact hτ.ends₂)
    (by rw [arr₆ _ (by omega) (by omega) (by omega)]; exact hτa)
    (by rw [arr₆ _ (by omega) (by omega) (by omega)]; exact hτE)
    (by simp [hτ₃, replicate_eq_tab]) (by simp [hτ₃]) (by simp [hτ₃])).mono
    fun c₂ ρ ⟨hc₂, hRk, h18, Kρ, hLρ, hUρ⟩ => ?_
  have hlvρ : ρ.var lv = ls.flatten.length := by
    rw [Kρ.var _ (by unfold LoopVars; omega)]
    simp only [hτ₃, HState.alloc_var]
    rw [v₅ _ (by omega), h1]
  have hnvρ : ρ.var nv = ls.length := by
    rw [Kρ.var _ (by unfold LoopVars; omega)]
    simp [hτ₃, hnv₅]
  refine ⟨by omega, ?_⟩
  have hlenL : ∀ i < ls.length, len ls i ≤ ls.flatten.length := fun i hi => by
    have := offs_le (ls := ls) (i := i + 1) (by omega)
    rw [offs_succ hi] at this
    omega
  have hLρ' : ρ.live = (a + 10) :: (a + 9) :: (a + 8) :: τ.live := hLρ.trans hL₆
  have hLEN : ρ.arr (a + 2) = tab ls.length (len ls) := by
    rw [Kρ.arr _ (by unfold LoopArrs; omega), arr₆ _ (by omega) (by omega) (by omega),
      hτ.keeps.arr _ (by omega)]
    exact hLEN
  refine denseRank2Prog_wp (m := ls.length) (N := ls.length) (K₁ := ls.flatten.length + 1)
    (K₂ := ls.length) (k₁ := len ls) (k₂ := fun i => rk ls (len ls i) i)
    (fun i hi => ⟨hi, by have := hlenL i hi; omega,
      (rk_lt hi le_rfl).trans_le ((List.length_filter_le _ _).trans (by simp))⟩)
    (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
    (by simp only [HState.used_setVar]; rw [hUρ, hU₆, hU₅]; omega)
    (fun A hA => by
      simp only [HState.setVar_live]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (by rw [hLρ]; exact hn₆ _ (by omega) (by omega)))
    (by simp [hnvρ, show nv ≠ t + 19 by omega]) (by simp [hlvρ, h18])
    (by simp [hnvρ, show nv ≠ t + 19 by omega]) (by simpa using hLEN)
    (by simpa using hRk) fun τ' hτ' => ?_
  set ρ' := ρ.setVar (t + 19) (ρ.var lv + ρ.var (t + 18)) with hρ'
  have h18' : τ'.var (t + 18) = 1 := by
    rw [hτ'.keeps.var _ (by unfold ScanVars; omega)]; simp [hρ', h18]
  have hnv' : τ'.var nv = ls.length := by
    rw [hτ'.keeps.var _ (by unfold ScanVars; omega)]
    simp [hρ', hnvρ, show nv ≠ t + 19 by omega]
  have hRESρ : ρ.arr RES = σ.arr RES := by
    rw [Kρ.arr _ (by unfold LoopArrs; omega), arr₆ _ (nR 8 (by omega)) (nR 9 (by omega))
      (nR 10 (by omega)), hτ.keeps.arr _ (by omega), K₄.arr _ (by omega)]
    simp [hσ₃, nR, nR0]
  have hRESτ' : τ'.arr RES = σ.arr RES := by
    rw [hτ'.keeps.arr _ (by omega)]; simp [hρ', hRESρ]
  refine (copyRes_wp (N := ls.length) (by omega) (by omega) (nR 14 (by omega)) hnv' h18'
    hτ'.rk (by rw [hRESτ', hRESv])).mono fun c₃ τ'' ⟨hc₃, hRESf, K'', hL'', hU''⟩ => ?_
  have Kall : Keeps (fun x => t ≤ x ∧ x ≤ t + 19) (fun B => B = RES ∨ a ≤ B ∧ B ≤ a + 19)
      σ τ'' :=
    ((((((((((((Keeps.refl σ).alloc (Or.inr ⟨le_rfl, by omega⟩) _).alloc
      (Or.inr ⟨by omega, by omega⟩) _).alloc (Or.inr ⟨by omega, by omega⟩) _).trans
      (K₄.mono (fun x h => by unfold ScanVars at h; omega) fun B h => Or.inr (by omega))).trans
      (hτ.keeps.mono (fun x h => by unfold Scratch at h; omega) fun B h => Or.inr (by omega))).alloc
      (Or.inr ⟨by omega, by omega⟩) _).alloc (Or.inr ⟨by omega, by omega⟩) _).alloc
      (Or.inr ⟨by omega, by omega⟩) _).trans
      (Kρ.mono (fun x h => by unfold LoopVars at h; omega)
        fun B h => Or.inr (by unfold LoopArrs at h; omega))).setVar ⟨by omega, le_rfl⟩ _).trans
      (hτ'.keeps.mono (fun x h => by unfold ScanVars at h; omega)
        fun B h => Or.inr (by omega))).trans
      (K''.mono (fun x h => by omega) fun B h => Or.inl h)
  have hw' : ∀ i, i ≤ 19 → (fun B => B = RES ∨ a ≤ B ∧ B ≤ a + 19) (a + i) :=
    fun i hi => Or.inr ⟨by omega, by omega⟩
  have KF := (((((((((((Kall.free (hw' 14 (by omega))).free (hw' 10 (by omega))).free
    (hw' 9 (by omega))).free (hw' 8 (by omega))).free (hw' 6 (by omega))).free
    (hw' 7 (by omega))).free (hw' 4 (by omega))).free (hw' 5 (by omega))).free
    (hw' 3 (by omega))).free (hw' 2 (by omega))).free (hw' 1 (by omega))).free
    (Or.inr ⟨le_rfl, by omega⟩ : (fun B => B = RES ∨ a ≤ B ∧ B ≤ a + 19) a)
  have hFlive : ((((((((((((τ''.free (a + 14)).free (a + 10)).free (a + 9)).free (a + 8)).free
      (a + 6)).free (a + 7)).free (a + 4)).free (a + 5)).free (a + 3)).free (a + 2)).free
      (a + 1)).free a).live = σ.live := by
    simp [hL'', hτ'.live, hρ', hLρ', hL₅]
  have hRESF : ((((((((((((τ''.free (a + 14)).free (a + 10)).free (a + 9)).free (a + 8)).free
      (a + 6)).free (a + 7)).free (a + 4)).free (a + 5)).free (a + 3)).free (a + 2)).free
      (a + 1)).free a).arr RES = tab ls.length (lsRank ls) := by
    simp only [HState.free_arr, nR0, nR 1 (by omega), nR 2 (by omega), nR 3 (by omega),
      nR 4 (by omega), nR 5 (by omega), nR 6 (by omega), nR 7 (by omega), nR 8 (by omega),
      nR 9 (by omega), nR 10 (by omega), nR 14 (by omega), ↓reduceIte, hRESf]
    exact tab_congr fun i hi => (lsRank_eq_rankBy hi).symm
  refine ⟨by omega, ?_, KF, by simpa using hFlive, ?_⟩
  · simpa [nR, nR0] using hRESF
  · simp only [HState.used]
    rw [hFlive]
    refine usedOf_congr fun B hB => ?_
    by_cases hBR : B = RES
    · subst hBR
      rw [hRESF, length_tab, hRESv]
    · rw [KF.arr B fun h => h.elim hBR fun h' => hl B h'.1 h'.2 hB]

end GraphLinear.Routines
