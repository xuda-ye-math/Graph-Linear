import GraphLinear.Routines.SortWithinSpec
import GraphLinear.Routines.ListPosition
import GraphLinear.Routines.Radix

/-!
# Sorting every list of a family on the word RAM

`sortWithinBody` sorts every list of a family of `N` lists of total length `L` with entries
below `M`, stored as the offsets `OFF` and the concatenation `E`: it writes the concatenation of
the sorted lists `(ls.map Lists.msetSort).flatten` into an array `OUTE` of length `L` given by
the caller, in exactly `55 L + 19 N + 7 M + 42` operations, allocations and zero-fillings
included (`sortWithinBody_wp`). It computes the list of every entry (`setupPass`), sorts all
entries by value and then by list with two counting sorts (`radix2Prog`), and reads the values
in that order (`gatherPass`). It uses the variables `t, …, t + 11` and the arrays
`a, …, a + 7`, and frees its arrays before it ends.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- One round of `gatherPass`: `OUTE[j] := E[SRT[j]]`. -/
def gatherRound (t lv E SRT OUTE : ℕ) : Stmt :=
  .seq (.load (t + 3) SRT t) <| .seq (.load (t + 4) E (t + 3)) <|
    .seq (.store OUTE t (t + 4)) <| .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t lv)

/-- Read the values in the order of `SRT`. -/
def gatherPass (t lv E SRT OUTE : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t lv)
    (.loop (t + 1) (gatherRound t lv E SRT OUTE))

theorem gatherPass_core {t lv E SRT OUTE L : ℕ} {srt : List ℕ} {v : ℕ → ℕ}
    (hsrt : srt.length = L) (hs : ∀ e ∈ srt, e < L) (hw : L + 1 < 2 ^ w)
    (hlv : lv < t ∨ t + 4 < lv) (hOE : OUTE ≠ E) (hOS : OUTE ≠ SRT) {σ : HState}
    (h0 : σ.var lv = L) (hS : σ.arr SRT = srt) (hE : σ.arr E = tab L v)
    (hO : (σ.arr OUTE).length = L) :
    WP w (gatherPass t lv E SRT OUTE) (fun c σ' => c = 6 * L + 4 ∧
      σ'.arr OUTE = srt.map v) σ := by
  have n0 : lv ≠ t := by omega
  have n1 : lv ≠ t + 1 := by omega
  have n2 : lv ≠ t + 2 := by omega
  have n3 : lv ≠ t + 3 := by omega
  have n4 : lv ≠ t + 4 := by omega
  set o₀ : ℕ → ℕ := fun j => (σ.arr OUTE)[j]?.getD 0
  wp_simp [gatherPass, h0, n0, n2]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const L (fun j τ => τ.var t = j ∧
      τ.var (t + 1) = (if j < L then 1 else 0) ∧ τ.var lv = L ∧ τ.var (t + 2) = 1 ∧
      τ.arr SRT = srt ∧ τ.arr E = tab L v ∧
      τ.arr OUTE = tab L (fun i => if i < j then v (srt[i]?.getD 0) else o₀ i)) 5 ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro j τ hj ⟨ht, h1, h0, h2, hS, hE, hO⟩
    have hx : srt[j]?.getD 0 < L := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hs _ (List.getElem_mem _)
    wp_simp [gatherRound, ht, h0, h2, hS, hE, hO, n0, n1, n3, n4, hOE, hOS, hOE.symm,
      hOS.symm, getD_tab _ hx, length_tab, set_tab]
    refine ⟨by omega, hx, hj, by omega, by split_ifs <;> omega, tab_congr fun i _ => ?_⟩
    rw [Function.update_apply]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> omega
  · rintro τ ⟨-, -, -, -, -, -, hO⟩
    refine ⟨by ring, hO.trans ?_⟩
    refine List.ext_getElem (by simp [hsrt]) fun i h₁ h₂ => ?_
    simp only [length_tab] at h₁
    simp [tab, h₁, List.getElem?_eq_getElem (show i < srt.length by omega)]
  · simp [h0, hS, hE, n0, n1, n2]
    exact eq_tab hO

theorem gatherPass_wp {t lv E SRT OUTE L : ℕ} {srt : List ℕ} {v : ℕ → ℕ}
    (hsrt : srt.length = L) (hs : ∀ e ∈ srt, e < L) (hw : L + 1 < 2 ^ w)
    (hlv : lv < t ∨ t + 4 < lv) (hOE : OUTE ≠ E) (hOS : OUTE ≠ SRT) {σ : HState}
    (h0 : σ.var lv = L) (hS : σ.arr SRT = srt) (hE : σ.arr E = tab L v)
    (hO : (σ.arr OUTE).length = L) :
    WP w (gatherPass t lv E SRT OUTE) (fun c σ' => c = 6 * L + 4 ∧ σ'.arr OUTE = srt.map v ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 4) (fun B => B = OUTE) σ σ' ∧ σ'.live = σ.live ∧
      σ'.used = σ.used) σ :=
  (((gatherPass_core hsrt hs hw hlv hOE hOS h0 hS hE hO).frame').used_frame
    fun B _ => by simp [gatherPass, gatherRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hO'⟩, hf⟩, hu⟩ => ⟨hc, hO', hf.keeps (fun x h => by
        simp only [gatherPass, gatherRound, Stmt.Assigns, false_or] at h; omega)
      (fun B h => by
        simp only [gatherPass, gatherRound, Stmt.Writes, false_or, or_false] at h; exact h)
      (by simp [gatherPass, gatherRound, Stmt.Reads])
      (by simp [gatherPass, gatherRound, Stmt.Prints])
      (by simp [gatherPass, gatherRound, Stmt.Moves]), hf.live, hu⟩

/-- Sort every list of a family, into the array `OUTE`. -/
def sortWithinBody (t nv lv mv OFF E a OUTE : ℕ) : Stmt :=
  .scope a lv <| .scope (a + 1) lv <| .scope (a + 2) nv <|
    .seq (setupPass t nv OFF a (a + 1) (a + 2)) <|
    radix2Prog t lv nv mv a E (a + 3) (a + 4) (a + 5) (a + 6) (a + 7)
      (gatherPass t lv E (a + 7) OUTE)

theorem sortWithinBody_wp {t nv lv mv OFF E a OUTE M : ℕ} {ls : List (List ℕ)}
    (hM : ∀ l ∈ ls, ∀ x ∈ l, x < M) (hnv : nv < t ∨ t + 11 < nv) (hlv : lv < t ∨ t + 11 < lv)
    (hmv : mv < t ∨ t + 11 < mv) (hOFF : OFF < a ∨ a + 7 < OFF) (hE : E < a ∨ a + 7 < E)
    (hOUT : OUTE < a ∨ a + 7 < OUTE) (hOE : OUTE ≠ E) {σ : HState}
    (hl : ∀ B, a ≤ B → B ≤ a + 7 → B ∉ σ.live)
    (hcap : σ.used + 8 * (ls.length + ls.flatten.length + M + 1) < 2 ^ w)
    (h0 : σ.var nv = ls.length) (h1 : σ.var lv = ls.flatten.length) (h2 : σ.var mv = M)
    (hOFFv : σ.arr OFF = tab (ls.length + 1) (offs ls)) (hEv : σ.arr E = ls.flatten)
    (hOv : (σ.arr OUTE).length = ls.flatten.length) :
    WP w (sortWithinBody t nv lv mv OFF E a OUTE) (fun c σ' =>
      c = 55 * ls.flatten.length + 19 * ls.length + 7 * M + 42 ∧
      σ'.arr OUTE = (ls.map Lists.msetSort).flatten ∧
      Keeps (fun x => t ≤ x ∧ x ≤ t + 11) (fun B => B = OUTE ∨ a ≤ B ∧ B ≤ a + 7) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ := by
  have hM' := lt_of_mem_family hM
  have hEtab : σ.arr E = tab ls.flatten.length (valOf ls) := hEv.trans (eq_tab rfl)
  have hla := hl a le_rfl (by omega)
  have hla1 := hl (a + 1) (by omega) (by omega)
  have hla2 := hl (a + 2) (by omega) (by omega)
  wp_simp [sortWithinBody, h0, h1, hla, HState.used_alloc]
  rw [HState.used_alloc _ (by simp [hla1]), HState.used_alloc _ hla]
  refine ⟨by omega, hla1, by omega, hla2, by omega, ?_⟩
  set σ₃ := ((σ.alloc a ls.flatten.length).alloc (a + 1) ls.flatten.length).alloc (a + 2)
    ls.length with hσ₃
  have hL₃ : σ₃.live = (a + 2) :: (a + 1) :: a :: σ.live := by simp [hσ₃]
  have hU₃ : σ₃.used = σ.used + ls.flatten.length + ls.flatten.length + ls.length := by
    rw [hσ₃, HState.used_alloc _ (by simp [hla2]), HState.used_alloc _ (by simp [hla1]),
      HState.used_alloc _ hla]
  have nO : ∀ i, i ≤ 7 → OFF ≠ a + i := fun i hi => by omega
  have nE : ∀ i, i ≤ 7 → E ≠ a + i := fun i hi => by omega
  have nU : ∀ i, i ≤ 7 → OUTE ≠ a + i := fun i hi => by omega
  have nO0 : OFF ≠ a := by omega
  have nE0 : E ≠ a := by omega
  have nU0 : OUTE ≠ a := by omega
  have hOFF₃ : σ₃.arr OFF = tab (ls.length + 1) (offs ls) := by
    simp [hσ₃, nO, nO0, hOFFv]
  have hE₃ : σ₃.arr E = tab ls.flatten.length (valOf ls) := by
    simp only [hσ₃, HState.alloc_arr]
    simp [nE, nE0, hEtab]
  have hnv₃ : σ₃.var nv = ls.length := by simp [hσ₃, h0]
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
    (K₁ := ls.length) (K₂ := M) (k₁ := lstOf ls) (k₂ := valOf ls)
    (fun i hi => ⟨hi, lstOf_lt (by rw [length_ents]; exact hi), hM' i hi⟩) (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp [nE]) (by rw [hU₄, hU₃]; omega)
    (fun A hA => by
      rw [hL₄']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      simp only [List.mem_cons, not_or]
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by omega, by omega, hl _ (by omega) (by omega)⟩)
    hlv₄ hnv₄ hmv₄ hLST hE₄ fun τ hτ => ?_
  have v₅ : ∀ x, ¬ (t ≤ x ∧ x ≤ t + 11) → τ.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold Scratch; omega), v₄ x hx]
  have hτE : τ.arr E = tab ls.flatten.length (valOf ls) := by
    rw [hτ.keeps.arr _ (by omega)]; exact hE₄
  have hτO : (τ.arr OUTE).length = ls.flatten.length := by
    rw [hτ.keeps.arr _ (by omega), K₄.arr _ (by omega)]
    simp only [hσ₃, HState.alloc_arr]
    simpa [nU, nU0] using hOv
  have hsrt := hτ.out₂
  have hperm : (csort (lstOf ls) ls.length (sortIdx (valOf ls) M ls.flatten.length)).Perm
      (List.range ls.flatten.length) :=
    (csort_perm fun x hx => lstOf_lt (by
      rw [length_ents]; exact List.mem_range.1 ((sortIdx_perm hM').mem_iff.1 hx))).trans
      (sortIdx_perm hM')
  refine (gatherPass_wp (L := ls.flatten.length) (v := valOf ls)
    (by rw [hperm.length_eq, List.length_range]) (fun e he => List.mem_range.1 (hperm.mem_iff.1 he))
    (by omega) (by omega) hOE (nU 7 (by omega)) (by rw [v₅ _ (by omega), h1]) hsrt hτE hτO).mono
    fun c₃ τ' ⟨hc₃, hOUT', K', hL', hU'⟩ => ?_
  have hw' : ∀ i, i ≤ 7 → (fun B => B = OUTE ∨ a ≤ B ∧ B ≤ a + 7) (a + i) :=
    fun i hi => Or.inr ⟨by omega, by omega⟩
  have Kall : Keeps (fun x => t ≤ x ∧ x ≤ t + 11) (fun B => B = OUTE ∨ a ≤ B ∧ B ≤ a + 7)
      σ τ' :=
    (((((Keeps.refl σ).alloc (Or.inr ⟨le_rfl, by omega⟩) _).alloc (hw' 1 (by omega)) _).alloc
      (hw' 2 (by omega)) _).trans
      (K₄.mono (fun x h => by unfold ScanVars at h; omega) fun B h => Or.inr (by omega))).trans
      (hτ.keeps.mono (fun x h => by unfold Scratch at h; omega) fun B h => Or.inr (by omega))
      |>.trans (K'.mono (fun x h => by omega) fun B h => Or.inl h)
  have KF := (((((((Kall.free (hw' 6 (by omega))).free (hw' 7 (by omega))).free
    (hw' 4 (by omega))).free (hw' 5 (by omega))).free (hw' 3 (by omega))).free
    (hw' 2 (by omega))).free (hw' 1 (by omega))).free
    (Or.inr ⟨le_rfl, by omega⟩ : (fun B => B = OUTE ∨ a ≤ B ∧ B ≤ a + 7) a)
  have hFlive : ((((((((τ'.free (a + 6)).free (a + 7)).free (a + 4)).free (a + 5)).free
      (a + 3)).free (a + 2)).free (a + 1)).free a).live = σ.live := by
    simp [hL', hτ.live, hL₄']
  have hOF : ((((((((τ'.free (a + 6)).free (a + 7)).free (a + 4)).free (a + 5)).free
      (a + 3)).free (a + 2)).free (a + 1)).free a).arr OUTE = (ls.map Lists.msetSort).flatten := by
    simp only [HState.free_arr, nU0, nU 1 (by omega), nU 2 (by omega), nU 3 (by omega),
      nU 4 (by omega), nU 5 (by omega), nU 6 (by omega), nU 7 (by omega), ↓reduceIte, hOUT']
    exact map_valOf_csort_lstOf hM'
  refine ⟨by omega, ?_, KF, by simpa using hFlive, ?_⟩
  · simpa [nU, nU0] using hOF
  · simp only [HState.used]
    rw [hFlive]
    refine usedOf_congr fun B hB => ?_
    by_cases hBO : B = OUTE
    · subst hBO
      rw [hOF, ← map_valOf_csort_lstOf hM', List.length_map, hOv]
      exact (hperm.length_eq).trans (List.length_range)
    · rw [KF.arr B fun h => h.elim hBO fun h' => hl B h'.1 h'.2 hB]

end GraphLinear.Routines
