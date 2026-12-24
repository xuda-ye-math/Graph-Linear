import GraphLinear.Routines.ListSegment
import GraphLinear.Routines.RankScan

/-!
# The passes of one position of the list ranking

Two passes of the step of the ranking of a family of lists at one position, with the arrays
`a, a + 1, …` of the routine (`a` the lists of the entries, `a + 7` the sorted entries, `a + 8`
the ranks of the lists, `a + 9` the entries of the lists at the position, `a + 10` the new ranks,
`a + 11` the lists of the block, `a + 13` the sorted lists of the block), the variables
`t, …, t + 6` and the variables `t + 12` (the start of the block) and `t + 15` (its length):

* `buildPass`: the lists `T[j] = f (srt[S + j])` of the entries of the block and, for each such
  list, its value `X[f e] = v e` (`buildPass_wp`), in `9 n + 4` operations;
* `copyPass`: the new ranks `R[i] := R'[i]` for the lists `i` of the block (`copyPass_wp`), in
  `6 n + 3` operations.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- One round of `buildPass`: `e := srt[S + j]; i := LST[e]; T[j] := i; X[i] := E[e]`. -/
def buildRound (t a E : ℕ) : Stmt :=
  .seq (.alu .add (t + 3) (t + 12) t) <| .seq (.load (t + 4) (a + 7) (t + 3)) <|
    .seq (.load (t + 5) a (t + 4)) <| .seq (.store (a + 11) t (t + 5)) <|
    .seq (.load (t + 6) E (t + 4)) <| .seq (.store (a + 9) (t + 5) (t + 6)) <|
    .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t (t + 15))

/-- The lists of the entries of the block and their values. -/
def buildPass (t a E : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t (t + 15))
    (.loop (t + 1) (buildRound t a E))

theorem take_succ_getD' {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.getD_eq_getElem _ _ hj]

theorem buildPass_core {t a E L N S n : ℕ} {srt : List ℕ} {f v g x₀ : ℕ → ℕ}
    (hsrt : srt.length = L) (hS : S + n ≤ L) (hf : ∀ e ∈ srt, e < L ∧ f e < N)
    (hv : ∀ e ∈ (srt.drop S).take n, v e = g (f e)) (hw : L + 1 < 2 ^ w)
    (hE₉ : E ≠ a + 9) (hE₁₁ : E ≠ a + 11) {σ : HState} (h12 : σ.var (t + 12) = S)
    (h15 : σ.var (t + 15) = n) (hSRT : σ.arr (a + 7) = srt) (hLST : σ.arr a = tab L f)
    (hE : σ.arr E = tab L v) (hT : (σ.arr (a + 11)).length = n) (hX : σ.arr (a + 9) = tab N x₀) :
    WP w (buildPass t a E) (fun c σ' => c = 9 * n + 4 ∧
      σ'.arr (a + 11) = ((srt.drop S).take n).map f ∧
      σ'.arr (a + 9) = tab N (fun i => if i ∈ ((srt.drop S).take n).map f then g i else x₀ i) ∧
      σ'.var (t + 2) = 1) σ := by
  set seg := (srt.drop S).take n with hseg
  have hlen : seg.length = n := by simp [hseg, hsrt]; omega
  have hgd : ∀ j < n, seg[j]?.getD 0 = srt[S + j]?.getD 0 := fun j hj => by
    rw [hseg, List.getElem?_take]
    simp only [hj, ↓reduceIte]
    rw [List.getElem?_drop]
  have hmem : ∀ j < n, srt[S + j]?.getD 0 ∈ seg := fun j hj => by
    rw [← hgd j hj, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  set T₀ : ℕ → ℕ := fun j => (σ.arr (a + 11))[j]?.getD 0
  wp_simp [buildPass, h15]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const n (fun j τ => τ.var t = j ∧
      τ.var (t + 1) = (if j < n then 1 else 0) ∧ τ.var (t + 2) = 1 ∧ τ.var (t + 12) = S ∧
      τ.var (t + 15) = n ∧ τ.arr (a + 7) = srt ∧ τ.arr a = tab L f ∧ τ.arr E = tab L v ∧
      τ.arr (a + 11) = tab n (fun j' => if j' < j then f (seg[j']?.getD 0) else T₀ j') ∧
      τ.arr (a + 9) = tab N (fun i => if i ∈ (seg.take j).map f then g i else x₀ i)) 8 ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro j τ hj ⟨ht, h1, h2, h12, h15, hSRT, hLST, hE, hT, hX⟩
    have hmem' : srt[S + j]?.getD 0 ∈ srt := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨he, hfe⟩ := hf _ hmem'
    wp_simp [buildRound, ht, h2, h12, h15, hSRT, hLST, hE, hT, hX, hE₉, hE₁₁, hE₉.symm,
      hE₁₁.symm, getD_tab _ he, length_tab, set_tab]
    refine ⟨by omega, by omega, he, by omega, he, hfe, by omega, by split_ifs <;> omega,
      tab_congr fun j' _ => ?_, tab_congr fun i _ => ?_⟩
    · rw [Function.update_apply]
      by_cases h : j' = j
      · subst h; simp [hgd j' hj]
      · simp only [h, ↓reduceIte]
        split_ifs <;> omega
    · have hx : seg.take (j + 1) = seg.take j ++ [srt[S + j]?.getD 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          ← hgd j hj, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [Function.update_apply]
      simp only [hx, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton]
      by_cases h : i = f (srt[S + j]?.getD 0)
      · subst h
        simp [hv _ (hmem j hj)]
      · simp [h]
  · rintro τ ⟨-, -, h2, -, -, -, -, -, hT, hX⟩
    refine ⟨by ring, ?_, ?_, h2⟩
    · rw [hT]
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      simp only [length_tab] at h₁
      simp [tab, h₁, List.getElem?_eq_getElem (show j < seg.length by omega)]
    · rw [hX, ← hlen, List.take_length]
  · simp [h12, h15, hSRT, hLST, hE, hX]
    exact eq_tab hT

/-- One round of `copyPass`: `i := O[j]; R[i] := R'[i]`. -/
def copyRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 3) (a + 13) t) <| .seq (.load (t + 4) (a + 10) (t + 3)) <|
    .seq (.store (a + 8) (t + 3) (t + 4)) <| .seq (.alu .add t t (t + 2))
      (.alu .lt (t + 1) t (t + 15))

/-- Copy the new ranks of the lists of the block. -/
def copyPass (t a : ℕ) : Stmt :=
  .seq (.const t 0) <| .seq (.alu .lt (t + 1) t (t + 15)) (.loop (t + 1) (copyRound t a))

theorem copyPass_core {t a N n : ℕ} {l : List ℕ} {r r' : ℕ → ℕ} (hl : ∀ x ∈ l, x < N)
    (hn : l.length = n) (hw : n + 1 < 2 ^ w) {σ : HState} (h15 : σ.var (t + 15) = n)
    (h2 : σ.var (t + 2) = 1) (hO : σ.arr (a + 13) = l) (hR' : σ.arr (a + 10) = tab N r')
    (hR : σ.arr (a + 8) = tab N r) :
    WP w (copyPass t a) (fun c σ' => c = 6 * n + 3 ∧
      σ'.arr (a + 8) = tab N (fun i => if i ∈ l then r' i else r i)) σ := by
  wp_simp [copyPass, h15]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const n (fun j τ => τ.var t = j ∧
      τ.var (t + 1) = (if j < n then 1 else 0) ∧ τ.var (t + 2) = 1 ∧ τ.var (t + 15) = n ∧
      τ.arr (a + 13) = l ∧ τ.arr (a + 10) = tab N r' ∧
      τ.arr (a + 8) = tab N (fun i => if i ∈ l.take j then r' i else r i)) 5 ?_ ?_ ?_ ?_
  · rintro j τ hj ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro j τ hj ⟨ht, h1, h2, h15, hO, hR', hR⟩
    have hx : l[j]?.getD 0 < N := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hl _ (List.getElem_mem _)
    wp_simp [copyRound, ht, h2, h15, hO, hR', hR, getD_tab _ hx, length_tab, set_tab]
    refine ⟨by omega, hx, hx, by omega, by split_ifs <;> omega, tab_congr fun i _ => ?_⟩
    have hx' : l.take (j + 1) = l.take j ++ [l[j]?.getD 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        Option.getD_some]
    rw [Function.update_apply]
    simp only [hx', List.mem_append, List.mem_singleton]
    by_cases h : i = l[j]?.getD 0
    · subst h; simp
    · simp [h]
  · rintro τ ⟨-, -, -, -, -, -, hR⟩
    refine ⟨by ring, ?_⟩
    rw [hR, ← hn, List.take_length]
  · simp [h2, h15, hO, hR', hR]

theorem buildPass_keeps {t a E : ℕ} {σ τ : HState} (hf : Frame (buildPass t a E) σ τ)
    {A : ℕ → Prop} (h₉ : A (a + 9)) (h₁₁ : A (a + 11)) : Keeps (ScanVars t) A σ τ :=
  hf.keeps (fun x h => by
      simp only [buildPass, buildRound, Stmt.Assigns, false_or] at h
      unfold ScanVars; omega)
    (fun B h => by
      simp only [buildPass, buildRound, Stmt.Writes, false_or, or_false] at h
      rcases h with rfl | rfl
      exacts [h₁₁, h₉])
    (by simp [buildPass, buildRound, Stmt.Reads]) (by simp [buildPass, buildRound, Stmt.Prints])
    (by simp [buildPass, buildRound, Stmt.Moves])

theorem copyPass_keeps {t a : ℕ} {σ τ : HState} (hf : Frame (copyPass t a) σ τ)
    {A : ℕ → Prop} (h₈ : A (a + 8)) : Keeps (ScanVars t) A σ τ :=
  hf.keeps (fun x h => by
      simp only [copyPass, copyRound, Stmt.Assigns, false_or] at h
      unfold ScanVars; omega)
    (fun B h => by
      simp only [copyPass, copyRound, Stmt.Writes, false_or, or_false] at h
      exact h ▸ h₈)
    (by simp [copyPass, copyRound, Stmt.Reads]) (by simp [copyPass, copyRound, Stmt.Prints])
    (by simp [copyPass, copyRound, Stmt.Moves])

end GraphLinear.Routines
