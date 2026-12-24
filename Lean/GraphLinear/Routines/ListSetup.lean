import GraphLinear.Routines.ListRankSpec
import GraphLinear.Routines.RankScan

/-!
# The entries of a family of lists on the word RAM

`setupPass` reads the offsets `OFF = [offs 0, …, offs N]` of a family of `N` lists of total
length `L` and writes, for every entry `e` of the concatenation, its list `LST[e] = lstOf e` and
its position `POS[e] = posOf e`, and for every list its length `LEN[i] = len i`, in exactly
`6 L + 11 N + 4` operations (`setupPass_wp`). It is a loop over the lists with an inner loop over
the entries of each list, and uses the variables `t, …, t + 9`.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ} {ls : List (List ℕ)}

theorem offs_eq_sum {i : ℕ} (hi : i ≤ ls.length) :
    offs ls i = ∑ j ∈ Finset.range i, len ls j := by
  induction i with
  | zero => simp [offs]
  | succ i ih => rw [offs_succ (by omega), ih (by omega), Finset.sum_range_succ]

theorem offs_le {i : ℕ} (hi : i ≤ ls.length) : offs ls i ≤ ls.flatten.length := by
  rw [← offs_length, offs_eq_sum hi, offs_eq_sum le_rfl]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- One round of the inner loop: `e := s + k; LST[e] := i; POS[e] := k; k := k + 1;
f := k < len`. -/
def entryRound (t LST POS : ℕ) : Stmt :=
  .seq (.alu .add (t + 9) (t + 3) (t + 7)) <| .seq (.store LST (t + 9) t) <|
    .seq (.store POS (t + 9) (t + 7)) <| .seq (.alu .add (t + 7) (t + 7) (t + 2))
      (.alu .lt (t + 8) (t + 7) (t + 6))

/-- One round of the outer loop: the offsets and the length of the list `i`, then its
entries. -/
def listRound (t nv OFF LST POS LEN : ℕ) : Stmt :=
  .seq (.load (t + 3) OFF t) <| .seq (.alu .add (t + 4) t (t + 2)) <|
    .seq (.load (t + 5) OFF (t + 4)) <| .seq (.alu .sub (t + 6) (t + 5) (t + 3)) <|
    .seq (.store LEN t (t + 6)) <| .seq (.const (t + 7) 0) <|
    .seq (.alu .lt (t + 8) (t + 7) (t + 6)) <| .seq (.loop (t + 8) (entryRound t LST POS)) <|
    .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- The entries, positions and lengths of a family of lists. -/
def setupPass (t nv OFF LST POS LEN : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv)
    (.loop (t + 1) (listRound t nv OFF LST POS LEN))

theorem setupPass_core {t nv OFF LST POS LEN : ℕ}
    (hw : ls.flatten.length + ls.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 9 < nv)
    (h₁ : LST ≠ OFF) (h₂ : POS ≠ OFF) (h₃ : LEN ≠ OFF) (h₄ : LST ≠ POS) (h₅ : LST ≠ LEN)
    (h₆ : POS ≠ LEN) {σ : HState} (h0 : σ.var nv = ls.length)
    (hOFF : σ.arr OFF = tab (ls.length + 1) (offs ls))
    (hLST : (σ.arr LST).length = ls.flatten.length) (hPOS : (σ.arr POS).length = ls.flatten.length)
    (hLEN : (σ.arr LEN).length = ls.length) :
    WP w (setupPass t nv OFF LST POS LEN) (fun c σ' =>
      c = 6 * ls.flatten.length + 11 * ls.length + 4 ∧
      σ'.arr LST = tab ls.flatten.length (lstOf ls) ∧
      σ'.arr POS = tab ls.flatten.length (posOf ls) ∧ σ'.arr LEN = tab ls.length (len ls)) σ := by
  set L := ls.flatten.length with hL
  set N := ls.length with hN
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n2 : nv ≠ t + 2 := by omega
  have n3 : nv ≠ t + 3 := by omega
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  have n6 : nv ≠ t + 6 := by omega
  have n7 : nv ≠ t + 7 := by omega
  have n8 : nv ≠ t + 8 := by omega
  have n9 : nv ≠ t + 9 := by omega
  have hsum : ∑ i ∈ Finset.range N, len ls i = L := by rw [← offs_eq_sum le_rfl, offs_length]
  set f₁ : ℕ → ℕ := fun e => (σ.arr LST)[e]?.getD 0
  set f₂ : ℕ → ℕ := fun e => (σ.arr POS)[e]?.getD 0
  set f₃ : ℕ → ℕ := fun j => (σ.arr LEN)[j]?.getD 0
  wp_simp [setupPass, h0, n0, n2]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count N (fun i τ => τ.var t = i ∧ τ.var (t + 1) = (if i < N then 1 else 0) ∧
      τ.var nv = N ∧ τ.var (t + 2) = 1 ∧ τ.arr OFF = tab (N + 1) (offs ls) ∧
      τ.arr LST = tab L (fun e => if e < offs ls i then lstOf ls e else f₁ e) ∧
      τ.arr POS = tab L (fun e => if e < offs ls i then posOf ls e else f₂ e) ∧
      τ.arr LEN = tab N (fun j => if j < i then len ls j else f₃ j))
    (fun i => 6 * len ls i + 10) ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨ht, h1, h0, h2, hO, hS, hP, hE⟩
    have hoi := offs_le (ls := ls) (i := i) (by omega)
    have hoi' := offs_le (ls := ls) (i := i + 1) (by omega)
    have hos := offs_succ (ls := ls) (i := i) hi
    wp_simp [listRound, ht, h0, h2, hO, hS, hP, hE, n0, n1, n3, n4, n5, n6, n7, n8, n2,
      getD_tab _ (show i < N + 1 by omega), getD_tab _ (show i + 1 < N + 1 by omega), h₁, h₂, h₃,
      h₁.symm, h₂.symm, h₃.symm, h₄, h₅, h₆, h₄.symm, h₅.symm, h₆.symm, length_tab, set_tab]
    rw [hos, Nat.add_sub_cancel_left]
    refine ⟨by omega, by omega, by omega, by omega, hi, by split_ifs <;> omega, ?_⟩
    refine wp_loop_count_const (len ls i) (fun k ρ => ρ.var t = i ∧ ρ.var (t + 2) = 1 ∧
        ρ.var nv = N ∧ ρ.var (t + 3) = offs ls i ∧ ρ.var (t + 6) = len ls i ∧ ρ.var (t + 7) = k ∧
        ρ.var (t + 8) = (if k < len ls i then 1 else 0) ∧ ρ.arr OFF = tab (N + 1) (offs ls) ∧
        ρ.arr LST = tab L (fun e => if e < offs ls i + k then lstOf ls e else f₁ e) ∧
        ρ.arr POS = tab L (fun e => if e < offs ls i + k then posOf ls e else f₂ e) ∧
        ρ.arr LEN = tab N (fun j => if j < i + 1 then len ls j else f₃ j)) 5 ?_ ?_ ?_ ?_
    · rintro k ρ hk ⟨-, -, -, -, -, -, h8, -⟩
      rw [h8]; split_ifs <;> simp <;> omega
    · rintro k ρ hk ⟨rt, r2, r0, r3, r6, r7, r8, rO, rS, rP, rE⟩
      wp_simp [entryRound, rt, r2, r0, r3, r6, r7, rO, rS, rP, rE, n0, n1, n3, n4, n5, n6, n7,
        n8, n9, h₁, h₂, h₃, h₄, h₅, h₆, h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm,
        length_tab, set_tab, show t + 9 ≠ t + 3 by omega]
      refine ⟨by omega, by omega, by omega, by omega, by split_ifs <;> omega, ?_, ?_⟩
      · refine tab_congr fun e _ => ?_
        rw [Function.update_apply]
        by_cases he : e = offs ls i + k
        · subst he; simp [lstOf_offs hi hk]
        · simp only [he, ↓reduceIte]
          split_ifs <;> omega
      · refine tab_congr fun e _ => ?_
        rw [Function.update_apply]
        by_cases he : e = offs ls i + k
        · subst he; simp [posOf_offs hi hk]
        · simp only [he, ↓reduceIte]
          split_ifs <;> omega
    · rintro ρ ⟨rt, r2, r0, -, -, -, -, rO, rS, rP, rE⟩
      refine ⟨by omega, by split_ifs <;> omega, by ring, by omega, by simp [rt, r2, r0], r0, r2,
        rO, rS, rP, rE⟩
    · wp_simp [ht, h2, h0, hO, hS, hP, hE, n0, n2, n3, n4, n5, n6, n7, n8, h₁, h₂, h₃, h₄, h₅, h₆,
        h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm, set_tab]
      refine tab_congr fun j _ => ?_
      rw [Function.update_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, ↓reduceIte]
        split_ifs <;> omega
  · rintro τ ⟨-, -, -, -, -, hS, hP, hE⟩
    have hs' : ∑ x ∈ Finset.range N, (6 * len ls x + 10) = 6 * L + 10 * N := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hs']
      simp
      omega
    · rw [hS, offs_length, ← hL]; exact tab_congr fun e he => by simp only [he, ↓reduceIte]
    · rw [hP, offs_length, ← hL]; exact tab_congr fun e he => by simp only [he, ↓reduceIte]
    · exact hE.trans (tab_congr fun j hj => by simp only [hj, ↓reduceIte])
  · wp_simp [h0, n0, n1, n2, hOFF]
    have o0 : offs ls 0 = 0 := by simp [offs]
    simp only [o0, Nat.not_lt_zero, ↓reduceIte]
    exact ⟨eq_tab hLST, eq_tab hPOS, eq_tab hLEN⟩

theorem setupPass_wp {t nv OFF LST POS LEN : ℕ}
    (hw : ls.flatten.length + ls.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 9 < nv)
    (h₁ : LST ≠ OFF) (h₂ : POS ≠ OFF) (h₃ : LEN ≠ OFF) (h₄ : LST ≠ POS) (h₅ : LST ≠ LEN)
    (h₆ : POS ≠ LEN) {σ : HState} (h0 : σ.var nv = ls.length)
    (hOFF : σ.arr OFF = tab (ls.length + 1) (offs ls))
    (hLST : (σ.arr LST).length = ls.flatten.length) (hPOS : (σ.arr POS).length = ls.flatten.length)
    (hLEN : (σ.arr LEN).length = ls.length) :
    WP w (setupPass t nv OFF LST POS LEN) (fun c σ' =>
      c = 6 * ls.flatten.length + 11 * ls.length + 4 ∧
      σ'.arr LST = tab ls.flatten.length (lstOf ls) ∧
      σ'.arr POS = tab ls.flatten.length (posOf ls) ∧ σ'.arr LEN = tab ls.length (len ls) ∧
      Keeps (ScanVars t) (fun B => B = LST ∨ B = POS ∨ B = LEN) σ σ' ∧ σ'.live = σ.live ∧
      σ'.used = σ.used) σ :=
  (((setupPass_core hw hnv h₁ h₂ h₃ h₄ h₅ h₆ h0 hOFF hLST hPOS hLEN).frame').used_frame
    fun B _ => by simp [setupPass, listRound, entryRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS, hP, hE⟩, hf⟩, hu⟩ => ⟨hc, hS, hP, hE, hf.keeps (fun x h => by
        simp only [setupPass, listRound, entryRound, Stmt.Assigns, false_or] at h
        unfold ScanVars; omega)
      (fun B h => by
        simp only [setupPass, listRound, entryRound, Stmt.Writes, false_or, or_false] at h
        tauto)
      (by simp [setupPass, listRound, entryRound, Stmt.Reads])
      (by simp [setupPass, listRound, entryRound, Stmt.Prints])
      (by simp [setupPass, listRound, entryRound, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Routines
