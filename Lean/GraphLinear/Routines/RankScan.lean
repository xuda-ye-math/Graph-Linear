import GraphLinear.Routines.RankSpec
import GraphLinear.Routines.CountingSortRun
import Mathlib.Data.List.GetD

/-!
# Dense ranks of a sorted array on the word RAM

`scanPass` reads the items `x` of an array `S` sorted by the pair of keys `(A₁[x], A₂[x])` in
lexicographic order and writes the dense rank of every item, `rankBy` of
`GraphLinear.Routines.RankSpec`, into the array `RK` at the index `x`: the rank counter starts
at `0` and grows by one whenever the pair of keys differs from the pair of the previous item.
The pass costs exactly `16 n + 6` operations for `n` items (`scanPass_wp`). A single key is the
case `A₁ = A₂` (`rankBy_diag`).

The pass uses the variables `t, …, t + 11` (`ScanVars t`): `t` the index, `t + 1` the loop
flag, `t + 2` the constant one, `t + 3` the item, `t + 4`, `t + 5` its keys, `t + 6`, `t + 7`
the keys of the previous item, `t + 8` the rank, `t + 9`, `t + 10` comparisons and `t + 11`
the flag "not the first item". The number of items is read from a variable `nv`.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- The variables `t, …, t + 11` of the rank scan. -/
def ScanVars (t x : ℕ) : Prop := t ≤ x ∧ x ≤ t + 11

theorem ScanVars.of_scratch {t x : ℕ} (h : Scratch t x) : ScanVars t x := ⟨h.1, by
  have := h.2; omega⟩

/-- One round of the scan: load the item and its keys, compare them with the previous keys,
advance the rank if they differ (except at the first item), store the rank, and remember the
keys. -/
def scanRound (t nv S A₁ A₂ RK : ℕ) : Stmt :=
  .seq (.load (t + 3) S t) <| .seq (.load (t + 4) A₁ (t + 3)) <|
    .seq (.load (t + 5) A₂ (t + 3)) <| .seq (.alu .eq (t + 9) (t + 4) (t + 6)) <|
    .seq (.alu .eq (t + 10) (t + 5) (t + 7)) <| .seq (.alu .mul (t + 9) (t + 9) (t + 10)) <|
    .seq (.alu .sub (t + 9) (t + 2) (t + 9)) <| .seq (.alu .mul (t + 9) (t + 9) (t + 11)) <|
    .seq (.alu .add (t + 8) (t + 8) (t + 9)) <| .seq (.store RK (t + 3) (t + 8)) <|
    .seq (.alu .mul (t + 6) (t + 4) (t + 2)) <| .seq (.alu .mul (t + 7) (t + 5) (t + 2)) <|
    .seq (.const (t + 11) 1) <| .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- The rank scan over the `n` items of `S`. -/
def scanPass (t nv S A₁ A₂ RK : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const (t + 11) 0) <| .seq (.const (t + 8) 0) <|
    .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv) (.loop (t + 1) (scanRound t nv S A₁ A₂ RK))

/-- The increment of the rank counter. -/
theorem step_eq {a b a' b' : ℕ} :
    (1 - (if a = a' then 1 else 0) * (if b = b' then 1 else 0)) * 1 =
      if toLex (a, b) = toLex (a', b') then 0 else 1 := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

theorem scanPass_core {t nv S A₁ A₂ RK m m' : ℕ} {a₁ a₂ rk₀ : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m ∧ x < m' ∧ a₁ x < 2 ^ w ∧ a₂ x < 2 ^ w)
    (hs : l.Pairwise fun x y => toLex (a₁ x, a₂ x) ≤ toLex (a₁ y, a₂ y))
    (hw : l.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 11 < nv)
    (hRS : RK ≠ S) (hR₁ : RK ≠ A₁) (hR₂ : RK ≠ A₂) {σ : HState}
    (h0 : σ.var nv = l.length) (hS : σ.arr S = l) (hA₁ : σ.arr A₁ = tab m a₁)
    (hA₂ : σ.arr A₂ = tab m a₂) (hRK : σ.arr RK = tab m' rk₀) :
    WP w (scanPass t nv S A₁ A₂ RK) (fun c σ' => c = 16 * l.length + 6 ∧
      σ'.arr RK = tab m' (fun x => if x ∈ l then rankBy (fun x => toLex (a₁ x, a₂ x)) l x
        else rk₀ x) ∧ σ'.var (t + 2) = 1) σ := by
  set key : ℕ → ℕ ×ₗ ℕ := fun x => toLex (a₁ x, a₂ x) with hkey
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
  have n10 : nv ≠ t + 10 := by omega
  have n11 : nv ≠ t + 11 := by omega
  wp_simp [scanPass, h0, n0, n2, n8, n11]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const l.length (fun i τ => τ.var t = i ∧
      τ.var (t + 1) = (if i < l.length then 1 else 0) ∧ τ.var nv = l.length ∧
      τ.var (t + 2) = 1 ∧ τ.arr S = l ∧ τ.arr A₁ = tab m a₁ ∧ τ.arr A₂ = tab m a₂ ∧
      τ.arr RK = tab m' (fun x => if x ∈ l.take i then rankBy key l x else rk₀ x) ∧
      ((i = 0 ∧ τ.var (t + 11) = 0 ∧ τ.var (t + 8) = 0) ∨
        (0 < i ∧ τ.var (t + 11) = 1 ∧ τ.var (t + 8) = rankBy key l (l.getD (i - 1) 0) ∧
          τ.var (t + 6) = a₁ (l.getD (i - 1) 0) ∧ τ.var (t + 7) = a₂ (l.getD (i - 1) 0))))
    15 ?_ ?_ ?_ ?_
  · rintro i τ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i τ hi ⟨ht, h1, h0, h2, hS, hA₁, hA₂, hRK, hprev⟩
    obtain ⟨hxm, hxm', hw₁, hw₂⟩ := hl l[i] (List.getElem_mem hi)
    have hr : rankBy key l l[i] < l.length := rankBy_lt_length (List.getElem_mem hi)
    -- the new rank counter and the new rank array
    have hnew : ∀ v : ℕ, (1 - (if a₁ l[i] = τ.var (t + 6) then 1 else 0) *
        (if a₂ l[i] = τ.var (t + 7) then 1 else 0)) * τ.var (t + 11) + τ.var (t + 8) = v →
        v = rankBy key l l[i] := by
      intro v hv
      rcases hprev with ⟨rfl, g, r⟩ | ⟨hi0, g, r, p₁, p₂⟩
      · rw [g, r] at hv
        simp only [Nat.mul_zero, Nat.zero_add] at hv
        rw [← hv]
        exact (rankBy_zero (hs.imp fun h => h) (by omega)).symm
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : l.getD j 0 = l[j] := List.getD_eq_getElem _ _ (by omega)
        rw [Nat.add_sub_cancel, hj] at r p₁ p₂
        rw [g, r, p₁, p₂, step_eq] at hv
        rw [← hv, rankBy_succ (hs.imp fun h => h) hi, Nat.add_comm]
    wp_simp [scanRound, ht, h0, h2, hS, hA₁, hA₂, hRK, n0, n1, n3, n4, n5, n6, n7, n8, n9, n10,
      n11, hRS, hR₁, hR₂, hRS.symm, hR₁.symm, hR₂.symm, List.getElem?_eq_getElem hi,
      getD_tab _ hxm, length_tab, set_tab]
    have hsum := hnew _ rfl
    have htake : l.take (i + 1) = l.take i ++ [l[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hgd : l.getD (i + 1 - 1) 0 = l[i] := by
      rw [Nat.add_sub_cancel]; exact List.getD_eq_getElem _ _ hi
    have hg : τ.var (t + 11) ≤ 1 := by rcases hprev with ⟨-, g, -⟩ | ⟨-, g, -⟩ <;> omega
    refine ⟨hi, hxm, hxm, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by rw [Nat.add_comm, hsum]; omega, hxm',
      by omega, by omega, by omega, by omega, by split_ifs <;> omega,
      tab_congr fun x _ => ?_, Or.inr ⟨by omega, by rw [Nat.add_comm, hsum, hgd],
        by rw [hgd]; ring, by rw [hgd]; ring⟩⟩
    rw [Function.update_apply, htake]
    by_cases hx : x = l[i]
    · subst hx
      simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
      rw [Nat.add_comm, hsum]
    · simp only [hx, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
  · rintro τ ⟨-, -, -, h2, -, -, -, hRK, -⟩
    refine ⟨by ring, ?_, h2⟩
    rwa [List.take_length] at hRK
  · simp [hS, hA₁, hA₂, hRK, n0, n1, n2, n8, n11, h0]

theorem scanPass_wp {t nv S A₁ A₂ RK m m' : ℕ} {a₁ a₂ rk₀ : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m ∧ x < m' ∧ a₁ x < 2 ^ w ∧ a₂ x < 2 ^ w)
    (hs : l.Pairwise fun x y => toLex (a₁ x, a₂ x) ≤ toLex (a₁ y, a₂ y))
    (hw : l.length + 1 < 2 ^ w) (hnv : nv < t ∨ t + 11 < nv)
    (hRS : RK ≠ S) (hR₁ : RK ≠ A₁) (hR₂ : RK ≠ A₂) {σ : HState}
    (h0 : σ.var nv = l.length) (hS : σ.arr S = l) (hA₁ : σ.arr A₁ = tab m a₁)
    (hA₂ : σ.arr A₂ = tab m a₂) (hRK : σ.arr RK = tab m' rk₀) :
    WP w (scanPass t nv S A₁ A₂ RK) (fun c σ' => c = 16 * l.length + 6 ∧
      σ'.arr RK = tab m' (fun x => if x ∈ l then rankBy (fun x => toLex (a₁ x, a₂ x)) l x
        else rk₀ x) ∧ σ'.var (t + 2) = 1 ∧ Keeps (ScanVars t) (fun B => B = RK) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ :=
  (((scanPass_core hl hs hw hnv hRS hR₁ hR₂ h0 hS hA₁ hA₂ hRK).frame').used_frame
    fun B _ => by simp [scanPass, scanRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hR, h2⟩, hf⟩, hu⟩ => ⟨hc, hR, h2, hf.keeps (fun x h => by
        simp only [scanPass, scanRound, Stmt.Assigns, false_or] at h
        unfold ScanVars; omega)
      (fun B h => by
        simp only [scanPass, scanRound, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [scanPass, scanRound, Stmt.Reads]) (by simp [scanPass, scanRound, Stmt.Prints])
      (by simp [scanPass, scanRound, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Routines
