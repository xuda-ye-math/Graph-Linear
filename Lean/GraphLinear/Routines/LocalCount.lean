import GraphLinear.Routines.Keeps
import GraphLinear.Routines.LocalSpec
import GraphLinear.Structured.Loops

/-!
# Counting smaller keys on the word RAM

`countRank t nv KEY R` compares all pairs of the `S` keys `KEY[0], …, KEY[S - 1]`, which may be
arbitrary numbers, and stores in `R[x]` the number `lessCount key S x` of indices `y < S` with
`KEY[y] < KEY[x]`, with no test: the comparison bit is added to the count. It costs exactly
`6 S² + 9 S + 4` operations (`countRank_wp`). The counts are below `S` and order the indices as
the keys do (`lessCount_lt`, `lessCount_lt_iff`), so they serve as small keys for the sorting
routines; this is the compression of `records lem::local_ranks` by comparisons of all pairs of
slots.

The routine uses the variables `t, …, t + 8` (`CountVars t`): `t` the index `x`, `t + 1` the
outer flag, `t + 2` the constant one, `t + 3` the key of `x`, `t + 4` the count, `t + 5` the
index `y`, `t + 6` the inner flag, `t + 7` the key of `y` and `t + 8` the comparison. The number
of keys is read from a variable `nv` outside this window.
-/

namespace GraphLinear.Routines

open Structured

variable {w : ℕ}

/-- The variables of `countRank`. -/
def CountVars (t x : ℕ) : Prop := t ≤ x ∧ x ≤ t + 8

/-- One comparison: `c := c + (KEY[y] < k); y := y + 1; g := y < n`. -/
def cntInner (t nv KEY : ℕ) : Stmt :=
  .seq (.load (t + 7) KEY (t + 5)) <| .seq (.alu .lt (t + 8) (t + 7) (t + 3)) <|
    .seq (.alu .add (t + 4) (t + 4) (t + 8)) <| .seq (.alu .add (t + 5) (t + 5) (t + 2))
      (.alu .lt (t + 6) (t + 5) nv)

/-- The count of one index: `k := KEY[x]`, compare with every key, `R[x] := c`. -/
def cntRound (t nv KEY R : ℕ) : Stmt :=
  .seq (.load (t + 3) KEY t) <| .seq (.const (t + 4) 0) <| .seq (.const (t + 5) 0) <|
    .seq (.alu .lt (t + 6) (t + 5) nv) <| .seq (.loop (t + 6) (cntInner t nv KEY)) <|
      .seq (.store R t (t + 4)) <| .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- `R[x] :=` the number of `y < n` with `KEY[y] < KEY[x]`, for every `x < n`. -/
def countRank (t nv KEY R : ℕ) : Stmt :=
  .seq (.const (t + 2) 1) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv)
    (.loop (t + 1) (cntRound t nv KEY R))

theorem cntLoop_wp {t nv KEY m S x : ℕ} {key : ℕ → ℕ} (hS : S ≤ m) (hw : S + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 8 < nv) {σ : HState} (h0 : σ.var nv = S) (h2 : σ.var (t + 2) = 1)
    (h3 : σ.var (t + 3) = key x) (h4 : σ.var (t + 4) = 0) (h5 : σ.var (t + 5) = 0)
    (h6 : σ.var (t + 6) = if 0 < S then 1 else 0) (hKEY : σ.arr KEY = tab m key) :
    WP w (.loop (t + 6) (cntInner t nv KEY)) (fun c σ' => c = 6 * S + 1 ∧
      σ'.var (t + 4) = lessCount key S x) σ := by
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  have n6 : nv ≠ t + 6 := by omega
  have n7 : nv ≠ t + 7 := by omega
  have n8 : nv ≠ t + 8 := by omega
  refine wp_loop_count_const S (fun y ρ => ρ.var (t + 5) = y ∧
      ρ.var (t + 6) = (if y < S then 1 else 0) ∧ ρ.var (t + 4) = lessCount key y x ∧
      ρ.var (t + 3) = key x ∧ ρ.var nv = S ∧ ρ.var (t + 2) = 1 ∧
      ρ.arr KEY = tab m key) 5 ?_ ?_ ?_ ?_
  · rintro y ρ hy ⟨-, g6, -⟩
    rw [g6]; split_ifs <;> simp <;> omega
  · rintro y ρ hy ⟨g5, g6, g4, g3, g0, g2, gK⟩
    have hc := lessCount_le key y x
    wp_simp [cntInner, g5, g4, g3, g0, g2, gK, n4, n5, n6, n7, n8, getD_tab _ (hy.trans_le hS),
      length_tab]
    refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
      by split_ifs <;> omega, ?_⟩
    rw [lessCount_succ]
  · rintro ρ ⟨-, -, g4, -⟩
    exact ⟨by ring, g4⟩
  · simp [h0, h2, h3, h4, h5, h6]
    exact hKEY

theorem countRank_core {t nv KEY R m S : ℕ} {key : ℕ → ℕ} (hS : S ≤ m) (hw : S + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 8 < nv) (hRK : R ≠ KEY) {σ : HState} (h0 : σ.var nv = S)
    (hKEY : σ.arr KEY = tab m key) (hR : (σ.arr R).length = S) :
    WP w (countRank t nv KEY R) (fun c σ' => c = 6 * S * S + 9 * S + 4 ∧
      σ'.arr R = tab S (lessCount key S)) σ := by
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n2 : nv ≠ t + 2 := by omega
  have n3 : nv ≠ t + 3 := by omega
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  have n6 : nv ≠ t + 6 := by omega
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ → ℕ, σ.arr R = tab S r₀ := ⟨_, eq_tab hR⟩
  wp_simp [countRank, h0, n0, n2]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const S (fun i ρ => ρ.var t = i ∧
      ρ.var (t + 1) = (if i < S then 1 else 0) ∧ ρ.var nv = S ∧ ρ.var (t + 2) = 1 ∧
      ρ.arr KEY = tab m key ∧
      ρ.arr R = tab S (fun x => if x < i then lessCount key S x else r₀ x)) (6 * S + 8) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g1, -⟩
    rw [g1]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨gt, g1, g0, g2, gK, gR⟩
    wp_simp [cntRound, gt, g0, gK, n3, n4, n5, n6, getD_tab _ (hi.trans_le hS), length_tab]
    refine ⟨by omega, by split_ifs <;> omega, ?_⟩
    refine ((cntLoop_wp (x := i) (key := key) hS hw hnv (by simp [g0, n3, n4, n5, n6])
      (by simp [g2]) (by simp) (by simp) (by simp) (by simp) (by simp [gK])).frame').mono
      fun c₁ ρ₁ ⟨⟨hc₁, h4⟩, hf⟩ => ?_
    have m1 : ∀ x, x < t + 3 ∨ t + 8 < x → ρ₁.var x = ρ.var x := fun x hx => by
      rw [hf.var x (by simp [cntInner, Stmt.Assigns]; omega)]
      simp only [HState.setVar_apply]
      split_ifs <;> first | rfl | omega
    have eA : ∀ B, ρ₁.arr B = ρ.arr B := fun B => by
      rw [hf.arr B (by simp [cntInner, Stmt.Writes])]; simp
    have et := m1 t (by omega)
    have e2 := m1 (t + 2) (by omega)
    have e0 := m1 nv (by omega)
    wp_simp [et, e2, e0, eA, gt, g2, g0, gR, gK, h4, length_tab, set_tab, n0, n1, hRK,
      hRK.symm]
    refine ⟨hi, by omega, by split_ifs <;> omega, by rw [hc₁]; ring, tab_congr fun x _ => ?_⟩
    rw [Function.update_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (subst h1; rfl)
  · rintro ρ ⟨-, -, -, -, -, gR⟩
    exact ⟨by ring, gR.trans (tab_congr fun x hx => by simp [hx])⟩
  · simp [h0, hKEY, hr₀, n0, n1, n2]

/-- **Counting smaller keys.** With the keys `KEY[y] = key y` for `y < S ≤ m`, the number `S`
in the variable `nv`, and an array `R` of `S` cells, `countRank` leaves in `R` the counts
`lessCount key S x`, in exactly `6 S² + 9 S + 4` operations; it changes nothing else but the
variables `t, …, t + 8`. -/
theorem countRank_wp {t nv KEY R m S : ℕ} {key : ℕ → ℕ} (hS : S ≤ m) (hw : S + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 8 < nv) (hRK : R ≠ KEY) {σ : HState} (h0 : σ.var nv = S)
    (hKEY : σ.arr KEY = tab m key) (hR : (σ.arr R).length = S) :
    WP w (countRank t nv KEY R) (fun c σ' => c = 6 * S * S + 9 * S + 4 ∧
      σ'.arr R = tab S (lessCount key S) ∧ Keeps (CountVars t) (fun B => B = R) σ σ' ∧
      σ'.live = σ.live ∧ σ'.used = σ.used) σ :=
  (((countRank_core hS hw hnv hRK h0 hKEY hR).frame').used_frame
    fun B _ => by simp [countRank, cntRound, cntInner, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hR⟩, hf⟩, hu⟩ => ⟨hc, hR, hf.keeps (fun x h => by
        simp only [countRank, cntRound, cntInner, Stmt.Assigns, false_or] at h
        unfold CountVars; omega)
      (fun B h => by
        simp only [countRank, cntRound, cntInner, Stmt.Writes, false_or, or_false] at h
        exact h)
      (by simp [countRank, cntRound, cntInner, Stmt.Reads])
      (by simp [countRank, cntRound, cntInner, Stmt.Prints])
      (by simp [countRank, cntRound, cntInner, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Routines
