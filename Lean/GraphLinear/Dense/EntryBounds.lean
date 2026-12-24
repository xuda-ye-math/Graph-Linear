import GraphLinear.Dense.Bounds
import GraphLinear.Dense.EntryLocal
import GraphLinear.Linear.Absorb

/-!
# The constants of the dense branch as a routine of the combined algorithm

The dense branch with the local canonization routine `Entry.loc W` is used under one word
condition `κ b(n) ≤ w` and one budget `(n + 2) ^ e` of free cells. This module gives the
explicit constants:

* `Entry.locA A₀ j W` and `Entry.entryA A₀ j W = locA A₀ j W + 8`: a local call on a structure of
  order `k` costs at most `f (locA A₀ j W) j k` operations (`localCost_le_f`), and a residual
  component of order `k` costs at most `f (entryA A₀ j W) j k` (`compCost_le_entry`), so the
  cost bound of the branch is at most `32000 (denseCount (entryA A₀ j W) j G + 1)`
  (`refCost_le_entry`);
* `Entry.words_of_le`: the word conditions of the branch hold on words of `w` bits when
  `κ b(n) ≤ w` for some `κ ≥ 34`;
* `Entry.cells_le`: the free cells of the branch, `300 (n + m + 1) + n² + locCells n`, are at
  most `(n + 2) ^ 13`, and `Entry.block_le`: so are the `13 n + b(n) + 3` cells of its block.
-/

namespace GraphLinear.Dense.Entry

open Machine Routines.Local Scales Input
open scoped Classical

variable {n : ℕ}

/-! ### The cost -/

/-- The constant of the canonization bound that covers one local call: a call on a structure
of order `k` canonizes a gadget of at most `27 (k + 1)⁴` vertices within `f A₀ j` and spends
at most `18009 (k + 1)⁸ + regBound W + 139` further operations. -/
def locA (A₀ j : ℕ) (W : Program) : ℕ :=
  Nat.clog 2 (Program.regBound W + 18149) + (A₀ * 9 ^ j + 8)

/-- The constant of the canonization bound that covers one residual component. -/
def entryA (A₀ j : ℕ) (W : Program) : ℕ := locA A₀ j W + 8

/-- A local call on a structure of order `k` costs at most `f (locA A₀ j W) j k`. -/
theorem localCost_le_f (A₀ : ℕ) {j : ℕ} (hj : 1 ≤ j) (W : Program) (k : ℕ) :
    localCost A₀ j W k ≤ f (locA A₀ j W) j k := by
  refine (localCost_le A₀ j W k).trans ?_
  have h1 : f A₀ j (27 * (k + 1) ^ 4) ≤ f (A₀ * 9 ^ j) j k := by
    refine (Linear.f_mul_pow_le A₀ j 27 4 k).trans (f_mono_A j k (Nat.mul_le_mul_left _ ?_))
    refine Nat.pow_le_pow_left ?_ j
    have h : Nat.clog 2 (27 + 2) ≤ 5 := Nat.clog_le_of_le_pow (by norm_num)
    omega
  have h2 : (k + 1) ^ 8 ≤ f 8 j k :=
    (Nat.pow_le_pow_left (by omega) 8).trans (add_two_pow_le_f 8 k hj)
  have h3 : Program.regBound W + 18149 ≤ f (Nat.clog 2 (Program.regBound W + 18149)) j k :=
    Linear.le_f_clog _ j k
  have h4 := one_le_f (A₀ * 9 ^ j) j k
  have h5 := one_le_f 8 j k
  rw [locA, ← f_mul_f, ← f_mul_f]
  set x := f (A₀ * 9 ^ j) j k
  set y := f 8 j k
  set R := Program.regBound W
  calc 18009 * (k + 1) ^ 8 + f A₀ j (27 * (k + 1) ^ 4) + R + 139
      ≤ 18009 * y + x + R + 139 := by omega
    _ ≤ (R + 18149) * (x * y) := by
        have hx : x ≤ x * y := Nat.le_mul_of_pos_right x h5
        have hy : y ≤ x * y := Nat.le_mul_of_pos_left y h4
        have hp : 1 ≤ x * y := h4.trans hx
        nlinarith [Nat.mul_le_mul_left R hp]
    _ ≤ f (Nat.clog 2 (R + 18149)) j k * (x * y) := Nat.mul_le_mul_right _ h3

/-- A residual component of order `k`, with its local call, costs at most
`f (entryA A₀ j W) j k`. -/
theorem compCost_le_entry (A₀ : ℕ) {j : ℕ} (hj : 1 ≤ j) (W : Program) (k : ℕ) :
    compCost (localCost A₀ j W) k ≤ f (entryA A₀ j W) j k :=
  compCost_le_f hj (localCost_le_f A₀ hj W) k

/-- The cost bound of the branch on `G`, and of the comparison of every second graph with `G`,
in the counted cost of the second procedure with the constant `entryA A₀ j W`. -/
theorem refCost_le_entry (A₀ : ℕ) {j : ℕ} (hj : 1 ≤ j) (W : Program) (G : Graph n) :
    refCost (compCost (localCost A₀ j W)) (refOf G) n (edgeCount G) ≤
      32000 * (Components.denseCount (entryA A₀ j W) j G + 1) :=
  refCost_le_denseCount (compCost_le_entry A₀ hj W) G

/-! ### The word length and the cells -/

/-- The word conditions of the branch hold on words of `w` bits when `κ b(n) ≤ w` for some
`κ ≥ 34`. -/
theorem words_of_le {κ w : ℕ} (hκ : 34 ≤ κ) (hw : κ * b n ≤ w) : Words w n := by
  obtain ⟨h1, h2, h3⟩ := words_wordSize hκ n
  have hpow : 2 ^ wordSize κ n ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  exact ⟨h1.trans_le hpow, h2.trans_le hpow, h3.trans_le hpow⟩

/-- The free cells of the branch on a graph of order `n` with `m ≤ n²` edges are at most
`(n + 2) ^ 13`. -/
theorem cells_le {m : ℕ} (hm : m ≤ n * n) :
    300 * (n + m + 1) + n * n + locCells n ≤ (n + 2) ^ 13 := by
  have hN : gadgetOrder n ≤ 27 * (n + 1) ^ 4 := gadgetOrder_le n
  have h1 : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h16 : 16 ≤ (n + 2) ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hn : 8 * n ≤ (n + 2) ^ 4 := by
    calc 8 * n ≤ 2 ^ 3 * (n + 2) := by omega
      _ ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
      _ = (n + 2) ^ 4 := by ring
  have hnn : 4 * (n * n) ≤ (n + 2) ^ 4 := by
    calc 4 * (n * n) ≤ 2 ^ 2 * (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ = (n + 2) ^ 4 := by ring
  have h512 : 512 ≤ (n + 2) ^ 9 :=
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  unfold locCells
  calc 300 * (n + m + 1) + n * n + (8 * gadgetOrder n + 1) ≤ 512 * (n + 2) ^ 4 := by omega
    _ ≤ (n + 2) ^ 9 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ h512
    _ = (n + 2) ^ 13 := by ring

/-- The cells of the block of the branch are at most `(n + 2) ^ 13`. -/
theorem block_le (n : ℕ) : 13 * n + b n + 3 ≤ (n + 2) ^ 13 := by
  have hb : b n ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have h : 300 * (n + 0 + 1) + n * n + locCells n ≤ (n + 2) ^ 13 := cells_le (Nat.zero_le _)
  omega

end GraphLinear.Dense.Entry
