import GraphLinear.Dense.Contracts
import GraphLinear.Pilot.LogCells

/-!
# The size test on the word RAM

`sizeTest t v e s zv x` counts the cells of the colouring in the array `s` into a scratch array
`e` of `n` cells, adds up the sizes of the cells `C` with `n < z |C|` and compares the sum with
`n / 10¹⁰` (refinement def::select, the size test `SizeTest c z`).

* `cntLoop`, `cntLoop_wp`: the loop `E[c u] += 1` over the vertices, in `7 n + 3` operations;
* `sum_cellCount_eq`: the sizes of a set of cells add up to the number of their vertices;
* `bigCellMass_eq_sum_range`: the mass of the big cells as a sum over the colours below `n`;
* `massLoop_wp`: the sum of the sizes of the big cells, in `8 n + 3` operations;
* `sizeTest_spec`: the contract `SizeTestSpec`, with the cost `16 n + 13`.
-/

namespace GraphLinear.Dense

open Finset Machine Structured Refine Pilot Routines

variable {w : ℕ}

/-! ### Counting the cells -/

/-- One round of the counting loop: `E[c u] += 1` for the vertex `u` in `v + 21`. -/
def cntBody (t v s E : ℕ) : Stmt :=
  .seq (.load (v + 23) s (v + 21)) <| .seq (.load (v + 24) E (v + 23)) <|
    .seq (.alu .add (v + 24) (v + 24) (t + 4)) (.store E (v + 23) (v + 24))

/-- The counting loop: `E[c u] += 1` for every vertex `u < n`. -/
def cntLoop (t v s E : ℕ) : Stmt := forLoop (v + 21) t (v + 22) (t + 4) (cntBody t v s E)

namespace STest

variable {n : ℕ}

/-- The sizes of the cells of the colours in `S` add up to the number of vertices with a colour
in `S`. -/
theorem sum_cellCount_eq (c : Fin n → ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, cellCount c j = #(univ.filter fun u => c u ∈ S) := by
  symm
  refine (card_eq_sum_card_fiberwise (f := c) (t := S) fun u hu => (mem_filter.1 hu).2).trans
    (sum_congr rfl fun j hj => ?_)
  unfold cellCount
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩

theorem sum_cellCount_le (c : Fin n → ℕ) (S : Finset ℕ) : ∑ j ∈ S, cellCount c j ≤ n :=
  (sum_cellCount_eq c S).trans_le ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem cellCount_eq_card_cell (c : Fin n → ℕ) (j : ℕ) : cellCount c j = #(cell c j) := rfl

/-- The mass of the big cells as a sum over the colours below `n`. -/
theorem bigCellMass_eq_sum_range {c : Fin n → ℕ} (hc : ∀ u, c u < n) (z : ℕ) :
    bigCellMass c z = ∑ j ∈ (range n).filter (fun j => n < z * cellCount c j), cellCount c j := by
  rw [bigCellMass_eq_sum]
  refine sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · obtain ⟨hj, hbig⟩ := mem_filter.1 hj
    obtain ⟨u, -, rfl⟩ := mem_image.1 hj
    exact mem_filter.2 ⟨mem_range.2 (hc u), hbig⟩
  · obtain ⟨-, hbig⟩ := mem_filter.1 hj
    by_contra h0
    refine hj' (mem_filter.2 ⟨?_, hbig⟩)
    obtain ⟨u, hu⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    exact mem_image.2 ⟨u, mem_univ _, (mem_filter.1 hu).2⟩

end STest

open STest

/-- **The counting loop.** With a colouring `c` below `n` in the array `s` and `n` zeros in the
array `E`, the loop leaves the sizes of the cells in `E`, in `7 n + 3` operations. -/
theorem cntLoop_wp {t v s E n : ℕ} {c : Fin n → ℕ} {σ : HState} (hc : ∀ u, c u < n)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hv : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hs : σ.arr s = List.ofFn c) (hsE : s ≠ E) (hE : σ.arr E = List.replicate n 0)
    (hw : n + 1 < 2 ^ w) :
    WP w (cntLoop t v s E) (fun k τ => k ≤ 7 * n + 3 ∧ τ.arr E = tab n (cellCount c)) σ := by
  refine forLoop_wp_const n (fun k ρ => ρ.arr E = tab n (partCount c k) ∧
      ρ.arr s = List.ofFn c) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [cntBody, Stmt.Assigns]) (by simp [cntBody, Stmt.Assigns]; omega)
    (by simp [cntBody, Stmt.Assigns]; omega) hn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨by rw [hE, replicate_eq_tab]; exact tab_congr fun j _ => (partCount_zero c j).symm, hs⟩
    (fun k ρ hk ⟨hE', hs'⟩ hi hlim hone => ?_)
    (fun k ρ hk ⟨hE', _⟩ _ _ _ _ => ⟨by omega, by
      rw [hE']; exact tab_congr fun j _ => partCount_self c j⟩)
  have hck := hc ⟨k, hk⟩
  wp_simp [cntBody, hi, hs', hE', hone, getD_ofFn_col c hk, getD_tab _ hck,
    show v + 24 ≠ v + 23 by omega, show v + 23 ≠ v + 24 by omega,
    show t + 4 ≠ v + 23 by omega, show t + 4 ≠ v + 24 by omega]
  have hp := partCount_le c k (c ⟨k, hk⟩)
  simp only [List.length_ofFn, length_tab, hsE, ↓reduceIte]
  refine ⟨hk, hck, by omega, hck, le_rfl, ?_, trivial⟩
  rw [set_tab]
  refine tab_congr fun j _ => ?_
  rw [partCount_succ c hk, Function.update_apply]
  by_cases h₁ : j = c ⟨k, hk⟩
  · subst h₁
    simp
  · simp [h₁, Ne.symm h₁]

/-! ### The mass of the big cells -/

/-- One round of the loop of the mass: the size `E[k]` of the cell `k` in `v + 24`, added to
the mass in `v + 25` when `n < z E[k]`. -/
def massBody (t v e zv : ℕ) : Stmt :=
  .seq (.load (v + 24) e (v + 21)) <| .seq (.alu .mul (v + 26) zv (v + 24)) <|
    .seq (.alu .lt (v + 27) t (v + 26))
      (.ite (v + 27) (.alu .add (v + 25) (v + 25) (v + 24)) .skip)

/-- The loop of the mass over the colours `k < n`. -/
def massLoop (t v e zv : ℕ) : Stmt := forLoop (v + 21) t (v + 22) (t + 4) (massBody t v e zv)

/-- **The loop of the mass.** With the sizes of the cells of `c` in the array `e`, the scale
`z ≤ n` in the variable `zv` and `0` in `v + 25`, the loop leaves the mass `bigCellMass c z` of
the big cells in `v + 25`, in `8 n + 3` operations. -/
theorem massLoop_wp {t v e zv n z : ℕ} {c : Fin n → ℕ} {σ : HState} (hc : ∀ u, c u < n)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hv : t + 5 ≤ v ∨ v + 200 ≤ t)
    (he : σ.arr e = tab n (cellCount c)) (hzv : σ.var zv = z) (hz : z ≤ n)
    (hzw : zv < v + 20 ∨ v + 40 ≤ zv) (h0 : σ.var (v + 25) = 0) (hw : n * n + 1 < 2 ^ w) :
    WP w (massLoop t v e zv) (fun k τ => k ≤ 8 * n + 3 ∧ τ.var (v + 25) = bigCellMass c z) σ := by
  have hw1 : n + 1 < 2 ^ w := lt_of_le_of_lt (by nlinarith) hw
  refine forLoop_wp_const n (fun k ρ => ρ.arr e = tab n (cellCount c) ∧ ρ.var zv = z ∧
      ρ.var (v + 25) = ∑ j ∈ (range k).filter (fun j => n < z * cellCount c j), cellCount c j) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [massBody, Stmt.Assigns]) (by simp [massBody, Stmt.Assigns]; omega)
    (by simp [massBody, Stmt.Assigns]; omega) hn h1 hw1
    (fun k ρ x ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simp [show zv ≠ v + 21 by omega, h₂],
      by simp [h₃]⟩)
    (fun k ρ x ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simp [show zv ≠ v + 22 by omega, h₂],
      by simp [h₃]⟩)
    ⟨he, hzv, by simp [h0]⟩ (fun k ρ hk ⟨he', hz', hm'⟩ hi hlim hone => ?_)
    (fun k ρ hk ⟨_, _, hm'⟩ _ _ _ _ => ⟨by omega, by rw [hm', bigCellMass_eq_sum_range hc]⟩)
  have hck := cellCount_le c k
  have hzk : z * cellCount c k ≤ n * n := Nat.mul_le_mul hz hck
  have hS := sum_cellCount_le c ((range (k + 1)).filter fun j => n < z * cellCount c j)
  rw [range_add_one, filter_insert] at hS
  wp_simp [massBody, hi, he', hz', hm', hlim, getD_tab _ hk,
    show v + 26 ≠ v + 24 by omega, show v + 27 ≠ v + 24 by omega,
    show v + 27 ≠ v + 26 by omega, show t ≠ v + 24 by omega, show t ≠ v + 26 by omega,
    show zv ≠ v + 24 by omega, show v + 25 ≠ v + 24 by omega, show v + 25 ≠ v + 26 by omega,
    show v + 25 ≠ v + 27 by omega, show zv ≠ v + 26 by omega, show zv ≠ v + 25 by omega,
    show zv ≠ v + 27 by omega]
  refine ⟨by simpa using hk, by omega, by split_ifs <;> omega, ?_⟩
  by_cases hb : n < z * cellCount c k
  · simp only [hb, ↓reduceIte, one_ne_zero] at hS ⊢
    rw [sum_insert (by simp)] at hS
    refine ⟨by omega, le_rfl, ?_⟩
    rw [range_add_one, filter_insert]
    simp only [hb, ↓reduceIte]
    rw [sum_insert (by simp), Nat.add_comm]
  · simp only [hb, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    rw [range_add_one, filter_insert]
    simp only [hb, ↓reduceIte]

/-! ### The size test -/

/-- **The size test** `SizeTest c z` of the colouring in the array `s` at the scale in the
variable `zv`, into the variable `x`: the sizes of the cells into the scratch array `e`, the
mass of the big cells into `v + 25`, and the comparison with `n / 10¹⁰`. -/
def sizeTest (t v e s zv x : ℕ) : Stmt :=
  .seq (.scope e t (.seq (cntLoop t v s e) (.seq (.const (v + 25) 0) (massLoop t v e zv)))) <|
  .seq (.const (v + 28) (10 ^ 10)) <| .seq (.alu .div (v + 29) t (v + 28)) <|
    .seq (.alu .lt (v + 27) (v + 29) (v + 25)) (.ite (v + 27) (.const x 0) (.const x 1))

/-- The size test meets its contract, in `16 n + 13` operations. -/
theorem sizeTest_spec : SizeTestSpec sizeTest := by
  intro w t v e s zv x n z c σ hc hn h1 hv hs hzv hz hzw hxw hse hel hcap hW
  obtain ⟨hW1, hW2, -⟩ := hW
  have hnn : n * n + 1 < 2 ^ w := lt_of_le_of_lt (by nlinarith) hW2
  have core : WP w (sizeTest t v e s zv x) (fun k τ => k ≤ 30 * (n + 1) ∧
      τ.var x = if SizeTest c z then 1 else 0) σ := by
    rw [sizeTest, wp_seq, wp_scope]
    refine ⟨hel, by rw [hn]; omega, ?_⟩
    rw [wp_seq]
    refine ((cntLoop_wp (σ := σ.alloc e (σ.var t)) hc (by simp [hn]) (by simp [h1]) hv
      (by simp [hs, hse]) hse (by simp [hn]) (by omega)).frame').mono
      fun k₁ τ₁ ⟨⟨hk₁, hE₁⟩, hf₁⟩ => ?_
    have hn₁ : τ₁.var t = n := by
      rw [hf₁.var t (by simp [cntLoop, forLoop, cntBody, Stmt.Assigns]; omega)]; simp [hn]
    have h1₁ : τ₁.var (t + 4) = 1 := by
      rw [hf₁.var _ (by simp [cntLoop, forLoop, cntBody, Stmt.Assigns]; omega)]; simp [h1]
    have hz₁ : τ₁.var zv = z := by
      rw [hf₁.var _ (by simp [cntLoop, forLoop, cntBody, Stmt.Assigns]; omega)]; simp [hzv]
    rw [wp_seq, wp_const]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    refine (massLoop_wp (σ := τ₁.setVar (v + 25) 0) hc (by simp [hn₁, show t ≠ v + 25 by omega])
      (by simp [h1₁]; omega) hv (by simpa using hE₁)
      (by simp [hz₁, show zv ≠ v + 25 by omega]) hz hzw (by simp) hnn).frame'.mono
      fun k₂ τ₂ ⟨⟨hk₂, hm₂⟩, hf₂⟩ => ?_
    have hn₂ : τ₂.var t = n := by
      rw [hf₂.var t (by simp [massLoop, forLoop, massBody, Stmt.Assigns]; omega)]
      simp [hn₁, show t ≠ v + 25 by omega]
    wp_simp [hn₂, hm₂, show t ≠ v + 28 by omega]
    have hd : n / 10 ^ 10 ≤ n := Nat.div_le_self n _
    refine ⟨hW1, by omega, by split_ifs <;> omega, ?_⟩
    rw [hn]
    by_cases hT : SizeTest c z
    · have hT' := (sizeTest_iff_le_div c z).1 hT
      simp only [show ¬ n / 10 ^ 10 < bigCellMass c z by omega, ↓reduceIte, hT]
      exact ⟨by omega, by omega, trivial⟩
    · have hT' : n / 10 ^ 10 < bigCellMass c z := not_le.1 fun h => hT
        ((sizeTest_iff_le_div c z).2 h)
      simp only [hT', ↓reduceIte, hT, one_ne_zero]
      exact ⟨by omega, trivial⟩
  refine (core.frame'.used_frame fun B _ => by
    simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hx⟩, hf⟩, hu⟩ => ⟨hk, hx, hf.inp (by
      simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody, Stmt.Reads]), ?_⟩
  exact
    { var := fun y hy => hf.var y (by
        simp only [win, not_or] at hy
        simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody, Stmt.Assigns]; omega)
      arr := fun B hB => hf.arr B (by
        simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody, Stmt.Writes]; exact hB)
      live := by rw [hf.live]; rfl
      used := hu
      out := hf.out (by simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody,
        Stmt.Prints])
      tape := (hf.tape (by simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody,
        Stmt.Moves])).1
      head := (hf.tape (by simp [sizeTest, cntLoop, massLoop, forLoop, cntBody, massBody,
        Stmt.Moves])).2 }

end GraphLinear.Dense
