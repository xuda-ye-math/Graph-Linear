import GraphLinear.Structured.IncidenceSpec
import GraphLinear.Structured.Loops
import GraphLinear.Structured.Arrays

/-!
# The counting, prefix-sum and copying passes of the incidence lists

The first three passes of the construction of compressed incidence lists
(`model lem::exact_comparison`: "store the entries while counting incidences; prefix sums of
the counts give offsets"). The passes work on variables `t, t + 1, …, t + 8` and arrays
`a, a + 1, a + 2, a + 3` for parameters `t` and `a`:

* variables: `t` holds `n`, `t + 1` the number of stored words, `t + 2` the index, `t + 3` the
  loop flag, `t + 4` the constant one, `t + 5`, `t + 6`, `t + 7` scratch values;
* arrays: `a` the stored words `E`, `a + 1` the counts and then the positions `D`, `a + 2` the
  incidence entries `N`, `a + 3` the offsets `O`, which must be the most recent array.

`countPass_wp`: `D[x]` becomes the number of occurrences of `x` in `E`, in `7 |E| + 3`
operations. `prefixPass_wp`: `O` becomes `[0, D[0], D[0] + D[1], …]` (length `n + 1`) by pushes,
in `6 n + 5` operations. `copyPass_wp`: `D` becomes the first `n` offsets, in `5 n + 3`
operations.
-/

namespace GraphLinear.Structured.Incidence

open Machine

variable {w : ℕ}

/-- One round of the counting pass: `x := E[j]; c := D[x] + 1; D[x] := c; j := j + 1;
f := j < len`. -/
def countRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) a (t + 2)) <| .seq (.load (t + 6) (a + 1) (t + 5)) <|
    .seq (.alu .add (t + 6) (t + 6) (t + 4)) <| .seq (.store (a + 1) (t + 5) (t + 6)) <|
      .seq (.alu .add (t + 2) (t + 2) (t + 4)) (.alu .lt (t + 3) (t + 2) (t + 1))

/-- The counting pass: `D[x]` counts the occurrences of `x` in `E`. -/
def countPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2) 0) <|
    .seq (.alu .lt (t + 3) (t + 2) (t + 1)) (.loop (t + 3) (countRound t a))

theorem count_take_succ {ws : List ℕ} {i : ℕ} (hi : i < ws.length) (v : ℕ) :
    (ws.take (i + 1)).count v = (ws.take i).count v + if ws[i] = v then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_singleton]
  simp [beq_iff_eq]

theorem countPass_wp {t a n : ℕ} {ws : List ℕ} (hws : ∀ x ∈ ws, x < n)
    (hL : ws.length < 2 ^ w) {σ : HState} (h0 : σ.var t = n) (h1 : σ.var (t + 1) = ws.length)
    (h4 : σ.var (t + 4) = 1) (hE : σ.arr a = ws) (hD : σ.arr (a + 1) = tab n fun _ => 0) :
    WP w (countPass t a) (fun c σ' => c = 7 * ws.length + 3 ∧
      σ'.arr (a + 1) = tab n fun v => ws.count v) σ := by
  wp_simp [countPass, h1]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const ws.length (fun i σ => σ.var (t + 2) = i ∧
      σ.var (t + 3) = (if i < ws.length then 1 else 0) ∧ σ.var t = n ∧
      σ.var (t + 1) = ws.length ∧ σ.var (t + 4) = 1 ∧ σ.arr a = ws ∧
      σ.arr (a + 1) = tab n fun v => (ws.take i).count v) 6 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, h3, -⟩
    rw [h3]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨h2, h3, h0, h1, h4, hE, hD⟩
    have hx : ws[i] < n := hws _ (List.getElem_mem hi)
    have hc : (ws.take i).count ws[i] ≤ i :=
      (List.count_le_length).trans (by simp)
    wp_simp [countRound, h2, h0, h1, h4, hE, hD, List.getElem?_eq_getElem hi,
      getD_tab _ hx, set_tab, length_tab]
    refine ⟨hi, hx, by omega, hx, by omega, by split_ifs <;> omega, tab_congr fun v _ => ?_⟩
    rw [count_take_succ hi, Function.update_apply]
    by_cases h : v = ws[i]
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro σ ⟨-, -, -, -, -, -, hD⟩
    simp [hD]; ring
  · simp [h0, h1, h4, hE, hD]

/-- One round of the prefix-sum pass: `x := D[v]; s := s + x; push O s; v := v + 1;
f := v < n`. -/
def prefixRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) (a + 1) (t + 2)) <| .seq (.alu .add (t + 7) (t + 7) (t + 5)) <|
    .seq (.push (a + 3) (t + 7)) <| .seq (.alu .add (t + 2) (t + 2) (t + 4))
      (.alu .lt (t + 3) (t + 2) t)

/-- The prefix-sum pass: `O = [0, D[0], D[0] + D[1], …]` by pushes. -/
def prefixPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 7) 0) <| .seq (.push (a + 3) (t + 7)) <| .seq (.const (t + 2) 0) <|
    .seq (.alu .lt (t + 3) (t + 2) t) (.loop (t + 3) (prefixRound t a))

theorem prefixPass_wp {t a n : ℕ} {d : ℕ → ℕ} (hS : ∑ u ∈ Finset.range n, d u < 2 ^ w)
    {σ : HState} (hh : σ.live.head? = some (a + 3)) (hn : a + 3 ∉ σ.live.tail)
    (hcap : σ.used + n + 1 < 2 ^ w) (h0 : σ.var t = n) (h4 : σ.var (t + 4) = 1)
    (hD : σ.arr (a + 1) = tab n d) (hO : σ.arr (a + 3) = []) :
    WP w (prefixPass t a) (fun c σ' => c = 6 * n + 5 ∧
      σ'.arr (a + 3) = tab (n + 1) (fun v => ∑ u ∈ Finset.range v, d u) ∧
      σ'.used = σ.used + n + 1) σ := by
  have hS' : ∀ i ≤ n, ∑ u ∈ Finset.range i, d u ≤ ∑ u ∈ Finset.range n, d u :=
    fun i hi => Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  wp_simp [prefixPass, hh, hO, h0, HState.used_setArr_top, hn]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const n (fun i σ' => σ'.var (t + 2) = i ∧
      σ'.var (t + 3) = (if i < n then 1 else 0) ∧ σ'.var (t + 7) = ∑ u ∈ Finset.range i, d u ∧
      σ'.var t = n ∧ σ'.var (t + 4) = 1 ∧ σ'.arr (a + 1) = tab n d ∧
      σ'.arr (a + 3) = tab (i + 1) (fun v => ∑ u ∈ Finset.range v, d u) ∧
      σ'.live = σ.live ∧ σ'.used = σ.used + i + 1) 5 ?_ ?_ ?_ ?_
  · rintro i σ' hi ⟨-, h3, -⟩
    rw [h3]; split_ifs <;> simp <;> omega
  · rintro i σ' hi ⟨h2, h3, h7, h0, h4, hD, hO, hL, hu⟩
    have := hS' (i + 1) hi
    rw [Finset.sum_range_succ] at this
    wp_simp [prefixRound, h2, h7, h0, h4, hD, hO, hL, hu, hh, hn, HState.used_setArr_top,
      getD_tab _ hi, length_tab]
    refine ⟨hi, by omega, by omega, by omega, by split_ifs <;> omega, ?_, ?_, by omega⟩
    · rw [Finset.sum_range_succ]
    · rw [tab_succ (i + 1), Finset.sum_range_succ]
  · rintro σ' ⟨-, -, -, -, -, -, hO, -, hu⟩
    exact ⟨by ring, hO, by omega⟩
  · simp [h0, h4, hD, hO, tab_succ, HState.used_setArr_top, hh, hn]

/-- One round of the copying pass: `D[v] := O[v]; v := v + 1; f := v < n`. -/
def copyRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 5) (a + 3) (t + 2)) <| .seq (.store (a + 1) (t + 2) (t + 5)) <|
    .seq (.alu .add (t + 2) (t + 2) (t + 4)) (.alu .lt (t + 3) (t + 2) t)

/-- The copying pass: the first `n` offsets become the positions `D`. -/
def copyPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2) 0) <| .seq (.alu .lt (t + 3) (t + 2) t) (.loop (t + 3) (copyRound t a))

theorem copyPass_wp {t a n : ℕ} {o d : ℕ → ℕ} (hn : n < 2 ^ w) {σ : HState}
    (h0 : σ.var t = n) (h4 : σ.var (t + 4) = 1) (hO : σ.arr (a + 3) = tab (n + 1) o)
    (hD : σ.arr (a + 1) = tab n d) :
    WP w (copyPass t a) (fun c σ' => c = 5 * n + 3 ∧ σ'.arr (a + 1) = tab n o) σ := by
  wp_simp [copyPass, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const n (fun i σ' => σ'.var (t + 2) = i ∧
      σ'.var (t + 3) = (if i < n then 1 else 0) ∧ σ'.var t = n ∧ σ'.var (t + 4) = 1 ∧
      σ'.arr (a + 3) = tab (n + 1) o ∧
      σ'.arr (a + 1) = tab n (fun u => if u < i then o u else d u)) 4 ?_ ?_ ?_ ?_
  · rintro i σ' hi ⟨-, h3, -⟩
    rw [h3]; split_ifs <;> simp <;> omega
  · rintro i σ' hi ⟨h2, h3, h0, h4, hO, hD⟩
    wp_simp [copyRound, h2, h0, h4, hO, hD, getD_tab _ (show i < n + 1 by omega), length_tab,
      set_tab]
    refine ⟨by omega, hi, by omega, by split_ifs <;> omega, tab_congr fun u _ => ?_⟩
    rw [Function.update_apply]
    by_cases hu : u = i
    · subst hu; simp
    · simp only [hu, ↓reduceIte]
      split_ifs <;> omega
  · rintro σ' ⟨-, -, -, -, -, hD⟩
    exact ⟨by ring, hD.trans (tab_congr fun u hu => by simp [hu])⟩
  · simp [h0, h4, hO, hD]

end GraphLinear.Structured.Incidence
