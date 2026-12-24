import GraphLinear.Routines.SortSpec
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.Loops

/-!
# Stable counting sort on the word RAM: the passes

The three passes of the stable counting sort of a list `l` of items (an array `IN`) by keys
below `K` read from an array `KEY` (the key of the item `x` is `KEY[x]`):

* `countPass`: `C[c]` becomes the number of items of key `c`, in `8 |l| + 3` operations;
* `prefixPass`: `C` becomes its exclusive prefix sums (the offsets of the keys), in
  `6 K + 4` operations;
* `placePass`: every item is written at the current position of its key, which then advances,
  in `9 |l| + 3` operations; the output array `OUT` becomes `csort key K l` and `C[c]` the end of
  the block of the key `c` (`placePass_wp` with the invariant `Placing`).

The passes use the scratch variables `t, …, t + 5` (`t` the index, `t + 1` the loop flag,
`t + 2` the constant one, `t + 3`, `t + 4`, `t + 5` values) and read the number of items from a
variable `nv` and the key bound from a variable `kv`, both outside the scratch window.
-/

namespace GraphLinear.Routines

open Structured Structured.Incidence

variable {w : ℕ}

/-! ### Counting -/

/-- One round of the counting pass: `x := IN[j]; k := KEY[x]; C[k] := C[k] + 1; j := j + 1;
f := j < n`. -/
def countRound (t nv IN KEY C : ℕ) : Stmt :=
  .seq (.load (t + 3) IN t) <| .seq (.load (t + 4) KEY (t + 3)) <|
    .seq (.load (t + 5) C (t + 4)) <| .seq (.alu .add (t + 5) (t + 5) (t + 2)) <|
      .seq (.store C (t + 4) (t + 5)) <| .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- The counting pass: `C[c]` counts the items of key `c`. -/
def countPass (t nv IN KEY C : ℕ) : Stmt :=
  .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv) (.loop (t + 1) (countRound t nv IN KEY C))

theorem deg_le_length (H : List (ℕ × ℕ)) (v : ℕ) : deg H v ≤ H.length := by
  simp only [deg, row, List.length_map]
  exact List.length_filter_le _ _

theorem keyed_take_succ {key : ℕ → ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    keyed key (l.take (i + 1)) = keyed key (l.take i) ++ [(key l[i], l[i])] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  simp only [keyed, List.map_append, List.map_cons, List.map_nil]

theorem deg_keyed_take_succ {key : ℕ → ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) (c : ℕ) :
    deg (keyed key (l.take (i + 1))) c =
      deg (keyed key (l.take i)) c + if key l[i] = c then 1 else 0 := by
  rw [keyed_take_succ hi, deg_append, deg_singleton]

theorem deg_nil (v : ℕ) : deg [] v = 0 := rfl

theorem countPass_wp {t nv IN KEY C m K : ℕ} {key : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m ∧ key x < K) (hn : l.length < 2 ^ w) (hnv : nv < t ∨ t + 5 < nv)
    (hCI : C ≠ IN) (hCK : C ≠ KEY) {σ : HState}
    (h0 : σ.var nv = l.length) (h2 : σ.var (t + 2) = 1) (hIN : σ.arr IN = l)
    (hKEY : σ.arr KEY = tab m key) (hC : σ.arr C = tab K fun _ => 0) :
    WP w (countPass t nv IN KEY C) (fun c σ' => c = 8 * l.length + 3 ∧
      σ'.arr C = tab K (deg (keyed key l))) σ := by
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n3 : nv ≠ t + 3 := by omega
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  wp_simp [countPass, h0, n0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const l.length (fun i σ => σ.var t = i ∧
      σ.var (t + 1) = (if i < l.length then 1 else 0) ∧ σ.var nv = l.length ∧
      σ.var (t + 2) = 1 ∧ σ.arr IN = l ∧ σ.arr KEY = tab m key ∧
      σ.arr C = tab K (deg (keyed key (l.take i)))) 7 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨ht, h1, h0, h2, hIN, hKEY, hC⟩
    obtain ⟨hx, hk⟩ := hl l[i] (List.getElem_mem hi)
    have hc : deg (keyed key (l.take i)) (key l[i]) ≤ i :=
      (deg_le_length _ _).trans (by simp [length_keyed])
    wp_simp [countRound, ht, h0, h2, hIN, hKEY, hC, n0, n1, n3, n4, n5, hCI, hCK, hCI.symm,
      hCK.symm, List.getElem?_eq_getElem hi, getD_tab _ hx, getD_tab _ hk, set_tab, length_tab]
    refine ⟨hi, hx, hk, by omega, hk, by omega, by split_ifs <;> omega, tab_congr fun v _ => ?_⟩
    rw [deg_keyed_take_succ hi, Function.update_apply]
    by_cases h : v = key l[i]
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro σ ⟨-, -, -, -, -, -, hC⟩
    refine ⟨by ring, ?_⟩
    rwa [List.take_length] at hC
  · simp [h0, h2, hIN, hKEY, hC, n0, n1, keyed]
    exact tab_congr fun _ _ => rfl

/-! ### Prefix sums -/

/-- One round of the prefix-sum pass: `x := C[c]; C[c] := s; s := s + x; c := c + 1;
f := c < K`. -/
def prefixRound (t kv C : ℕ) : Stmt :=
  .seq (.load (t + 3) C t) <| .seq (.store C t (t + 4)) <|
    .seq (.alu .add (t + 4) (t + 4) (t + 3)) <| .seq (.alu .add t t (t + 2))
      (.alu .lt (t + 1) t kv)

/-- The prefix-sum pass: `C` becomes `[0, C[0], C[0] + C[1], …]` (of length `K`). -/
def prefixPass (t kv C : ℕ) : Stmt :=
  .seq (.const (t + 4) 0) <| .seq (.const t 0) <| .seq (.alu .lt (t + 1) t kv)
    (.loop (t + 1) (prefixRound t kv C))

theorem prefixPass_wp {t kv C K : ℕ} {d : ℕ → ℕ} (hS : ∑ u ∈ Finset.range K, d u < 2 ^ w)
    (hK : K < 2 ^ w) (hkv : kv < t ∨ t + 5 < kv) {σ : HState} (h1 : σ.var kv = K)
    (h2 : σ.var (t + 2) = 1) (hC : σ.arr C = tab K d) :
    WP w (prefixPass t kv C) (fun c σ' => c = 6 * K + 4 ∧
      σ'.arr C = tab K fun v => ∑ u ∈ Finset.range v, d u) σ := by
  have n0 : kv ≠ t := by omega
  have n1 : kv ≠ t + 1 := by omega
  have n3 : kv ≠ t + 3 := by omega
  have n4 : kv ≠ t + 4 := by omega
  have hS' : ∀ i ≤ K, ∑ u ∈ Finset.range i, d u ≤ ∑ u ∈ Finset.range K, d u :=
    fun i hi => Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  wp_simp [prefixPass, h1, n0, n4]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const K (fun i σ => σ.var t = i ∧
      σ.var (t + 1) = (if i < K then 1 else 0) ∧ σ.var kv = K ∧ σ.var (t + 2) = 1 ∧
      σ.var (t + 4) = ∑ u ∈ Finset.range i, d u ∧
      σ.arr C = tab K (fun u => if u < i then ∑ v ∈ Finset.range u, d v else d u)) 5 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨ht, h1', hk, h2, h4, hC⟩
    have := hS' (i + 1) hi
    rw [Finset.sum_range_succ] at this
    wp_simp [prefixRound, ht, hk, h2, h4, hC, n0, n1, n3, n4, getD_tab _ hi, set_tab,
      lt_self_iff_false, length_tab]
    refine ⟨hi, hi, by omega, by omega, by split_ifs <;> omega, by rw [Finset.sum_range_succ],
      tab_congr fun u _ => ?_⟩
    rw [Function.update_apply]
    by_cases hu : u = i
    · subst hu; simp
    · simp only [hu, ↓reduceIte]
      split_ifs <;> omega
  · rintro σ ⟨-, -, -, -, -, hC⟩
    exact ⟨by ring, hC.trans (tab_congr fun u hu => by simp [hu])⟩
  · simp [h1, h2, hC, n0, n1, n4]

/-! ### Placement -/

/-- One round of the placement pass: `x := IN[j]; k := KEY[x]; p := C[k]; OUT[p] := x;
C[k] := p + 1; j := j + 1; f := j < n`. -/
def placeRound (t nv IN KEY C OUT : ℕ) : Stmt :=
  .seq (.load (t + 3) IN t) <| .seq (.load (t + 4) KEY (t + 3)) <|
    .seq (.load (t + 5) C (t + 4)) <| .seq (.store OUT (t + 5) (t + 3)) <|
      .seq (.alu .add (t + 5) (t + 5) (t + 2)) <| .seq (.store C (t + 4) (t + 5)) <|
        .seq (.alu .add t t (t + 2)) (.alu .lt (t + 1) t nv)

/-- The placement pass: every item goes to the current position of its key. -/
def placePass (t nv IN KEY C OUT : ℕ) : Stmt :=
  .seq (.const t 0) <| .seq (.alu .lt (t + 1) t nv)
    (.loop (t + 1) (placeRound t nv IN KEY C OUT))

/-- The state of the placement pass after the items of the prefix `P` of the incidences `H`:
the positions `C[v] = off H v + deg P v`, and `OUT` holds the rows of `P` at the offsets of
`H`. -/
def Placing (C OUT K : ℕ) (H P : List (ℕ × ℕ)) (σ : HState) : Prop :=
  σ.arr C = tab K (fun v => off H v + deg P v) ∧ (σ.arr OUT).length = H.length ∧
    ∀ v < K, ∀ k < deg P v, (σ.arr OUT)[off H v + k]? = (row P v)[k]?

theorem placePass_wp {t nv IN KEY C OUT m K : ℕ} {key : ℕ → ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, x < m ∧ key x < K) (hn : l.length < 2 ^ w) (hnv : nv < t ∨ t + 5 < nv)
    (hCI : C ≠ IN) (hCK : C ≠ KEY) (hOI : OUT ≠ IN) (hOK : OUT ≠ KEY) (hOC : OUT ≠ C)
    {σ : HState} (h0 : σ.var nv = l.length) (h2 : σ.var (t + 2) = 1) (hIN : σ.arr IN = l)
    (hKEY : σ.arr KEY = tab m key) (hP : Placing C OUT K (keyed key l) [] σ) :
    WP w (placePass t nv IN KEY C OUT) (fun c σ' => c = 9 * l.length + 3 ∧
      Placing C OUT K (keyed key l) (keyed key l) σ') σ := by
  have n0 : nv ≠ t := by omega
  have n1 : nv ≠ t + 1 := by omega
  have n3 : nv ≠ t + 3 := by omega
  have n4 : nv ≠ t + 4 := by omega
  have n5 : nv ≠ t + 5 := by omega
  have hH : ∀ p ∈ keyed key l, p.1 < K := by
    intro p hp
    simp only [keyed, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (hl x hx).2
  wp_simp [placePass, h0, n0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const l.length (fun i σ => σ.var t = i ∧
      σ.var (t + 1) = (if i < l.length then 1 else 0) ∧ σ.var nv = l.length ∧
      σ.var (t + 2) = 1 ∧ σ.arr IN = l ∧ σ.arr KEY = tab m key ∧
      Placing C OUT K (keyed key l) (keyed key (l.take i)) σ) 8 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, h1, -⟩
    rw [h1]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨ht, h1, h0, h2, hIN, hKEY, hC, hN, hrows⟩
    obtain ⟨hx, hk⟩ := hl l[i] (List.getElem_mem hi)
    have hpre : keyed key (l.take i) ++ [(key l[i], l[i])] <+: keyed key l := by
      rw [← keyed_take_succ hi, keyed_take]
      exact List.take_prefix _ _
    obtain ⟨hlt, hrows'⟩ := place_step hpre hH hk hN hrows
    rw [hN, length_keyed] at hlt
    wp_simp [placeRound, Placing, ht, h0, h2, hIN, hKEY, hC, hN, length_keyed, n0, n1, n3, n4,
      n5, hCI, hCK, hOI, hOK, hOC, hCI.symm, hCK.symm, hOI.symm, hOK.symm, hOC.symm,
      List.getElem?_eq_getElem hi, getD_tab _ hx, getD_tab _ hk, set_tab, length_tab]
    refine ⟨hi, hx, hk, by omega, by omega, hk, by omega, by split_ifs <;> omega,
      tab_congr fun v _ => ?_, ?_⟩
    · rw [deg_keyed_take_succ hi, Function.update_apply]
      by_cases h : v = key l[i]
      · subst h; simp; omega
      · simp [h, Ne.symm h]
    · rw [keyed_take_succ hi]
      exact hrows'
  · rintro σ ⟨-, -, -, -, -, -, hP⟩
    refine ⟨by ring, ?_⟩
    rwa [List.take_length] at hP
  · simpa [Placing, h0, h2, hIN, hKEY, n0, n1, keyed] using hP

end GraphLinear.Routines
