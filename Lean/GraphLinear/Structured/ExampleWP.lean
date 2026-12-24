import GraphLinear.Structured.Example
import GraphLinear.Structured.Loops
import GraphLinear.Structured.Arrays
import GraphLinear.Structured.WPTransfer

/-!
# The worked examples in the weakest-precondition style

The programs `countEdges` and `storeEdges` of `GraphLinear.Structured.Example`, proved again with
the rules of `GraphLinear.Structured.Logic` and `GraphLinear.Structured.Loops`: straight-line
code is executed by `wp_simp`, loops by the counting rule `wp_loop_count_const` with an
invariant indexed by the number of rounds, and the statements about the compiled machine
program follow by the one-step transfer of `GraphLinear.Structured.WPTransfer`.

* `countEdges_wp`: output `[m]` after exactly `6 m + 8` operations;
* `countEdges_time_wp`: `T(G, H) ≤ 42 |E(G)| + 56` and `T(G) ≤ 42 |E(G)| + 56`;
* `storeLoop_wp`: the loop appends the words of the edges to the most recent array, at `7`
  operations per edge;
* `storeEdges_wp`, `storeEdges_time_wp`: `7 m + 8` operations and `T(G) ≤ 49 |E(G)| + 56`.
-/

namespace GraphLinear.Structured

open Machine Input

variable {w : ℕ}
/-! ### Edge streams -/

theorem length_flat (es : List (ℕ × ℕ)) : (flat es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flat] at *; omega

theorem flat_take_succ {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    flat (es.take (i + 1)) = flat (es.take i) ++ [es[i].1, es[i].2] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, flat, flat,
    List.flatMap_append]
  simp

theorem front_drop {n i : ℕ} {es : List (ℕ × ℕ)} (hi : i < es.length) :
    front n (es.drop i) = es[i].1 := by
  rw [List.drop_eq_getElem_cons hi, front]

theorem front_drop_le {n i : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    front n (es.drop i) ≤ n :=
  (front_spec fun e h => hes e (List.mem_of_mem_drop h)).1

/-- The stream after `i` edges and the first word, at round `i < es.length`. -/
theorem after_drop {n i : ℕ} {es : List (ℕ × ℕ)} (rest : List ℕ) (hi : i < es.length) :
    after n rest (es.drop i) =
      es[i].2 :: front n (es.drop (i + 1)) :: after n rest (es.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, after, stream_eq]

/-- The flag after the first word of `flat (es.drop i) ++ n :: rest`. -/
theorem flag_drop {n i : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    1 - (if front n (es.drop i) = n then 1 else 0) = if i < es.length then 1 else 0 := by
  rw [flag_eq fun e h => hes e (List.mem_of_mem_drop h)]
  simp only [List.drop_eq_nil_iff]
  split_ifs <;> omega

/-! ### Counting the edges -/

/-- Correctness and exact cost of `countEdges`, proved with the weakest-precondition rules. -/
theorem countEdges_wp {n : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm : es.length < 2 ^ w) :
    WP w countEdges (fun c σ' => c = 6 * es.length + 8 ∧ σ'.out = [es.length])
      (HState.start (n :: flat es ++ n :: rest)) := by
  have hinp : n :: flat es ++ n :: rest = n :: front n es :: after n rest es := by
    rw [← stream_eq]; rfl
  have hf := fun i => front_drop_le (i := i) hes
  wp_simp [countEdges, countInit, hinp]
  refine ⟨hn, hw, by simpa using (hf 0).trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
  refine wp_loop_count_const es.length (fun i σ => σ.var 0 = n ∧ σ.var 5 = 1 ∧ σ.var 3 = i ∧
      σ.var 1 = front n (es.drop i) ∧ σ.inp = after n rest (es.drop i) ∧
      σ.var 4 = (if i < es.length then 1 else 0) ∧ σ.out = []) 5 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, -, -, -, -, h4, -⟩
    rw [h4]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨h0, h5, h3, h1, hin, h4, hout⟩
    have he := hes es[i] (List.getElem_mem hi)
    wp_simp [countBody, hin, after_drop rest hi, h0, h5, h3]
    refine ⟨by omega, by omega, (hf _).trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
    simp [flag_drop hes, hout]
  · rintro σ ⟨-, -, h3, -, -, -, hout⟩
    simp [hout, h3]; ring
  · simpa using flag_drop (i := 0) hes

/-- `countEdges` against `T(G, H)` and `T(G)`, through the one-step transfer. -/
theorem countEdges_time_wp {κ : ℕ} (hκ : 2 ≤ κ) {n : ℕ} (G H : Graph n) :
    Time .edges κ (compile countEdges) G H ≤ ((7 * (6 * edgeCount G + 8) : ℕ) : ℕ∞) ∧
      TimeSup .edges κ (compile countEdges) G ≤ ((7 * (6 * edgeCount G + 8) : ℕ) : ℕ∞) := by
  refine time_le_of_wp_edgeCount (fun _ m => 6 * m + 8) (fun n G H x y hx _ => ?_) G H
  obtain ⟨es, hes, rfl⟩ := hx
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  rw [show (n :: pairWords es ++ [n]) ++ y =
      n :: flat (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) ++ n :: y by simp [pairWords_eq]]
  refine (countEdges_wp (lt_two_pow_wordSize (by omega) (by omega))
    (lt_two_pow_wordSize (by omega) (by omega)) ?_ ?_).mono fun c _ h => ?_
  · simp only [List.mem_map]; rintro _ ⟨⟨u, v⟩, -, rfl⟩; exact ⟨u.2, v.2⟩
  · simpa using lt_two_pow_wordSize_of_lt_sq hκ (by nlinarith)
  · simp [h.1, hes.length_eq]

/-! ### Storing the edge stream -/

/-- The store loop appends the words of the remaining edges to the top array `0`. -/
theorem storeLoop_wp {n v : ℕ} {es : List (ℕ × ℕ)} {rest pre L : List ℕ} (hL0 : 0 ∉ L)
    (hn : n < 2 ^ w) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hcap : v + pre.length + 2 * es.length < 2 ^ w)
    {σ : HState} (h0 : σ.var 0 = n) (h3 : σ.var 3 = 1) (h1 : σ.var 1 = front n es)
    (hin : σ.inp = after n rest es) (h2 : σ.var 2 = if 0 < es.length then 1 else 0)
    (ha : σ.arr 0 = pre) (hL : σ.live = 0 :: L) (hu : σ.used = pre.length + v) :
    WP w (.loop 2 storeBody) (fun c σ' => c = 7 * es.length + 1 ∧
      σ'.arr 0 = pre ++ flat es ∧ σ'.inp = rest ∧ σ'.live = 0 :: L) σ := by
  have hf := fun i => front_drop_le (i := i) hes
  refine wp_loop_count_const es.length (fun i σ => σ.var 0 = n ∧ σ.var 3 = 1 ∧
      σ.var 1 = front n (es.drop i) ∧ σ.inp = after n rest (es.drop i) ∧
      σ.var 2 = (if i < es.length then 1 else 0) ∧ σ.arr 0 = pre ++ flat (es.take i) ∧
      σ.live = 0 :: L ∧ σ.used = (σ.arr 0).length + v) 6 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, -, -, -, h2, -⟩
    rw [h2]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨h0, h3, h1, hin, h2, ha, hL, hu⟩
    have he := hes es[i] (List.getElem_mem hi)
    have hl : (flat (es.take i)).length = 2 * i := by
      rw [length_flat, List.length_take]; omega
    wp_simp [storeBody, hin, after_drop rest hi, h0, h3, h1, hL, ha, hu, front_drop hi,
      HState.used_setArr_top, hL0]
    simp only [hl, flat_take_succ hi,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨by omega, by omega, by omega, (hf _).trans_lt hn, by split_ifs <;> omega, by omega,
      flag_drop hes, trivial, by omega⟩
  · rintro σ ⟨-, -, -, hin, -, ha, hL, -⟩
    exact ⟨by ring, by rw [ha, List.take_length], by rw [hin, List.drop_length]; rfl, hL⟩
  · exact ⟨h0, h3, by simpa using h1, by simpa using hin, by simpa using h2,
      by simp [ha, flat], hL, by rw [hu, ha]⟩

/-- `storeEdges` stores the stream of `m` edges in `7 m + 8` operations. -/
theorem storeEdges_wp {n : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ}
    (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm : 2 * es.length < 2 ^ w) :
    WP w storeEdges (fun c _ => c = 7 * es.length + 8)
      (HState.start (n :: flat es ++ n :: rest)) := by
  have hinp : n :: flat es ++ n :: rest = n :: front n es :: after n rest es := by
    rw [← stream_eq]; rfl
  have hf := front_drop_le (i := 0) hes
  wp_simp [storeEdges, storeInit, hinp]
  refine ⟨hn, hw, by simpa using hf.trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
  refine (storeLoop_wp (v := 0) (pre := []) (rest := rest) (L := []) List.not_mem_nil hn hes
    (by simpa using hm)
    (by simp) (by simp) (by simp) (by simp) ?_ (by simp) (by simp)
    (by simp [HState.used, usedOf])).mono fun c _ h => by rw [h.1]; ring
  simpa using flag_drop (i := 0) hes

/-- `storeEdges` against `T(G, H)` and `T(G)`, through the one-step transfer. -/
theorem storeEdges_time_wp {κ : ℕ} (hκ : 3 ≤ κ) {n : ℕ} (G H : Graph n) :
    Time .edges κ (compile storeEdges) G H ≤ ((7 * (7 * edgeCount G + 8) : ℕ) : ℕ∞) ∧
      TimeSup .edges κ (compile storeEdges) G ≤ ((7 * (7 * edgeCount G + 8) : ℕ) : ℕ∞) := by
  refine time_le_of_wp_edgeCount (fun _ m => 7 * m + 8) (fun n G H x y hx _ => ?_) G H
  obtain ⟨es, hes, rfl⟩ := hx
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  rw [show (n :: pairWords es ++ [n]) ++ y =
      n :: flat (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) ++ n :: y by simp [pairWords_eq]]
  refine (storeEdges_wp (lt_two_pow_wordSize (by omega) (by omega))
    (lt_two_pow_wordSize (by omega) (by omega)) ?_ ?_).mono fun c _ h => ?_
  · simp only [List.mem_map]; rintro _ ⟨⟨u, v⟩, -, rfl⟩; exact ⟨u.2, v.2⟩
  · have := linear_lt_two_pow_wordSize (C := 2) (m := es.length) (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ κ - 2))) hlen
    simp only [List.length_map]; omega
  · simp [h, hes.length_eq]

end GraphLinear.Structured
