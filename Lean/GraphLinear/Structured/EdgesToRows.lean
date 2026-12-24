import GraphLinear.Structured.Incidence
import GraphLinear.Structured.IncidenceGraph

/-!
# From edge streams to rows in linear time

A complete program on the word RAM built from the routines of the structured layer:
`edgesToRows` reads an edge stream `n, u₀, v₀, …, n` (`Format.edges`), stores it while counting
the edges, builds the compressed incidence lists (`Incidence.build`) and writes
`n, deg 0, row 0, …, deg (n - 1), row (n - 1)`, a presentation in the grammar of rows with
lengths (`Format.rows`).

* `edgesToRows_wp`: exactly `21 n + 48 m + 34` structured operations;
* `edgesToRows_run`: on words of `wordSize κ n` bits for `κ ≥ 4`, for every graph `G` on `[n]`,
  every edge-stream presentation of `G` followed by any words, and every initial memory, the
  compiled program halts within `336 (n + m + 1)` machine steps and its output presents `G` in
  the grammar of rows: the row of every vertex lists each neighbour exactly once;
* `edgesToRows_time`: `T(G, H) ≤ T(G) ≤ 336 (n + |E(G)| + 1)`.

This is the first step of `model lem::exact_comparison` ("prefix sums of the counts give
offsets for a second pass over the stored entries to build both directions of the adjacency
lists. This uses `O(n + m)` work.") as a theorem about the machine of the project.
-/

namespace GraphLinear.Structured.Incidence

open Machine

variable {w : ℕ}

/-! ### Writing the rows

Inside `build 6 0`: `n` is in `6`, the constant one in `10`, the entries in the array `2` and
the offsets in the array `3`. Variables: `15` the vertex, `16` its flag, `17` the position, `18`
the end of the row, `19` the degree, `20` the entry, `21` the flag of the row. -/

/-- Write the entry at the current position and advance. -/
def outEntry : Stmt :=
  .seq (.load 20 2 17) <| .seq (.write 20) <| .seq (.alu .add 17 17 10) (.alu .lt 21 17 18)

/-- Write the degree and the row of the current vertex and advance. -/
def outRound : Stmt :=
  .seq (.load 17 3 15) <| .seq (.alu .add 15 15 10) <| .seq (.load 18 3 15) <|
    .seq (.alu .sub 19 18 17) <| .seq (.write 19) <| .seq (.alu .lt 21 17 18) <|
      .seq (.loop 21 outEntry) (.alu .lt 16 15 6)

/-- Write `n` and then the degree and the row of every vertex. -/
def outRows : Stmt :=
  .seq (.write 6) <| .seq (.const 15 0) <| .seq (.alu .lt 16 15 6) (.loop 16 outRound)

theorem outEntry_loop_wp {n : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < n)
    (hHw : H.length < 2 ^ w) {v : ℕ} (hv : v < n) {ρ : HState}
    (hP : Placed 0 n H H ρ) (h17 : ρ.var 17 = off H v) (h18 : ρ.var 18 = off H v + deg H v)
    (h21 : ρ.var 21 = if 0 < deg H v then 1 else 0) (h10 : ρ.var 10 = 1) :
    WP w (.loop 21 outEntry) (fun c ρ' => c = 5 * deg H v + 1 ∧ ρ'.out = ρ.out ++ row H v ∧
      ρ'.arr = ρ.arr ∧ ∀ z, z ≠ 17 → z ≠ 20 → z ≠ 21 → ρ'.var z = ρ.var z) ρ := by
  have hend : off H v + deg H v ≤ H.length := by
    have := off_add_deg_le H hv; rw [off_eq_length hH] at this; exact this
  refine wp_loop_count_const (deg H v) (fun k ρ' => ρ'.var 17 = off H v + k ∧
      ρ'.var 21 = (if k < deg H v then 1 else 0) ∧ ρ'.out = ρ.out ++ (row H v).take k ∧
      ρ'.arr = ρ.arr ∧ ∀ z, z ≠ 17 → z ≠ 20 → z ≠ 21 → ρ'.var z = ρ.var z) 4 ?_ ?_ ?_ ?_
  · rintro k ρ' hk ⟨-, h21, -⟩
    rw [h21]; split_ifs <;> simp <;> omega
  · rintro k ρ' hk ⟨g17, g21, gout, garr, gvar⟩
    have hrow := hP.2.2 v hv k hk
    have hlen : (ρ.arr 2).length = H.length := hP.2.1
    have hk' : (row H v)[k]? = some (row H v)[k] :=
      List.getElem?_eq_getElem (by simpa [deg] using hk)
    wp_simp [outEntry, g17, garr, hrow, hk', gout, gvar 18 (by decide) (by decide) (by decide),
      gvar 10 (by decide) (by decide) (by decide), h18, h10]
    refine ⟨by omega, by omega, by split_ifs <;> omega, ?_, ?_, ?_, ?_⟩
    · omega
    · split_ifs <;> omega
    · rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [deg] using hk)]; simp
    · intro z h1 h2 h3; simp [h1, h2, h3, gvar z h1 h2 h3]
  · rintro ρ' ⟨-, -, gout, garr, gvar⟩
    refine ⟨by ring, by rw [gout, List.take_of_length_le (by simp [deg])], garr, gvar⟩
  · exact ⟨by simp [h17], by simpa using h21, by simp, rfl, fun _ _ _ _ => rfl⟩

theorem sum_deg {n : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < n) :
    ∑ i ∈ Finset.range n, deg H i = H.length := off_eq_length hH

theorem outRows_wp {n : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < n) (hn : n < 2 ^ w)
    (hHw : H.length < 2 ^ w) {τ : HState} (hP : Placed 0 n H H τ)
    (hO : τ.arr 3 = tab (n + 1) (off H)) (h6 : τ.var 6 = n) (h10 : τ.var 10 = 1) :
    WP w outRows (fun c τ' => c = 5 * H.length + 9 * n + 4 ∧
      τ'.out = τ.out ++ n :: (List.range n).flatMap fun v => deg H v :: row H v) τ := by
  have hoffle : ∀ i ≤ n, off H i ≤ H.length := fun i hi => off_le_length hH hi
  wp_simp [outRows, h6]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count n (fun i ρ => ρ.var 15 = i ∧ ρ.var 16 = (if i < n then 1 else 0) ∧
      ρ.var 6 = n ∧ ρ.var 10 = 1 ∧ ρ.arr = τ.arr ∧
      ρ.out = τ.out ++ n :: (List.range i).flatMap fun v => deg H v :: row H v)
    (fun i => 5 * deg H i + 8) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g16, -⟩
    rw [g16]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g15, g16, g6, g10, garr, gout⟩
    have hPρ : Placed 0 n H H ρ := by simp only [Placed, garr]; exact hP
    have hs := off_succ H i
    have hi1 := hoffle (i + 1) hi
    wp_simp [outRound, g15, g6, g10, garr, hO, getD_tab _ (show i < n + 1 by omega),
      getD_tab _ (show i + 1 < n + 1 by omega), length_tab]
    refine ⟨by omega, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
    refine (outEntry_loop_wp hH hHw hi
      (by simpa only [Placed, HState.setVar_arr, HState.setOut_arr] using hPρ) (by simp)
      (by simp; omega) (by simp; split_ifs <;> omega) (by simp [g10])).mono
      fun c ρ' ⟨hc, hout, harr, hvar⟩ => ?_
    have e15 : ρ'.var 15 = i + 1 := by rw [hvar 15 (by decide) (by decide) (by decide)]; simp
    have e6 : ρ'.var 6 = n := by rw [hvar 6 (by decide) (by decide) (by decide)]; simp [g6]
    have e10 : ρ'.var 10 = 1 := by rw [hvar 10 (by decide) (by decide) (by decide)]; simp [g10]
    rw [e15, e6, e10, harr]
    refine ⟨by split_ifs <;> omega, by omega, rfl, by split_ifs <;> simp, rfl, rfl,
      by simp [garr], ?_⟩
    rw [hout]
    simp [gout, List.range_succ, List.flatMap_append, hs]
  · rintro ρ ⟨-, -, -, -, -, gout⟩
    refine ⟨?_, by simp [gout]⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg hH, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  · simp [h6, h10]

/-! ### The whole conversion -/

/-- One round of storing the edge stream, counting the edges in the variable `4`. -/
def storeCountBody : Stmt := .seq storeBody (.alu .add 4 4 3)

/-- Read an edge stream `n, u₀, v₀, …, n`, store it, build the incidence lists, and write
`n, deg 0, row 0, …, deg (n - 1), row (n - 1)`. -/
def edgesToRows : Stmt :=
  .seq storeInit <| .seq (.const 4 0) <| .scope 0 5 <| .seq (.loop 2 storeCountBody) <|
    .seq (.alu .add 6 0 5) <| .seq (.alu .add 7 4 4) (build 6 0 outRows)

theorem storeCountLoop_wp {n : ℕ} {es : List (ℕ × ℕ)} {rest : List ℕ} (hn : n < 2 ^ w)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hcap : 2 * es.length < 2 ^ w)
    {σ : HState} (h0 : σ.var 0 = n) (h3 : σ.var 3 = 1) (h4 : σ.var 4 = 0)
    (h1 : σ.var 1 = front n es) (hin : σ.inp = after n rest es)
    (h2 : σ.var 2 = if 0 < es.length then 1 else 0) (ha : σ.arr 0 = []) (hL : σ.live = [0]) :
    WP w (.loop 2 storeCountBody) (fun c σ' => c = 8 * es.length + 1 ∧
      σ'.arr 0 = flat es ∧ σ'.live = [0] ∧ σ'.var 4 = es.length) σ := by
  have hf := fun i => front_drop_le (i := i) hes
  refine wp_loop_count_const es.length (fun i σ => σ.var 0 = n ∧ σ.var 3 = 1 ∧
      σ.var 1 = front n (es.drop i) ∧ σ.inp = after n rest (es.drop i) ∧
      σ.var 2 = (if i < es.length then 1 else 0) ∧ σ.arr 0 = flat (es.take i) ∧
      σ.live = [0] ∧ σ.used = (σ.arr 0).length ∧ σ.var 4 = i) 7 ?_ ?_ ?_ ?_
  · rintro i σ hi ⟨-, -, -, -, h2, -⟩
    rw [h2]; split_ifs <;> simp <;> omega
  · rintro i σ hi ⟨h0, h3, h1, hin, h2, ha, hL, hu, h4⟩
    have he := hes es[i] (List.getElem_mem hi)
    have hl : (flat (es.take i)).length = 2 * i := by
      rw [length_flat, List.length_take]; omega
    wp_simp [storeCountBody, storeBody, hin, after_drop rest hi, h0, h3, h1, hL, ha, hu, h4,
      front_drop hi, HState.used_setArr_top]
    simp only [hl, flat_take_succ hi, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨by omega, by omega, by omega, (hf _).trans_lt hn, by split_ifs <;> omega, by omega,
      by omega, flag_drop hes, trivial, by omega⟩
  · rintro σ ⟨-, -, -, -, -, ha, hL, -, h4⟩
    exact ⟨by ring, by rw [ha, List.take_length], hL, h4⟩
  · exact ⟨h0, h3, by simpa using h1, by simpa using hin, by simpa using h2,
      by simp [ha, flat], hL, by simp [HState.used, usedOf, hL, ha], h4⟩

/-- **Edge streams to rows.** On the edge stream of an edge list `es` of `m` edges on `[n]`
(followed by any words), `edgesToRows` writes `n, deg 0, row 0, …, deg (n - 1), row (n - 1)`
for the incidences of `es`, in exactly `21 n + 48 m + 34` operations. -/
theorem edgesToRows_wp {n : ℕ} {es : List (Fin n × Fin n)} (rest : List ℕ)
    (hw : 4 * (n + es.length + 1) < 2 ^ w) :
    WP w edgesToRows (fun c σ' => c = 21 * n + 48 * es.length + 34 ∧
      σ'.out = n :: (List.range n).flatMap fun v =>
        deg (half (vals es)) v :: row (half (vals es)) v)
      (HState.start (n :: flat (vals es) ++ n :: rest)) := by
  set es' := vals es with hes'
  have hlen : es'.length = es.length := by simp [hes', vals]
  have hes : ∀ e ∈ es', e.1 < n ∧ e.2 < n := by
    intro e he; simp only [hes', vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he; exact ⟨f.1.2, f.2.2⟩
  have hinp : n :: flat es' ++ n :: rest = n :: front n es' :: after n rest es' := by
    rw [← stream_eq]; rfl
  have hf := front_drop_le (i := 0) hes
  wp_simp [edgesToRows, storeInit, hinp]
  have hn : n < 2 ^ w := by omega
  refine ⟨hn, by omega, by simpa using hf.trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
  refine ((storeCountLoop_wp (rest := rest) hn hes (by omega) (by simp) (by simp) (by simp)
    (by simp) (by simp) ?_ (by simp) (by simp)).frame').mono
    fun c σ₁ ⟨⟨hc, ha₁, hL₁, h4₁⟩, hf₁⟩ => ?_
  · simpa using flag_drop (i := 0) hes
  have v0 : σ₁.var 0 = n := by
    rw [hf₁.var 0 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have v5 : σ₁.var 5 = 0 := by
    rw [hf₁.var 5 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have o1 : σ₁.out = [] := by
    rw [hf₁.out (by simp [Stmt.Prints, storeCountBody, storeBody])]; simp
  have u1 : σ₁.used = 2 * es.length := by
    simp [HState.used, usedOf, hL₁, ha₁, length_flat, hlen]
  refine ⟨by omega, by omega, ?_⟩
  refine build_wp (t := 6) (a := 0) (n := n) (es := es') hes (by simp [u1, hlen]; omega)
    (by simp [v0, v5]) (by simp [h4₁]; ring) (by simp [ha₁]) (by simp [hL₁]) (by simp [hL₁])
    (by simp [hL₁]) fun τ hb => ?_
  refine (outRows_wp (H := half es') (fst_mem_half hes) hn (by rw [length_half, hlen]; omega)
    hb.placed (by simpa using hb.offs) (by rw [hb.var 6 (by omega)]; simp [v0, v5])
    (by simpa using hb.one)).mono fun c' τ' ⟨hc', hout⟩ => ?_
  refine ⟨?_, by simp [hout, hb.out, o1]⟩
  rw [hc, hc', length_half, hlen]
  ring

theorem input_edges {n : ℕ} (es : List (Fin n × Fin n)) (y : List ℕ) :
    (n :: Input.pairWords es ++ [n]) ++ y = n :: flat (vals es) ++ n :: y := by
  simp [pairWords_eq, vals]

/-- **Edge streams to rows on the word RAM.** With words of `wordSize κ n` bits for `κ ≥ 4`,
on every edge-stream presentation `x` of every graph `G` on `[n]` with `m` edges, followed by
any words `y`, and from every initial memory, the compiled `edgesToRows` halts within
`7 (21 n + 48 m + 34) ≤ 336 (n + m + 1)` steps, and its output presents `G` in the grammar of
rows with lengths: the row of every vertex lists each of its neighbours exactly once. -/
theorem edgesToRows_run {κ : ℕ} (hκ : 4 ≤ κ) {n : ℕ} {G : Graph n} {x : List ℕ}
    (hx : Input.Presents .edges n G x) (y : List ℕ) (g : Garbage (wordSize κ n)) :
    ∃ t s, HaltsIn (wordSize κ n) (compile edgesToRows) (init _ (x ++ y) g) t s ∧
      t ≤ 336 * (n + Input.edgeCount G + 1) ∧ Input.Presents .rows n G s.out := by
  obtain ⟨es, hes, rfl⟩ := hx
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  have hw := linear_lt_two_pow_wordSize (C := 4) (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ κ - 2))) hlen
  rw [input_edges]
  obtain ⟨c, σ', t, s, ⟨hc, hout⟩, ht, hle, hs⟩ := (edgesToRows_wp (es := es) y hw).compile_run g
  refine ⟨t, s, ht, ?_, ?_⟩
  · rw [← hes.length_eq]; omega
  · rw [hs, hout]; exact presents_rows hes

/-- **Edge streams to rows against `T(G, H)` and `T(G)`.** -/
theorem edgesToRows_time {κ : ℕ} (hκ : 4 ≤ κ) {n : ℕ} (G H : Graph n) :
    Input.Time .edges κ (compile edgesToRows) G H ≤
        ((7 * (48 * (n + Input.edgeCount G + 1)) : ℕ) : ℕ∞) ∧
      Input.TimeSup .edges κ (compile edgesToRows) G ≤
        ((7 * (48 * (n + Input.edgeCount G + 1)) : ℕ) : ℕ∞) := by
  refine time_le_of_wp_edgeCount (fun n m => 48 * (n + m + 1)) (fun n G H x y hx _ => ?_) G H
  obtain ⟨es, hes, rfl⟩ := hx
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  have hw := linear_lt_two_pow_wordSize (C := 4) (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ κ - 2))) hlen
  rw [input_edges]
  refine (edgesToRows_wp (es := es) y hw).mono fun c _ h => ?_
  rw [h.1, ← hes.length_eq]; omega

end GraphLinear.Structured.Incidence
