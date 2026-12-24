import GraphLinear.Routines.TapeEncode

/-!
# Calling the tape program and reading its output

`decode W v a k` calls the tape program `W` of the Wiebking hypothesis (`model lem::relations`)
on the encoding of a graph `K` on `[u]` written on the tape, reads the permutation matrix that
`W` leaves on the tape into a scoped array `P` (`a + 4`) of `u` cells, erasing every cell after
reading it, moves the head back to `0` and runs the continuation `k` with `P` live. The
image of `r` is read as `∑_b b · [cell (r, b) set]`, with no test (`readCells`).

`decode_wp`: if the tape holds `graphBits K` with the head at `0`, and `W` satisfies the
hypothesis at the word length, the continuation starts in a state described by `Decoded`:
`P[r] = π r` for the permutation `π = tapeLabel w W K` of `TapeSpec`, which relabels `K` to its
canonical form, the tape blank again with the head at `0`, and nothing else changed but the
scratch variables `v + 1, …, v + 10`. The cost before the continuation, including the
allocation of `P`, is exactly `tapeTime w W K + regBound W + 11 u² + 9 u + 8`, where
`tapeTime w W K ≤ f A j u`.

`canonize W v a k` is `encode v a` followed by `decode W v a k`; `canonize_wp` runs it on the
incidence lists of an edge list of `K`, at the exact cost
`tapeTime w W K + regBound W + 21 u² + 29 u + 10 m + 26` before the continuation.
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured Incidence

variable {w : ℕ}

/-- The cell `(r, b)` of the tape holding the permutation matrix of `π`. -/
theorem listTape_permBits_apply {u r b : ℕ} (π : Equiv.Perm (Fin u)) (hr : r < u) (hb : b < u) :
    listTape (permBits π) ((r * u + b : ℕ) : ℤ) = decide (permTab π r = b) := by
  rw [listTape_natCast, List.getD_eq_getElem?_getD, getElem?_permBits π hr hb, Option.getD_some]

/-! ### Reading one row -/

/-- One cell of the row: `x := tape; s := s + x · b`; erase the cell and move right. -/
def readRound (v : ℕ) : Stmt :=
  .seq (.tread (v + 8)) <| .seq (.alu .mul (v + 8) (v + 8) (v + 9)) <|
    .seq (.alu .add (v + 5) (v + 5) (v + 8)) <| .seq (.twrite (v + 2)) <| .seq (.tmove true) <|
      .seq (.alu .add (v + 9) (v + 9) (v + 1)) (.alu .lt (v + 7) (v + 9) v)

/-- Read the cells of one row of the matrix. -/
def readCells (v : ℕ) : Stmt := .loop (v + 7) (readRound v)

theorem readCells_wp {v u r : ℕ} {π : Equiv.Perm (Fin u)} (hu : u < 2 ^ w) (hw : 1 < 2 ^ w)
    (hr : r < u) {σ : HState} (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1)
    (h2 : σ.var (v + 2) = 0) (h5 : σ.var (v + 5) = 0) (h9 : σ.var (v + 9) = 0)
    (h7 : σ.var (v + 7) = if 0 < u then 1 else 0)
    (hT : σ.tape = eraseBelow (r * u) (listTape (permBits π))) (hh : σ.head = (r * u : ℕ)) :
    WP w (readCells v) (fun c σ' => c = 8 * u + 1 ∧ σ'.var (v + 5) = permTab π r ∧
      σ'.tape = eraseBelow ((r + 1) * u) (listTape (permBits π)) ∧
      σ'.head = ((r + 1) * u : ℕ)) σ := by
  have hp := permTab_lt π hr
  refine wp_loop_count_const u (fun b ρ => ρ.var (v + 9) = b ∧
      ρ.var (v + 7) = (if b < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.var (v + 5) = (if permTab π r < b then permTab π r else 0) ∧
      ρ.tape = eraseBelow (r * u + b) (listTape (permBits π)) ∧
      ρ.head = ((r * u + b : ℕ) : ℤ)) 7 ?_ ?_ ?_ ?_
  · rintro b ρ hb ⟨-, g7, -⟩
    rw [g7]; split_ifs <;> simp <;> omega
  · rintro b ρ hb ⟨g9, g7, g0, g1, g2, g5, gt, gh⟩
    have hbit := listTape_permBits_apply π hr hb
    wp_simp [readRound, g9, g0, g1, g2, g5, gt, gh, eraseBelow_apply, hbit]
    simp only [decide_eq_true_eq, not_true_eq_false, decide_false]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by rw [eraseBelow_succ]; rfl,
      by push_cast; ring⟩
  · rintro ρ ⟨-, -, -, -, -, g5, gt, gh⟩
    refine ⟨by ring, by rw [g5]; simp [hp], by rw [gt]; congr 1; ring, by rw [gh]; congr 1; ring⟩
  · simp [h0, h1, h2, h5, h9, h7, hT, hh]

/-! ### Reading the matrix -/

/-- Read one row of the matrix into `P[r]` (`r` in `v + 4`) and go to the next row. -/
def readRow (v a : ℕ) : Stmt :=
  .seq (.const (v + 5) 0) <| .seq (.const (v + 9) 0) <| .seq (.alu .lt (v + 7) (v + 9) v) <|
    .seq (readCells v) <| .seq (.store (a + 4) (v + 4) (v + 5)) <|
      .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Read the permutation matrix row by row into `P`, erasing it. -/
def readRows (v a : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) (.loop (v + 3) (readRow v a))

theorem readRows_wp {v a u : ℕ} {π : Equiv.Perm (Fin u)} (hu : u < 2 ^ w) (hw : 1 < 2 ^ w)
    {σ : HState} (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1) (h2 : σ.var (v + 2) = 0)
    (hP : σ.arr (a + 4) = tab u fun _ => 0) (hT : σ.tape = listTape (permBits π))
    (hh : σ.head = 0) :
    WP w (readRows v a) (fun c σ' => c = 8 * u * u + 8 * u + 3 ∧
      σ'.arr (a + 4) = tab u (permTab π) ∧ σ'.tape = (fun _ => false) ∧
      σ'.head = (u * u : ℕ)) σ := by
  wp_simp [readRows, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun i ρ => ρ.var (v + 4) = i ∧
      ρ.var (v + 3) = (if i < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.arr (a + 4) = tab u (fun r => if r < i then permTab π r else 0) ∧
      ρ.tape = eraseBelow (i * u) (listTape (permBits π)) ∧ ρ.head = ((i * u : ℕ) : ℤ))
      (8 * u + 7) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g4, g3, g0, g1, g2, gP, gt, gh⟩
    wp_simp [readRow, g0]
    refine ⟨by split_ifs <;> omega, ?_⟩
    refine ((readCells_wp (r := i) (π := π) hu hw hi (by simp [g0]) (by simp [g1])
      (by simp [g2]) (by simp) (by simp) (by simp) (by simp [gt]) (by simp [gh])).frame').mono
      fun c₁ ρ₁ ⟨⟨hc₁, h5, ht, hh⟩, hf⟩ => ?_
    have m1 : ∀ x, x ≠ v + 5 → x ≠ v + 7 → x ≠ v + 8 → x ≠ v + 9 → ρ₁.var x = ρ.var x :=
      fun x h5 h7 h8 h9 => by
        rw [hf.var x (by simp [readCells, readRound, Stmt.Assigns]; omega)]
        simp [h5, h7, h9]
    have e4 := m1 (v + 4) (by omega) (by omega) (by omega) (by omega)
    have e0 := m1 v (by omega) (by omega) (by omega) (by omega)
    have e1 := m1 (v + 1) (by omega) (by omega) (by omega) (by omega)
    have e2 := m1 (v + 2) (by omega) (by omega) (by omega) (by omega)
    have eP : ρ₁.arr (a + 4) = ρ.arr (a + 4) := by
      rw [hf.arr _ (by simp [readCells, readRound, Stmt.Writes])]; simp
    wp_simp [e4, e0, e1, e2, g4, g0, g1, g2, eP, gP, h5, ht, hh, length_tab, set_tab]
    refine ⟨hi, by omega, by split_ifs <;> omega, by rw [hc₁]; ring, tab_congr fun r _ => ?_⟩
    rw [Function.update_apply]
    split_ifs with h1 <;> first | rfl | omega | simp [h1]
  · rintro ρ ⟨-, -, -, -, -, gP, gt, gh⟩
    refine ⟨by ring, gP.trans (tab_congr fun r hr => by simp [hr]), ?_, gh⟩
    rw [gt, ← length_permBits π, eraseBelow_length]
  · simp [h0, h1, h2, hP, hT, hh, eraseBelow_zero_listTape]

/-! ### The call -/

/-- Call `W` on the tape, read the permutation it writes into the scoped array `P` (`a + 4`),
leave the tape blank with the head at `0`, and run `k`. -/
def decode (W : Program) (v a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (v + 1) 1) <| .seq (.const (v + 2) 0) <|
    .scope (a + 4) v <| .seq (.tapeCall W) <| .seq (readRows v a) <|
      .seq (.alu .mul (v + 10) v v) <| .seq (back v) k

/-- The state `τ` in which the continuation of `decode` starts, from the state `σ` before the
call, for the permutation `π` written by the tape program: `P = [π 0, …, π (u - 1)]`, the tape
blank with the head at `0`, the constants one and zero in `v + 1` and `v + 2`, the variables
outside `v + 1, …, v + 10`, the other arrays and the streams unchanged, and one more live array
of `u` cells. -/
structure Decoded (v a u : ℕ) (π : Equiv.Perm (Fin u)) (σ τ : HState) : Prop where
  perm : τ.arr (a + 4) = tab u (permTab π)
  arr : ∀ B, B ≠ a + 4 → τ.arr B = σ.arr B
  var : ∀ x, x < v + 1 ∨ v + 10 < x → τ.var x = σ.var x
  one : τ.var (v + 1) = 1
  zero : τ.var (v + 2) = 0
  live : τ.live = (a + 4) :: σ.live
  used : τ.used = σ.used + u
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = fun _ => false
  head : τ.head = 0

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

/-- **Calling the tape program and reading its output.** If the tape holds the encoding of `K`
with the head at `0`, `u` is in `v`, the word length is admissible for `W`, and `u² + 1` and
`used + u` are words, then the continuation of `decode W v a k` starts in a state `τ` with
`Decoded v a u (tapeLabel w W K) σ τ`. The cost before the continuation is exactly
`tapeTime w W K + regBound W + 11 u² + 9 u + 8`. -/
theorem decode_wp (hW : WiebkingSpec A j W κW F) {v a u : ℕ} {K : Graph u} {k : Stmt}
    {Q : ℕ → HState → Prop} (hwW : κW * Scales.b u ≤ w) (hw : u * u + 1 < 2 ^ w)
    {σ : HState} (hcap : σ.used + u < 2 ^ w) (h0 : σ.var v = u) (hl : a + 4 ∉ σ.live)
    (hT : σ.tape = listTape (graphBits K)) (hh : σ.head = 0)
    (hk : ∀ τ, Decoded v a u (tapeLabel w W K) σ τ →
      WP w k (fun c τ' => Q (c + (tapeTime w W K + Program.regBound W + 11 * u * u + 9 * u + 8))
        (τ'.free (a + 4))) τ) :
    WP w (decode W v a k) Q σ := by
  obtain ⟨⟨s, hs, hsh, hst⟩, -, -⟩ := hW.writes hwW K
  have hu : u < 2 ^ w := by nlinarith
  wp_simp [decode, h0, hl]
  refine ⟨by omega, hcap, ?_⟩
  set τ := ((σ.setVar (v + 1) 1).setVar (v + 2) 0).alloc (a + 4) u with hτ
  rw [wp_tapeCall]
  refine ⟨hW.1, tapeTime w W K, s, ?_, ?_⟩
  · rw [show τ.tape = listTape (graphBits K) by simp [hτ, hT], show τ.head = 0 by simp [hτ, hh]]
    exact hs
  set τ₁ := τ.setTape s.tape s.head with hτ₁
  have t0 : τ₁.var v = u := by simp [hτ₁, hτ, h0]
  have t1 : τ₁.var (v + 1) = 1 := by simp [hτ₁, hτ]
  have t2 : τ₁.var (v + 2) = 0 := by simp [hτ₁, hτ]
  refine (((readRows_wp (a := a) (π := tapeLabel w W K) hu (by omega) t0 t1 t2
    (by simp [hτ₁, hτ, replicate_eq_tab]) (by simp [hτ₁, hst])
    (by simp [hτ₁, hsh])).frame').used_frame
    fun B _ => by simp [readRows, readRow, readCells, readRound, Stmt.Pushes]).mono
    fun c₂ ρ₂ ⟨⟨⟨hc₂, hP₂, ht₂, hh₂⟩, hf₂⟩, hu₂⟩ => ?_
  have n1 : ∀ x, x ≠ v + 3 → x ≠ v + 4 → x ≠ v + 5 → x ≠ v + 7 → x ≠ v + 8 → x ≠ v + 9 →
      ρ₂.var x = τ₁.var x := fun x h3 h4 h5 h7 h8 h9 =>
    hf₂.var x (by simp [readRows, readRow, readCells, readRound, Stmt.Assigns]; omega)
  have e0 : ρ₂.var v = u := by
    rw [n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), t0]
  have e1 : ρ₂.var (v + 1) = 1 := by
    rw [n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), t1]
  wp_simp [e0]
  refine ⟨by omega, ?_⟩
  set ρ₂' := ρ₂.setVar (v + 10) (u * u) with hρ₂'
  refine (((back_wp (L := u * u) (by omega) (by simp [hρ₂'])
    (by simp [hρ₂', e1])).frame').used_frame fun B _ => by simp [back, backRound,
      Stmt.Pushes]).mono fun c₃ ρ₃ ⟨⟨⟨hc₃, hh₃, ht₃, h10⟩, hf₃⟩, hu₃⟩ => ?_
  have q1 : ∀ x, x ≠ v + 10 → ρ₃.var x = ρ₂'.var x := fun x hx =>
    hf₃.var x (by simp [back, backRound, Stmt.Assigns]; omega)
  have hA : ∀ B, ρ₃.arr B = ρ₂.arr B := fun B => by
    rw [hf₃.arr B (by simp [back, backRound, Stmt.Writes])]; simp [hρ₂']
  refine (hk ρ₃ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun c τ' h => ?_
  · rw [hA, hP₂]
  · intro B hB
    rw [hA, hf₂.arr B (by simp [readRows, readRow, readCells, readRound, Stmt.Writes]; omega)]
    simp [hτ₁, hτ, hB]
  · intro x hx
    rw [q1 x (by omega), hρ₂', HState.setVar_var, Function.update_of_ne (by omega),
      n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [hτ₁, hτ, HState.setTape_var, HState.alloc_var, HState.setVar_var]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [q1 _ (by omega), hρ₂', HState.setVar_var, Function.update_of_ne (by omega), e1]
  · rw [q1 _ (by omega), hρ₂', HState.setVar_var, Function.update_of_ne (by omega),
      n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), t2]
  · rw [hf₃.live, hρ₂', HState.setVar_live, hf₂.live]
    simp [hτ₁, hτ]
  · rw [hu₃, hρ₂', HState.used_setVar, hu₂, hτ₁, HState.used_setTape, hτ,
      HState.used_alloc _ (by simpa using hl)]
    simp [HState.used]
  · rw [hf₃.inp (by simp [back, backRound, Stmt.Reads]), hρ₂', HState.setVar_inp,
      hf₂.inp (by simp [readRows, readRow, readCells, readRound, Stmt.Reads])]
    simp [hτ₁, hτ]
  · rw [hf₃.out (by simp [back, backRound, Stmt.Prints]), hρ₂', HState.setVar_out,
      hf₂.out (by simp [readRows, readRow, readCells, readRound, Stmt.Prints])]
    simp [hτ₁, hτ]
  · rw [ht₃, hρ₂', HState.setVar_tape, ht₂]
  · rw [hh₃, hρ₂', HState.setVar_head, hh₂]
    simp
  · rw [show 1 + (1 + (tapeTime w W K + W.regBound + (c₂ + (1 + (c₃ + c))) + u + 1)) =
      c + (tapeTime w W K + W.regBound + 11 * u * u + 9 * u + 8) by rw [hc₂, hc₃]; ring]
    exact h

/-! ### Encoding and calling -/

/-- Write the encoding of the graph of the incidence lists on the tape, call `W`, read the
permutation it writes into `P` (`a + 4`) and run `k`. -/
def canonize (W : Program) (v a : ℕ) (k : Stmt) : Stmt := .seq (encode v a) (decode W v a k)

/-- **Canonization of a graph given by incidence lists.** Let the arrays `a + 2` and `a + 3`
hold the compressed incidence lists of an edge list `es` of `K` on `[u]` (as built by
`Incidence.build`), `u` be in `v`, the tape be blank with the head at `0`, and the word length
be admissible for `W`. Then the continuation of `canonize W v a k` starts in a state `τ` with
`Decoded v a u (tapeLabel w W K) σ τ`: `P[r] = π r` for the canonical labelling
`π = tapeLabel w W K`, which relabels `K` to its canonical form (`WiebkingSpec.writes`). The
cost before the continuation is exactly
`tapeTime w W K + regBound W + 21 u² + 29 u + 10 |es| + 26`, with `tapeTime w W K ≤ f A j u`. -/
theorem canonize_wp (hW : WiebkingSpec A j W κW F) {v a u : ℕ} {K : Graph u}
    {es : List (Fin u × Fin u)} (hK : Input.IsEdgeList K es) {k : Stmt}
    {Q : ℕ → HState → Prop} (hwW : κW * Scales.b u ≤ w) (hw : u * u + u + 1 < 2 ^ w)
    (hm : 2 * es.length < 2 ^ w) {σ : HState} (hcap : σ.used + u < 2 ^ w) (h0 : σ.var v = u)
    (hO : σ.arr (a + 3) = tab (u + 1) (off (half (vals es))))
    (hP : Placed a u (half (vals es)) (half (vals es)) σ) (hl4 : a + 4 ∉ σ.live)
    (hl6 : a + 6 ∉ σ.live) (hM : σ.arr (a + 6) = []) (hT : σ.tape = fun _ => false)
    (hh : σ.head = 0)
    (hk : ∀ τ, Decoded v a u (tapeLabel w W K) σ τ →
      WP w k (fun c τ' => Q (c + (tapeTime w W K + Program.regBound W + 21 * u * u + 29 * u +
        10 * es.length + 26)) (τ'.free (a + 4))) τ) :
    WP w (canonize W v a k) Q σ := by
  have hes : ∀ e ∈ vals es, e.1 < u ∧ e.2 < u := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hH := mem_half_lt hes
  have hHl : (half (vals es)).length = 2 * es.length := by rw [length_half]; simp [vals]
  rw [canonize, wp_seq]
  refine (((encode_wp hH hw (by omega) hcap h0 hO hP hl6 hT hh).frame').used_frame
    fun B _ => by simp [encode, encHead, headRound, encRows, encRound, markRow, markRound,
      scanRow, scanRound, back, backRound, Stmt.Pushes]).mono
    fun c₁ σ₁ ⟨⟨⟨hc₁, ht₁, hh₁, hM₁⟩, hf₁⟩, hu₁⟩ => ?_
  have m1 : ∀ x, x < v + 1 ∨ v + 10 < x → σ₁.var x = σ.var x := fun x hx =>
    hf₁.var x (by
      simp [encode, encHead, headRound, encRows, encRound, markRow, markRound, scanRow,
        scanRound, back, backRound, Stmt.Assigns]; omega)
  have m2 : ∀ B, B ≠ a + 6 → σ₁.arr B = σ.arr B := fun B hB =>
    hf₁.arr B (by
      simp [encode, encHead, headRound, encRows, encRound, markRow, markRound, scanRow,
        scanRound, back, backRound, Stmt.Writes]; omega)
  have mi : σ₁.inp = σ.inp := hf₁.inp (by
    simp [encode, encHead, headRound, encRows, encRound, markRow, markRound, scanRow,
      scanRound, back, backRound, Stmt.Reads])
  have mo : σ₁.out = σ.out := hf₁.out (by
    simp [encode, encHead, headRound, encRows, encRound, markRow, markRound, scanRow,
      scanRound, back, backRound, Stmt.Prints])
  refine decode_wp hW hwW (by nlinarith) (by rw [hu₁]; exact hcap)
    (by rw [m1 v (by omega), h0]) (by rw [hf₁.live]; exact hl4)
    (by rw [ht₁, encBits_half_vals hK]) hh₁ fun τ hD => (hk τ ?_).mono fun c τ' h => ?_
  · refine ⟨hD.perm, fun B hB => ?_, fun x hx => (hD.var x hx).trans (m1 x hx), hD.one, hD.zero,
      by rw [hD.live, hf₁.live], by rw [hD.used, hu₁], by rw [hD.inp, mi], by rw [hD.out, mo],
      hD.tape, hD.head⟩
    rw [hD.arr B hB]
    by_cases h6 : B = a + 6
    · rw [h6, hM, hM₁]
    · exact m2 B h6
  · rw [show c₁ + (c + (tapeTime w W K + W.regBound + 11 * u * u + 9 * u + 8)) =
      c + (tapeTime w W K + W.regBound + 21 * u * u + 29 * u + 10 * es.length + 26) by
        rw [hc₁, hHl]; ring]
    exact h

end GraphLinear.Routines.Tape
