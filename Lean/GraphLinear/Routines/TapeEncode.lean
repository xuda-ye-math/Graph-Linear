import GraphLinear.Routines.TapeSpec
import GraphLinear.Structured.IncidenceFill
import GraphLinear.Structured.IncidenceGraph

/-!
# Writing a graph on the tape

`encode v a` writes the input of the tape program of the Wiebking hypothesis
(`model lem::relations`) for a graph `K` on `[u]` given by compressed incidence lists, in the
layout built by `Incidence.build`: the entries in the array `a + 2` and the offsets in the
array `a + 3`. From a blank tape with the head at `0` it writes the order in unary, a zero and
the adjacency matrix row by row (`encBits`), and moves the head back to `0`. For each row it
marks the entries of the row in a scoped array `M` (`a + 6`) of `u` cells, then writes and
clears the `u` cells of `M` (`markRow`, `scanRow`).

Variables: `v` holds `u`; the routine sets `v + 1` to one and `v + 2` to zero and uses
`v + 3, …, v + 10` as scratch.

`encode_wp`: the cost is exactly `10 u² + 20 u + 5 |H| + 18` for `|H|` incidences, and the tape
holds `encBits u H`; for the incidences of an edge list of `K` this is `graphBits K`
(`encBits_eq_graphBits`). `back_wp`: moving the head back by the value of `v + 10` costs
three operations per cell.
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured Incidence

variable {w : ℕ}

/-- The bits written by `encode`: `u` ones, a zero, then row by row the bit `b ∈ row H r`. -/
def encBits (u : ℕ) (H : List (ℕ × ℕ)) : List Bool :=
  List.replicate u true ++ false :: matBits u fun r b => decide (b ∈ row H r)

/-- When the rows of `H` hold the neighbours in `K`, the bits written are the encoding of `K`. -/
theorem encBits_eq_graphBits {u : ℕ} {H : List (ℕ × ℕ)} (K : Graph u)
    (hK : ∀ a b : Fin u, (b : ℕ) ∈ row H a ↔ K.Adj a b) : encBits u H = graphBits K := by
  rw [graphBits_eq_matBits K (fun r b => decide (b ∈ row H r))
    fun a b => by rw [decide_eq_true_iff]; exact hK a b, encBits]

/-- For an edge list of `K`, the bits written are the encoding of `K`. -/
theorem encBits_half_vals {u : ℕ} {K : Graph u} {es : List (Fin u × Fin u)}
    (h : Input.IsEdgeList K es) : encBits u (half (vals es)) = graphBits K :=
  encBits_eq_graphBits K fun a b => by
    rw [mem_row_half_iff_adj h]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨b.2, h⟩⟩

/-- Both ends of every incidence of an edge list on `[u]` lie in `[u]`. -/
theorem mem_half_lt {es : List (ℕ × ℕ)} {u : ℕ} (hes : ∀ e ∈ es, e.1 < u ∧ e.2 < u) :
    ∀ p ∈ half es, p.1 < u ∧ p.2 < u := by
  intro p hp
  simp only [half, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨e, he, rfl | rfl⟩ := hp
  · exact hes e he
  · exact ⟨(hes e he).2, (hes e he).1⟩

theorem listTape_append_of_eq (l : List Bool) (β : Bool) {z : ℤ} (hz : z = l.length) :
    Function.update (listTape l) z β = listTape (l ++ [β]) := by
  rw [hz, listTape_append]

/-! ### Moving the head back -/

/-- One step back: move the head left and count down `v + 10`. -/
def backRound (v : ℕ) : Stmt := .seq (.tmove false) (.alu .sub (v + 10) (v + 10) (v + 1))

/-- Move the head left by the value of `v + 10`. -/
def back (v : ℕ) : Stmt := .loop (v + 10) (backRound v)

theorem back_wp {v L : ℕ} (hLw : L < 2 ^ w) {σ : HState} (hL : σ.var (v + 10) = L)
    (h1 : σ.var (v + 1) = 1) :
    WP w (back v) (fun c σ' => c = 3 * L + 1 ∧ σ'.head = σ.head - L ∧ σ'.tape = σ.tape ∧
      σ'.var (v + 10) = 0) σ := by
  refine wp_loop_count_const L (fun k ρ => ρ.var (v + 10) = L - k ∧ ρ.var (v + 1) = 1 ∧
      ρ.head = σ.head - k ∧ ρ.tape = σ.tape) 2 ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨g, -⟩
    rw [g]; omega
  · rintro k ρ hk ⟨g10, g1, gh, gt⟩
    wp_simp [backRound, g10, g1, gh, gt]
    exact ⟨by omega, by omega, by push_cast; ring⟩
  · rintro ρ ⟨g10, -, gh, gt⟩
    exact ⟨by ring, gh, gt, by rw [g10]; simp⟩
  · exact ⟨by simp [hL], h1, by simp, rfl⟩

/-! ### The header -/

/-- One cell of the header: write a one and move right. -/
def headRound (v : ℕ) : Stmt :=
  .seq (.twrite (v + 1)) <| .seq (.tmove true) <|
    .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Write `u` ones and a zero. -/
def encHead (v : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) <|
    .seq (.loop (v + 3) (headRound v)) <| .seq (.twrite (v + 2)) (.tmove true)

theorem encHead_wp {v u : ℕ} (hu : u < 2 ^ w) {σ : HState} (h0 : σ.var v = u)
    (h1 : σ.var (v + 1) = 1) (h2 : σ.var (v + 2) = 0) (hT : σ.tape = fun _ => false)
    (hh : σ.head = 0) :
    WP w (encHead v) (fun c σ' => c = 5 * u + 5 ∧
      σ'.tape = listTape (List.replicate u true ++ [false]) ∧ σ'.head = ((u + 1 : ℕ) : ℤ)) σ := by
  wp_simp [encHead, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun k ρ => ρ.var (v + 4) = k ∧
      ρ.var (v + 3) = (if k < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.tape = listTape (List.replicate k true) ∧ ρ.head = (k : ℤ)) 4
      ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro k ρ hk ⟨g4, g3, g0, g1, g2, gt, gh⟩
    wp_simp [headRound, g4, g0, g1, g2, gt, gh, decide_true]
    refine ⟨by omega, by split_ifs <;> omega, ?_, by push_cast; ring⟩
    rw [listTape_append_of_eq _ _ (by simp), List.replicate_succ']
  · rintro ρ ⟨-, -, -, -, g2, gt, gh⟩
    simp only [g2, gt, gh, not_true_eq_false, decide_false]
    refine ⟨by ring, ?_, by push_cast; ring⟩
    rw [listTape_append_of_eq _ _ (by simp)]
  · simp [h0, h1, h2, hT, hh]

/-! ### One row -/

/-- One entry of the row: `x := N[p]; M[x] := 1; p := p + 1`. -/
def markRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 8) (a + 2) (v + 5)) <| .seq (.store (a + 6) (v + 8) (v + 1)) <|
    .seq (.alu .add (v + 5) (v + 5) (v + 1)) (.alu .lt (v + 7) (v + 5) (v + 6))

/-- Mark the entries of the row of the vertex in `v + 4`: `M[x] := 1` for each entry `x`. -/
def markRow (v a : ℕ) : Stmt :=
  .seq (.load (v + 5) (a + 3) (v + 4)) <| .seq (.alu .add (v + 8) (v + 4) (v + 1)) <|
    .seq (.load (v + 6) (a + 3) (v + 8)) <| .seq (.alu .lt (v + 7) (v + 5) (v + 6)) <|
      .loop (v + 7) (markRound v a)

theorem off_add_deg_le_length {H : List (ℕ × ℕ)} {u r : ℕ} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u)
    (hr : r < u) : off H r + deg H r ≤ H.length := by
  have := off_add_deg_le H hr
  rwa [off_eq_length fun p hp => (hH p hp).1] at this

theorem markRow_wp {v a u r : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u)
    (hu : u < 2 ^ w) (hHw : H.length < 2 ^ w) (hr : r < u) {σ : HState}
    (hO : σ.arr (a + 3) = tab (u + 1) (off H)) (hP : Placed a u H H σ)
    (hM : σ.arr (a + 6) = tab u fun _ => 0) (h1 : σ.var (v + 1) = 1) (h4 : σ.var (v + 4) = r) :
    WP w (markRow v a) (fun c σ' => c = 5 * deg H r + 5 ∧
      σ'.arr (a + 6) = tab u fun b => if b ∈ row H r then 1 else 0) σ := by
  have hend := off_add_deg_le_length hH hr
  have hs := off_succ H r
  wp_simp [markRow, hO, h4, h1, getD_tab _ (show r < u + 1 by omega),
    getD_tab _ (show r + 1 < u + 1 by omega), length_tab]
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const (deg H r) (fun k ρ => ρ.var (v + 5) = off H r + k ∧
      ρ.var (v + 6) = off H r + deg H r ∧ ρ.var (v + 7) = (if k < deg H r then 1 else 0) ∧
      ρ.var (v + 1) = 1 ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (a + 6) = tab u fun b => if b ∈ (row H r).take k then 1 else 0) 4 ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, -, g7, -⟩
    rw [g7]; split_ifs <;> simp <;> omega
  · rintro k ρ hk ⟨g5, g6, g7, g1, gN, gM⟩
    have hkr : k < (row H r).length := hk
    have hrow := hP.2.2 r hr k hk
    rw [List.getElem?_eq_getElem hkr] at hrow
    have hx : (row H r)[k] < u := (hH _ (mem_row.1 (List.getElem_mem hkr))).2
    have hNl : (σ.arr (a + 2)).length = H.length := hP.2.1
    wp_simp [markRound, g5, g6, g1, gN, hrow, gM, length_tab, set_tab]
    refine ⟨by omega, hx, by omega, by split_ifs <;> omega, by omega, by split_ifs <;> omega,
      tab_congr fun b _ => ?_⟩
    simp only [Function.update_apply, List.take_add_one, List.getElem?_eq_getElem hkr,
      Option.toList_some, List.mem_append, List.mem_singleton]
    by_cases hb : b = (row H r)[k] <;> simp [hb]
  · rintro ρ ⟨-, -, -, -, -, gM⟩
    refine ⟨by ring, ?_⟩
    rw [gM, List.take_of_length_le (by simp [deg])]
  · simp [hM, h1, hs]

/-- One cell of the row: `x := M[b]; M[b] := 0`, write `x ≠ 0` and move right. -/
def scanRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 8) (a + 6) (v + 9)) <| .seq (.store (a + 6) (v + 9) (v + 2)) <|
    .seq (.twrite (v + 8)) <| .seq (.tmove true) <|
      .seq (.alu .add (v + 9) (v + 9) (v + 1)) (.alu .lt (v + 7) (v + 9) v)

/-- Write the marks of the `u` cells of `M` on the tape and clear them. -/
def scanRow (v a : ℕ) : Stmt :=
  .seq (.const (v + 9) 0) <| .seq (.alu .lt (v + 7) (v + 9) v) (.loop (v + 7) (scanRound v a))

theorem scanRow_wp {v a u : ℕ} {m : ℕ → ℕ} {l : List Bool} (hu : u < 2 ^ w) {σ : HState}
    (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1) (h2 : σ.var (v + 2) = 0)
    (hM : σ.arr (a + 6) = tab u m) (hT : σ.tape = listTape l) (hh : σ.head = l.length) :
    WP w (scanRow v a) (fun c σ' => c = 7 * u + 3 ∧ σ'.arr (a + 6) = tab u (fun _ => 0) ∧
      σ'.tape = listTape (l ++ (List.range u).map fun b => decide (m b ≠ 0)) ∧
      σ'.head = ((l.length + u : ℕ) : ℤ)) σ := by
  wp_simp [scanRow, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun k ρ => ρ.var (v + 9) = k ∧
      ρ.var (v + 7) = (if k < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.arr (a + 6) = tab u (fun b => if b < k then 0 else m b) ∧
      ρ.tape = listTape (l ++ (List.range k).map fun b => decide (m b ≠ 0)) ∧
      ρ.head = ((l.length + k : ℕ) : ℤ)) 6 ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, g7, -⟩
    rw [g7]; split_ifs <;> simp <;> omega
  · rintro k ρ hk ⟨g9, g7, g0, g1, g2, gM, gt, gh⟩
    wp_simp [scanRound, g9, g7, g0, g1, g2, gM, gt, gh, length_tab, set_tab,
      getD_tab _ hk]
    refine ⟨hk, hk, by omega, by split_ifs <;> omega, tab_congr fun b _ => ?_, ?_, ?_⟩
    · rw [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · rw [listTape_append_of_eq _ _ (by simp), List.range_succ, List.map_append,
        List.append_assoc]
      simp
    · push_cast; ring
  · rintro ρ ⟨-, -, -, -, -, gM, gt, gh⟩
    exact ⟨by ring, gM.trans (tab_congr fun b hb => by simp [hb]), gt, gh⟩
  · simp [h0, h1, h2, hM, hT, hh]

/-! ### All rows -/

/-- One row: mark its entries, write and clear the marks, and go to the next row. -/
def encRound (v a : ℕ) : Stmt :=
  .seq (markRow v a) <| .seq (scanRow v a) <|
    .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Write the adjacency matrix row by row. -/
def encRows (v a : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) (.loop (v + 3) (encRound v a))

/-- The bits of the row of `r`. -/
def rowBits (u : ℕ) (H : List (ℕ × ℕ)) (r : ℕ) : List Bool :=
  (List.range u).map fun b => decide (b ∈ row H r)

theorem length_flatMap_rowBits (u : ℕ) (H : List (ℕ × ℕ)) (i : ℕ) :
    ((List.range i).flatMap (rowBits u H)).length = i * u := by
  rw [length_flatMap_block _ _ (k := u) (fun _ _ => by simp [rowBits]), List.length_range]

theorem sum_deg_eq_length {H : List (ℕ × ℕ)} {u : ℕ} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u) :
    ∑ i ∈ Finset.range u, deg H i = H.length :=
  off_eq_length fun p hp => (hH p hp).1

theorem encRows_wp {v a u : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u)
    (hu : u < 2 ^ w) (hHw : H.length < 2 ^ w) {l : List Bool} {σ : HState}
    (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1) (h2 : σ.var (v + 2) = 0)
    (hO : σ.arr (a + 3) = tab (u + 1) (off H)) (hP : Placed a u H H σ)
    (hM : σ.arr (a + 6) = tab u fun _ => 0) (hT : σ.tape = listTape l)
    (hh : σ.head = l.length) :
    WP w (encRows v a) (fun c σ' => c = 5 * H.length + 7 * u * u + 11 * u + 3 ∧
      σ'.tape = listTape (l ++ matBits u fun r b => decide (b ∈ row H r)) ∧
      σ'.head = ((l.length + u * u : ℕ) : ℤ)) σ := by
  wp_simp [encRows, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count u (fun i ρ => ρ.var (v + 4) = i ∧
      ρ.var (v + 3) = (if i < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.arr (a + 3) = σ.arr (a + 3) ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (a + 1) = σ.arr (a + 1) ∧ ρ.arr (a + 6) = (tab u fun _ => 0) ∧
      ρ.tape = listTape (l ++ (List.range i).flatMap (rowBits u H)) ∧
      ρ.head = ((l.length + i * u : ℕ) : ℤ)) (fun i => 5 * deg H i + 7 * u + 10) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g4, g3, g0, g1, g2, gO, gN, gD, gM, gt, gh⟩
    have hPρ : Placed a u H H ρ := by simp only [Placed, gN, gD]; exact hP
    rw [encRound, wp_seq]
    refine ((markRow_wp hH hu hHw hi (by rw [gO, hO]) hPρ gM g1 g4).frame').mono
      fun c₁ ρ₁ ⟨⟨hc₁, hM₁⟩, hf₁⟩ => ?_
    have m1 : ∀ x, x ≠ v + 5 → x ≠ v + 6 → x ≠ v + 7 → x ≠ v + 8 → ρ₁.var x = ρ.var x :=
      fun x h5 h6 h7 h8 => hf₁.var x (by simp [markRow, markRound, Stmt.Assigns]; omega)
    have m2 : ∀ B, B ≠ a + 6 → ρ₁.arr B = ρ.arr B :=
      fun B hB => hf₁.arr B (by simp [markRow, markRound, Stmt.Writes]; omega)
    have m3 := hf₁.tape (by simp [markRow, markRound, Stmt.Moves])
    rw [wp_seq]
    refine ((scanRow_wp (l := l ++ (List.range i).flatMap (rowBits u H)) hu
      (by rw [m1 v (by omega) (by omega) (by omega) (by omega), g0])
      (by rw [m1 _ (by omega) (by omega) (by omega) (by omega), g1])
      (by rw [m1 _ (by omega) (by omega) (by omega) (by omega), g2]) hM₁
      (by rw [m3.1, gt])
      (by rw [m3.2, gh, List.length_append, length_flatMap_rowBits])).frame').mono
      fun c₂ ρ₂ ⟨⟨hc₂, hM₂, ht₂, hh₂⟩, hf₂⟩ => ?_
    have n1 : ∀ x, x ≠ v + 7 → x ≠ v + 8 → x ≠ v + 9 → ρ₂.var x = ρ₁.var x :=
      fun x h7 h8 h9 => hf₂.var x (by simp [scanRow, scanRound, Stmt.Assigns]; omega)
    have n2 : ∀ B, B ≠ a + 6 → ρ₂.arr B = ρ₁.arr B :=
      fun B hB => hf₂.arr B (by simp [scanRow, scanRound, Stmt.Writes]; omega)
    have e4 : ρ₂.var (v + 4) = i := by
      rw [n1 _ (by omega) (by omega) (by omega), m1 _ (by omega) (by omega) (by omega)
        (by omega), g4]
    have e0 : ρ₂.var v = u := by
      rw [n1 _ (by omega) (by omega) (by omega), m1 _ (by omega) (by omega) (by omega)
        (by omega), g0]
    have e1 : ρ₂.var (v + 1) = 1 := by
      rw [n1 _ (by omega) (by omega) (by omega), m1 _ (by omega) (by omega) (by omega)
        (by omega), g1]
    have e2 : ρ₂.var (v + 2) = 0 := by
      rw [n1 _ (by omega) (by omega) (by omega), m1 _ (by omega) (by omega) (by omega)
        (by omega), g2]
    wp_simp [e4, e0, e1, e2]
    refine ⟨by omega, by split_ifs <;> omega, by rw [hc₁, hc₂]; ring,
      by rw [n2 _ (by omega), m2 _ (by omega), gO], by rw [n2 _ (by omega), m2 _ (by omega), gN],
      by rw [n2 _ (by omega), m2 _ (by omega), gD], hM₂, ?_, ?_⟩
    · rw [ht₂, List.range_succ, List.flatMap_append, List.append_assoc]
      simp [rowBits]
    · rw [hh₂, List.length_append, length_flatMap_rowBits]
      push_cast; ring
  · rintro ρ ⟨-, -, -, -, -, -, -, -, -, gt, gh⟩
    refine ⟨?_, gt, gh⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, sum_deg_eq_length hH]
    ring
  · simp [h0, h1, h2, hM, hT, hh]

/-! ### The whole encoding -/

/-- Write `u` ones, a zero and the adjacency matrix of the graph of the incidence lists on the
blank tape, and move the head back to `0`. -/
def encode (v a : ℕ) : Stmt :=
  .seq (.const (v + 1) 1) <| .seq (.const (v + 2) 0) <|
    .scope (a + 6) v <| .seq (encHead v) <| .seq (encRows v a) <|
      .seq (.alu .mul (v + 10) v v) <| .seq (.alu .add (v + 10) (v + 10) v) <|
        .seq (.alu .add (v + 10) (v + 10) (v + 1)) (back v)

theorem length_encBits (u : ℕ) (H : List (ℕ × ℕ)) : (encBits u H).length = u + 1 + u * u := by
  simp [encBits]
  ring

/-- **Writing the input of the tape program.** From a blank tape with the head at `0`, with
`u` in `v`, the offsets of the incidences `H` on `[u]` in `a + 3` and their rows placed in
`a + 2`, `encode v a` writes `encBits u H` and returns the head to `0`, in exactly
`10 u² + 20 u + 5 |H| + 18` operations; the mark array `a + 6` is released (empty). -/
theorem encode_wp {v a u : ℕ} {H : List (ℕ × ℕ)} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u)
    (hw : u * u + u + 1 < 2 ^ w) (hHw : H.length < 2 ^ w) {σ : HState}
    (hcap : σ.used + u < 2 ^ w) (h0 : σ.var v = u) (hO : σ.arr (a + 3) = tab (u + 1) (off H))
    (hP : Placed a u H H σ) (hl : a + 6 ∉ σ.live) (hT : σ.tape = fun _ => false)
    (hh : σ.head = 0) :
    WP w (encode v a) (fun c σ' => c = 10 * u * u + 20 * u + 5 * H.length + 18 ∧
      σ'.tape = listTape (encBits u H) ∧ σ'.head = 0 ∧ σ'.arr (a + 6) = []) σ := by
  have hu : u < 2 ^ w := by nlinarith
  wp_simp [encode, h0, hl]
  refine ⟨by omega, hcap, ?_⟩
  set τ := ((σ.setVar (v + 1) 1).setVar (v + 2) 0).alloc (a + 6) u with hτ
  have t0 : τ.var v = u := by simp [hτ, h0]
  have t1 : τ.var (v + 1) = 1 := by simp [hτ]
  have t2 : τ.var (v + 2) = 0 := by simp [hτ]
  have tA : ∀ B, B ≠ a + 6 → τ.arr B = σ.arr B := fun B hB => by simp [hτ, hB]
  have tM : τ.arr (a + 6) = tab u fun _ => 0 := by simp [hτ, replicate_eq_tab]
  refine ((encHead_wp hu t0 t1 t2 (by simp [hτ, hT]) (by simp [hτ, hh])).frame').mono
    fun c₁ ρ₁ ⟨⟨hc₁, ht₁, hh₁⟩, hf₁⟩ => ?_
  have m1 : ∀ x, x ≠ v + 3 → x ≠ v + 4 → ρ₁.var x = τ.var x :=
    fun x h3 h4 => hf₁.var x (by simp [encHead, headRound, Stmt.Assigns]; omega)
  have m2 : ∀ B, ρ₁.arr B = τ.arr B :=
    fun B => hf₁.arr B (by simp [encHead, headRound, Stmt.Writes])
  refine ((encRows_wp (l := List.replicate u true ++ [false]) hH hu hHw
    (by rw [m1 _ (by omega) (by omega), t0]) (by rw [m1 _ (by omega) (by omega), t1])
    (by rw [m1 _ (by omega) (by omega), t2]) (by rw [m2, tA _ (by omega), hO])
    (by simp only [Placed, m2, tA _ (show a + 1 ≠ a + 6 by omega),
      tA _ (show a + 2 ≠ a + 6 by omega)]; exact hP) (by rw [m2, tM]) ht₁
    (by rw [hh₁]; simp)).frame').mono fun c₂ ρ₂ ⟨⟨hc₂, ht₂, hh₂⟩, hf₂⟩ => ?_
  have n1 : ∀ x, x ≠ v + 3 → x ≠ v + 4 → x ≠ v + 5 → x ≠ v + 6 → x ≠ v + 7 → x ≠ v + 8 →
      x ≠ v + 9 → ρ₂.var x = ρ₁.var x := fun x h3 h4 h5 h6 h7 h8 h9 =>
    hf₂.var x (by simp [encRows, encRound, markRow, markRound, scanRow, scanRound,
      Stmt.Assigns]; omega)
  have e0 : ρ₂.var v = u := by
    rw [n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      m1 _ (by omega) (by omega), t0]
  have e1 : ρ₂.var (v + 1) = 1 := by
    rw [n1 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      m1 _ (by omega) (by omega), t1]
  simp only [e0, e1]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  refine (back_wp (L := u * u + u + 1) hw (by simp) (by simp [e1])).mono
    fun c₃ ρ₃ ⟨hc₃, hh₃, ht₃, _⟩ => ?_
  refine ⟨?_, by simp [ht₃, ht₂, encBits], ?_⟩
  · rw [hc₁, hc₂, hc₃]; ring
  · simp only [hh₃, HState.setVar_head, hh₂, List.length_append, List.length_replicate,
      List.length_singleton]
    push_cast; ring

end GraphLinear.Routines.Tape
