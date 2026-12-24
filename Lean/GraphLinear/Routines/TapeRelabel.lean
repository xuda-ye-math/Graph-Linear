import GraphLinear.Routines.TapeDecode

/-!
# Rows of the relabelled graph

After `decode`, the array `P` (`a + 4`) holds the images `π 0, …, π (u - 1)` of a permutation
`π` of `[u]`, and the incidence lists of `K` (entries `a + 2`, offsets `a + 3`) are still live.
This module provides the pieces that list the edges of the relabelled graph `π • K` in
lexicographic order:

* `invPass`: the inverse images `Q[b] = π⁻¹ b` in an array `Q` (`a + 5`), in `5 u + 3`
  operations (`invPass_wp`);
* `markPRow`: for the vertex `i` in `v + 4`, mark `M[π x] := 1` (`M` is `a + 6`) for every entry
  `x` of the row of `π⁻¹ i`, that is, the neighbours of `i` in `π • K`, in
  `6 deg (π⁻¹ i) + 6` operations (`markPRow_wp`);
* `scanOut`: for `j = 0, …, u - 1`, clear `M[j]` and write `i, j` if `i < j` and `j` is
  marked, in exactly `10 u + 3` operations (both branches of the test cost two operations).

The functional side: `relabelRow H π i` is the row of `π⁻¹ i` mapped by `π`, and
`edgeWords_smul` writes the sorted edge list `edgeWords (π • K)` of `Input.Spec` with these rows
when the rows of `H` hold the neighbours in `K`.

Scratch variables: `v + 3, …, v + 12`; `v` holds `u`, `v + 1` one and `v + 2` zero.
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured Incidence

variable {w : ℕ}

/-! ### Permutations as functions on the natural numbers -/

theorem permTab_inv_permTab {u r : ℕ} (π : Equiv.Perm (Fin u)) (hr : r < u) :
    permTab π⁻¹ (permTab π r) = r := by
  simp [permTab, hr]

theorem permTab_permTab_inv {u b : ℕ} (π : Equiv.Perm (Fin u)) (hb : b < u) :
    permTab π (permTab π⁻¹ b) = b := by
  simp [permTab, hb]

theorem permTab_inj {u x y : ℕ} (π : Equiv.Perm (Fin u)) (hx : x < u) (hy : y < u)
    (h : permTab π x = permTab π y) : x = y := by
  rw [← permTab_inv_permTab π hx, h, permTab_inv_permTab π hy]

theorem permTab_fin {u : ℕ} (π : Equiv.Perm (Fin u)) (a : Fin u) : permTab π a = π a := by
  simp [permTab]

/-- Reindexing a sum over `[u]` by a permutation. -/
theorem sum_range_permTab {u : ℕ} (π : Equiv.Perm (Fin u)) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range u, f (permTab π i) = ∑ i ∈ Finset.range u, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (permTab π i)),
    ← Fin.sum_univ_eq_sum_range f]
  simp only [permTab_fin]
  exact Equiv.sum_comp π (fun i : Fin u => f i)

/-! ### The rows of the relabelled graph -/

/-- The row of the vertex `i` in the relabelled graph: the images under `π` of the entries of
the row of `π⁻¹ i`. -/
def relabelRow {u : ℕ} (H : List (ℕ × ℕ)) (π : Equiv.Perm (Fin u)) (i : ℕ) : List ℕ :=
  (row H (permTab π⁻¹ i)).map (permTab π)

/-- The words `i, j` for the marked `j > i`. -/
def pairsFrom (u i : ℕ) (L : List ℕ) : List ℕ :=
  (List.range u).flatMap fun j => if i < j ∧ j ∈ L then [i, j] else []

/-- When the rows of `H` hold the neighbours in `K`, the rows of the relabelled graph hold the
neighbours in `π • K`. -/
theorem mem_relabelRow {u : ℕ} {H : List (ℕ × ℕ)} {K : Graph u} (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u)
    (hK : ∀ a b : Fin u, (b : ℕ) ∈ row H a ↔ K.Adj a b) (π : Equiv.Perm (Fin u)) (a b : Fin u) :
    (b : ℕ) ∈ relabelRow H π a ↔ (π • K).Adj a b := by
  rw [smul_adj, ← hK, relabelRow, List.mem_map, permTab_fin]
  constructor
  · rintro ⟨x, hx, hxb⟩
    have hxu : x < u := (hH _ (mem_row.1 hx)).2
    have : x = (π⁻¹ b : ℕ) := by
      apply permTab_inj π hxu (π⁻¹ b).2
      rw [hxb, permTab_fin]
      simp
    rwa [this] at hx
  · intro h
    exact ⟨_, h, by rw [permTab_fin]; simp⟩

/-- **The sorted edge list of the relabelled graph** written with the rows of `H`. -/
theorem edgeWords_smul {u : ℕ} {H : List (ℕ × ℕ)} {K : Graph u}
    (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u) (hK : ∀ a b : Fin u, (b : ℕ) ∈ row H a ↔ K.Adj a b)
    (π : Equiv.Perm (Fin u)) :
    Input.edgeWords (π • K) =
      (List.range u).flatMap (fun i => pairsFrom u i (relabelRow H π i)) ++ [u] := by
  classical
  rw [Input.edgeWords]
  unfold pairsFrom
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun b _ => ?_
  simp only [Fin.lt_def, mem_relabelRow hH hK]

/-! ### The inverse permutation -/

/-- One round of the inversion: `x := P[r]; Q[x] := r`. -/
def invRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 8) (a + 4) (v + 4)) <| .seq (.store (a + 5) (v + 8) (v + 4)) <|
    .seq (.alu .add (v + 4) (v + 4) (v + 1)) (.alu .lt (v + 3) (v + 4) v)

/-- Invert the permutation in `P` into `Q`. -/
def invPass (v a : ℕ) : Stmt :=
  .seq (.const (v + 4) 0) <| .seq (.alu .lt (v + 3) (v + 4) v) (.loop (v + 3) (invRound v a))

theorem invPass_wp {v a u : ℕ} {π : Equiv.Perm (Fin u)} (hu : u < 2 ^ w) {σ : HState}
    (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1) (hP : σ.arr (a + 4) = tab u (permTab π))
    (hQ : σ.arr (a + 5) = tab u fun _ => 0) :
    WP w (invPass v a) (fun c σ' => c = 5 * u + 3 ∧ σ'.arr (a + 5) = tab u (permTab π⁻¹)) σ := by
  wp_simp [invPass, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun r ρ => ρ.var (v + 4) = r ∧
      ρ.var (v + 3) = (if r < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.arr (a + 4) = tab u (permTab π) ∧
      ρ.arr (a + 5) = tab u (fun b => if permTab π⁻¹ b < r then permTab π⁻¹ b else 0)) 4
      ?_ ?_ ?_ ?_
  · rintro r ρ hr ⟨-, g3, -⟩
    rw [g3]; split_ifs <;> simp <;> omega
  · rintro r ρ hr ⟨g4, g3, g0, g1, gP, gQ⟩
    have hp := permTab_lt π hr
    wp_simp [invRound, g4, g0, g1, gP, gQ, getD_tab _ hr, length_tab, set_tab]
    refine ⟨hr, hp, by omega, by split_ifs <;> omega, tab_congr fun b hb => ?_⟩
    rw [Function.update_apply]
    by_cases hbp : b = permTab π r
    · subst hbp
      simp [permTab_inv_permTab π hr]
    · have : permTab π⁻¹ b ≠ r := fun h => hbp (by rw [← h, permTab_permTab_inv π hb])
      simp only [hbp, ↓reduceIte]
      split_ifs <;> omega
  · rintro ρ ⟨-, -, -, -, -, gQ⟩
    refine ⟨by ring, gQ.trans (tab_congr fun b hb => ?_)⟩
    simp [permTab_lt π⁻¹ hb]
  · simp [h0, h1, hP, hQ]

/-! ### Marking the row of a vertex of the relabelled graph -/

/-- One entry: `x := N[p]; y := P[x]; M[y] := 1; p := p + 1`. -/
def markPRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 8) (a + 2) (v + 5)) <| .seq (.load (v + 10) (a + 4) (v + 8)) <|
    .seq (.store (a + 6) (v + 10) (v + 1)) <|
      .seq (.alu .add (v + 5) (v + 5) (v + 1)) (.alu .lt (v + 7) (v + 5) (v + 6))

/-- Mark the neighbours of the vertex `i` (in `v + 4`) in the relabelled graph:
`q := Q[i]` and `M[P[x]] := 1` for the entries `x` of the row of `q`. -/
def markPRow (v a : ℕ) : Stmt :=
  .seq (.load (v + 11) (a + 5) (v + 4)) <| .seq (.load (v + 5) (a + 3) (v + 11)) <|
    .seq (.alu .add (v + 8) (v + 11) (v + 1)) <| .seq (.load (v + 6) (a + 3) (v + 8)) <|
      .seq (.alu .lt (v + 7) (v + 5) (v + 6)) (.loop (v + 7) (markPRound v a))

theorem markPRow_wp {v a u i : ℕ} {H : List (ℕ × ℕ)} {π : Equiv.Perm (Fin u)}
    (hH : ∀ p ∈ H, p.1 < u ∧ p.2 < u) (hu : u < 2 ^ w) (hHw : H.length < 2 ^ w) (hi : i < u)
    {σ : HState} (hO : σ.arr (a + 3) = tab (u + 1) (off H)) (hN : Placed a u H H σ)
    (hP : σ.arr (a + 4) = tab u (permTab π)) (hQ : σ.arr (a + 5) = tab u (permTab π⁻¹))
    (hM : σ.arr (a + 6) = tab u fun _ => 0) (h1 : σ.var (v + 1) = 1) (h4 : σ.var (v + 4) = i) :
    WP w (markPRow v a) (fun c σ' => c = 6 * deg H (permTab π⁻¹ i) + 6 ∧
      σ'.arr (a + 6) = tab u fun j => if j ∈ relabelRow H π i then 1 else 0) σ := by
  set q := permTab π⁻¹ i with hq
  have hqu : q < u := permTab_lt π⁻¹ hi
  have hend := off_add_deg_le_length hH hqu
  have hs := off_succ H q
  have hQi : (tab u (permTab π⁻¹))[i]?.getD 0 = q := getD_tab _ hi
  wp_simp [markPRow, hQ, h4, h1, hO, hQi, getD_tab _ (show q < u + 1 by omega),
    getD_tab _ (show q + 1 < u + 1 by omega), length_tab]
  refine ⟨hi, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const (deg H q) (fun k ρ => ρ.var (v + 5) = off H q + k ∧
      ρ.var (v + 6) = off H q + deg H q ∧ ρ.var (v + 7) = (if k < deg H q then 1 else 0) ∧
      ρ.var (v + 1) = 1 ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧ ρ.arr (a + 4) = tab u (permTab π) ∧
      ρ.arr (a + 6) = tab u fun j => if j ∈ ((row H q).take k).map (permTab π) then 1 else 0)
      5 ?_ ?_ ?_ ?_
  · rintro k ρ hk ⟨-, -, g7, -⟩
    rw [g7]; split_ifs <;> simp <;> omega
  · rintro k ρ hk ⟨g5, g6, g7, g1, gN, gP, gM⟩
    have hkr : k < (row H q).length := hk
    have hrow := hN.2.2 q hqu k hk
    rw [List.getElem?_eq_getElem hkr] at hrow
    have hx : (row H q)[k] < u := (hH _ (mem_row.1 (List.getElem_mem hkr))).2
    have hNl : (σ.arr (a + 2)).length = H.length := hN.2.1
    have hpx := permTab_lt π hx
    wp_simp [markPRound, g5, g6, g1, gN, hrow, gP, gM, getD_tab _ hx, length_tab, set_tab]
    refine ⟨by omega, hx, hpx, by omega, by split_ifs <;> omega, by omega,
      by split_ifs <;> omega, tab_congr fun j _ => ?_⟩
    simp only [Function.update_apply, List.take_add_one, List.getElem?_eq_getElem hkr,
      Option.toList_some, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton]
    by_cases hj : j = permTab π (row H q)[k] <;> simp [hj]
  · rintro ρ ⟨-, -, -, -, -, -, gM⟩
    refine ⟨by ring, ?_⟩
    rw [gM, List.take_of_length_le (by simp [deg])]
    rfl
  · simp [hM, h1, hP]
    exact ⟨hs, by rw [hs]; split_ifs <;> omega⟩

/-! ### Writing the pairs of a row -/

/-- One cell: `y := M[j]; M[j] := 0`, and write `i, j` if `i < j` and `y ≠ 0`; otherwise two
assignments of the same cost, so that every round costs nine operations. -/
def scanOutRound (v a : ℕ) : Stmt :=
  .seq (.load (v + 10) (a + 6) (v + 9)) <| .seq (.store (a + 6) (v + 9) (v + 2)) <|
    .seq (.alu .lt (v + 12) (v + 4) (v + 9)) <| .seq (.alu .mul (v + 12) (v + 12) (v + 10)) <|
      .seq (.ite (v + 12) (.seq (.write (v + 4)) (.write (v + 9)))
        (.seq (.const (v + 12) 0) (.const (v + 12) 0))) <|
        .seq (.alu .add (v + 9) (v + 9) (v + 1)) (.alu .lt (v + 7) (v + 9) v)

/-- Write the pairs `i, j` of the marked `j > i` and clear the marks. -/
def scanOut (v a : ℕ) : Stmt :=
  .seq (.const (v + 9) 0) <| .seq (.alu .lt (v + 7) (v + 9) v) (.loop (v + 7) (scanOutRound v a))

theorem scanOut_wp {v a u i : ℕ} {L : List ℕ} (hu : u < 2 ^ w) (hw : 1 < 2 ^ w) {σ : HState}
    (h0 : σ.var v = u) (h1 : σ.var (v + 1) = 1) (h2 : σ.var (v + 2) = 0)
    (h4 : σ.var (v + 4) = i) (hM : σ.arr (a + 6) = tab u fun j => if j ∈ L then 1 else 0) :
    WP w (scanOut v a) (fun c σ' => c = 10 * u + 3 ∧ σ'.arr (a + 6) = (tab u fun _ => 0) ∧
      σ'.out = σ.out ++ pairsFrom u i L) σ := by
  wp_simp [scanOut, h0]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const u (fun j ρ => ρ.var (v + 9) = j ∧
      ρ.var (v + 7) = (if j < u then 1 else 0) ∧ ρ.var v = u ∧ ρ.var (v + 1) = 1 ∧
      ρ.var (v + 2) = 0 ∧ ρ.var (v + 4) = i ∧
      ρ.arr (a + 6) = tab u (fun b => if b < j then 0 else if b ∈ L then 1 else 0) ∧
      ρ.out = σ.out ++ (List.range j).flatMap fun b => if i < b ∧ b ∈ L then [i, b] else [])
      9 ?_ ?_ ?_ ?_
  · rintro j ρ hj ⟨-, g7, -⟩
    rw [g7]; split_ifs <;> simp <;> omega
  · rintro j ρ hj ⟨g9, g7, g0, g1, g2, g4, gM, go⟩
    wp_simp [scanOutRound, g9, g0, g1, g2, g4, gM, go, getD_tab _ hj, length_tab, set_tab]
    have hT : (tab u (Function.update (fun b => if b < j then 0 else if b ∈ L then 1 else 0) j
        0) = tab u fun b => if b < j + 1 then 0 else if b ∈ L then 1 else 0) :=
      tab_congr fun b _ => by rw [Function.update_apply]; split_ifs <;> first | rfl | omega
    have hR : List.range (j + 1) = List.range j ++ [j] := List.range_succ
    simp only [lt_irrefl, ↓reduceIte]
    by_cases hc : i < j ∧ j ∈ L
    · have hne : ((if i < j then 1 else 0) * if j ∈ L then 1 else 0) ≠ 0 := by
        simp [hc.1, hc.2]
      simp only [hne, ↓reduceIte]
      refine ⟨hj, hj, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
        by split_ifs <;> omega, hT, ?_⟩
      rw [hR, List.flatMap_append]
      simp [hc]
    · have heq : ((if i < j then 1 else 0) * if j ∈ L then 1 else 0) = 0 := by
        by_cases h₁ : i < j <;> by_cases h₂ : j ∈ L <;> simp_all
      simp only [heq, ↓reduceIte]
      refine ⟨hj, hj, by split_ifs <;> omega, by positivity, by omega,
        by split_ifs <;> omega, hT, ?_⟩
      rw [hR, List.flatMap_append]
      simp [hc]
  · rintro ρ ⟨-, -, -, -, -, -, gM, go⟩
    exact ⟨by ring, gM.trans (tab_congr fun b hb => by simp [hb]), go⟩
  · simp [h0, h1, h2, h4, hM]

end GraphLinear.Routines.Tape
