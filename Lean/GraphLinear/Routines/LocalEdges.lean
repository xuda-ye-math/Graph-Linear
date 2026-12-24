import GraphLinear.Routines.Keeps
import GraphLinear.Routines.LocalLeaves

/-!
# Storing the edge list of the gadget

`edges s a` appends to the empty most recent array `a` the words of the edge list of the
gadget of `model lem::relations` for a coloured structure on `[u]` whose compressed vertex
colours are in the array `a + 8` and whose compressed pair colours are in the array `a + 10`:
first the pendant edges of the original vertices, then for every ordered pair the pendant edges
of its pair point and of its two intermediate points with the two core edges into each
intermediate point. The block size is `B = 4 u² + 9`; the point with index `q` gets
`mcode u vr pr q` leaves, which is `coreCode X q + 2` for the structure with the colours `vr`
and `pr`.

`edges_wp`: the array `a` becomes `flat (corePairs u B (mcode u vr pr))`, the variable `s + 12`
holds its length, and the cost is at most `14 + u (7 B + 1) + u² (7 B + 82)`, which is at most
`8 (u + 3 u²) B + 14` (`edges_cost_le`): linear in the order of the gadget.

The routine uses the variables `s, …, s + 15`: the constants one, two, `B`, four and three in
`s, …, s + 4`, the slot and the number of leaves of the current point in `s + 5` and `s + 6`,
the loop index and flag in `s + 7` and `s + 8`, values in `s + 9, s + 10, s + 11`, the number
of words in `s + 12`, and the scratch of `leaves` in `s + 13, s + 14, s + 15`. It reads `u`
and `u²` from the variables `s + 16` and `s + 17`.
-/

namespace GraphLinear.Routines.Local

open Structured Relations

variable {w : ℕ}

/-! ### The list in the order of the routine -/

/-- The number of leaves of the constructed point with index `q` for the compressed vertex
colours `vr` and the compressed pair colours `pr` (the pair `t` at the index `u + 3 t`). -/
def mcode (u : ℕ) (vr pr : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q < u then 4 * vr q + 3
  else if (q - u) % 3 = 0 then 4 * pr ((q - u) / 3) + 4
  else if (q - u) % 3 = 1 then 5 else 6

theorem mcode_orig {u : ℕ} (vr pr : ℕ → ℕ) {x : ℕ} (hx : x < u) :
    mcode u vr pr x = 4 * vr x + 3 := by
  unfold mcode
  split_ifs
  rfl

theorem mcode_pair (u : ℕ) (vr pr : ℕ → ℕ) (t : ℕ) :
    mcode u vr pr (u + 3 * t) = 4 * pr t + 4 := by
  have e : (u + 3 * t - u) / 3 = t := by omega
  unfold mcode
  split_ifs with h1 h2 <;> first | omega | rw [e]

theorem mcode_int1 (u : ℕ) (vr pr : ℕ → ℕ) (t : ℕ) : mcode u vr pr (u + 3 * t + 1) = 5 := by
  unfold mcode
  split_ifs with h1 h2 h3 <;> omega

theorem mcode_int2 (u : ℕ) (vr pr : ℕ → ℕ) (t : ℕ) : mcode u vr pr (u + 3 * t + 2) = 6 := by
  unfold mcode
  split_ifs with h1 h2 h3 <;> omega

/-- The pendant edges of the first `i` original vertices. -/
def origList (B : ℕ) (vr : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun x => leafPairs B x (4 * vr x + 3)

/-- The pairs of the ordered pair `t`. -/
def pairList (u B : ℕ) (pr : ℕ → ℕ) (t : ℕ) : List (ℕ × ℕ) :=
  leafPairs B (u + 3 * t) (4 * pr t + 4) ++
    (leafPairs B (u + 3 * t + 1) 5 ++
      [((u + 3 * t) * B, (u + 3 * t + 1) * B), (t / u * B, (u + 3 * t + 1) * B)]) ++
    (leafPairs B (u + 3 * t + 2) 6 ++
      [((u + 3 * t) * B, (u + 3 * t + 2) * B), (t % u * B, (u + 3 * t + 2) * B)])

/-- The pairs of the first `i` ordered pairs. -/
def pairsList (u B : ℕ) (pr : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap (pairList u B pr)

theorem origList_succ (B : ℕ) (vr : ℕ → ℕ) (i : ℕ) :
    origList B vr (i + 1) = origList B vr i ++ leafPairs B i (4 * vr i + 3) := by
  simp [origList, List.range_succ]

theorem pairsList_succ (u B : ℕ) (pr : ℕ → ℕ) (i : ℕ) :
    pairsList u B pr (i + 1) = pairsList u B pr i ++ pairList u B pr i := by
  simp [pairsList, List.range_succ]

@[simp] theorem length_pairList (u B : ℕ) (pr : ℕ → ℕ) (t : ℕ) :
    (pairList u B pr t).length = 4 * pr t + 19 := by
  simp [pairList]

theorem length_origList_le {u B : ℕ} {vr : ℕ → ℕ} (hvr : ∀ x < u, 4 * vr x + 3 ≤ B) {i : ℕ}
    (hi : i ≤ u) : (origList B vr i).length ≤ i * B := by
  induction i with
  | zero => simp [origList]
  | succ i ih =>
    have := ih (by omega)
    have := hvr i (by omega)
    have : (i + 1) * B = i * B + B := Nat.succ_mul i B
    rw [origList_succ, List.length_append, length_leafPairs]
    omega

theorem length_pairsList_le {u B : ℕ} {pr : ℕ → ℕ} (hpr : ∀ t < u * u, 4 * pr t + 19 ≤ 3 * B)
    {i : ℕ} (hi : i ≤ u * u) : (pairsList u B pr i).length ≤ i * (3 * B) := by
  induction i with
  | zero => simp [pairsList]
  | succ i ih =>
    have := ih (by omega)
    have := hpr i (by omega)
    have : (i + 1) * (3 * B) = i * (3 * B) + 3 * B := Nat.succ_mul i (3 * B)
    rw [pairsList_succ, List.length_append, length_pairList]
    omega

/-- The list of the routine is the list of the blocks. -/
theorem corePairs_mcode (u B : ℕ) (vr pr : ℕ → ℕ) :
    corePairs u B (mcode u vr pr) = origList B vr u ++ pairsList u B pr (u * u) := by
  rw [corePairs_eq, origList, pairsList]
  congr 1
  · exact List.flatMap_congr fun x hx => by rw [mcode_orig vr pr (List.mem_range.1 hx)]
  · exact List.flatMap_congr fun t _ => by
      rw [pairBlock, pairList, mcode_pair, mcode_int1, mcode_int2]

/-! ### The loops -/

/-- The state while the pairs `l` have been appended: the constants, `u` and `u²`, the
compressed colours, and the array `a` with its length. -/
structure Pushing (s a : ℕ) (L : List ℕ) (u B v : ℕ) (vr pr : ℕ → ℕ)
    (l : List (ℕ × ℕ)) (ρ : HState) : Prop where
  one : ρ.var s = 1
  two : ρ.var (s + 1) = 2
  blk : ρ.var (s + 2) = B
  four : ρ.var (s + 3) = 4
  three : ρ.var (s + 4) = 3
  uu : ρ.var (s + 16) = u
  qq : ρ.var (s + 17) = u * u
  vr : ρ.arr (a + 8) = tab u vr
  pr : ρ.arr (a + 10) = tab (u * u) pr
  len : ρ.var (s + 12) = 2 * l.length
  arr : ρ.arr a = flat l
  live : ρ.live = a :: L
  used : ρ.used = 2 * l.length + v

/-- The pendant edges of one original vertex: `c := 4 VR[x] + 3`, the slot `x B`, the leaves,
`x := x + 1`. -/
def origRound (s a : ℕ) : Stmt :=
  .seq (.load (s + 9) (a + 8) (s + 7)) <| .seq (.alu .mul (s + 6) (s + 3) (s + 9)) <|
    .seq (.alu .add (s + 6) (s + 6) (s + 4)) <| .seq (.alu .mul (s + 5) (s + 7) (s + 2)) <|
      .seq (leaves s a) <| .seq (.alu .add (s + 7) (s + 7) s)
        (.alu .lt (s + 8) (s + 7) (s + 16))

theorem origLoop_wp {s a u B v : ℕ} {vr pr : ℕ → ℕ} {L : List ℕ}
    (hvr : ∀ x < u, 4 * vr x + 9 ≤ B) (hw : 2 * ((u + 3 * (u * u)) * B) + v < 2 ^ w)
    (hEL : a ∉ L) {σ : HState} (hP : Pushing s a L u B v vr pr (origList B vr 0) σ)
    (h7 : σ.var (s + 7) = 0) (h8 : σ.var (s + 8) = if 0 < u then 1 else 0) :
    WP w (.loop (s + 8) (origRound s a)) (fun k σ' => k ≤ u * (7 * B + 1) + 1 ∧
      Pushing s a L u B v vr pr (origList B vr u) σ') σ := by
  have hN : (u + 3 * (u * u)) * B = u * B + 3 * (u * u * B) := by ring
  refine wp_loop_count_le u (fun i ρ => ρ.var (s + 7) = i ∧
      ρ.var (s + 8) = (if i < u then 1 else 0) ∧
      Pushing s a L u B v vr pr (origList B vr i) ρ) (fun _ => 7 * B) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g8, -⟩
    rw [g8]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g7, g8, gP⟩
    obtain ⟨g0, g1, g2, g3, g4, gu, gq, gV, gR, g12, gE, gL, gU⟩ := gP
    have hc := hvr i hi
    have hlen := length_origList_le (B := B) (vr := vr) (fun x hx => by
      have := hvr x hx; omega) hi.le
    have hiB : i * B + B ≤ u * B := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have huB : u ≤ u * B := Nat.le_mul_of_pos_right _ (by omega)
    wp_simp [origRound, g7, g0, g1, g2, g3, g4, gu, gV, getD_tab _ hi, length_tab]
    refine ⟨hi, by omega, by omega, by omega, ?_⟩
    refine wp_leaves (B := B) (p := i) (c := 4 * vr i + 3) (l := origList B vr i) (v := v)
      (L := L) hEL (by omega) (by omega) (by simp [g0]) (by simp [g1]) (by simp) (by simp)
      (by simp [g12]) (by simp [gE]) (by simp [gL]) (by simp [gU]) ?_
    wp_simp [g7, g0, gu]
    refine ⟨by omega, by split_ifs <;> omega, by omega, by simp [g0], by simp [g1],
      by simp [g2], by simp [g3], by simp [g4], by simp [gu], by simp [gq], by simp [gV],
      by simp [gR], by simp [origList_succ], by simp [origList_succ], by simp [gL], ?_⟩
    rw [HState.used_setVar, HState.used_setVar, HState.used_setArr_live (L := L)
      (by simp [gL]) hEL]
    simp [gU, gE, length_flat, origList_succ]
    omega
  · rintro k ρ hk ⟨-, -, gP⟩
    refine ⟨?_, gP⟩
    simpa [Finset.sum_const, Finset.card_range] using hk
  · exact ⟨h7, h8, hP⟩

/-- The pairs of one ordered pair `t`: the leaves of its pair point, then for each of its
intermediate points the leaves and the core edges from the pair point and from the original
vertex. -/
def pairRound (s a : ℕ) : Stmt :=
  .seq (.load (s + 9) (a + 10) (s + 7)) <| .seq (.alu .mul (s + 6) (s + 3) (s + 9)) <|
  .seq (.alu .add (s + 6) (s + 6) (s + 3)) <| .seq (.alu .mul (s + 10) (s + 4) (s + 7)) <|
  .seq (.alu .add (s + 10) (s + 16) (s + 10)) <| .seq (.alu .mul (s + 10) (s + 10) (s + 2)) <|
  .seq (.alu .mul (s + 5) (s + 10) s) <| .seq (leaves s a) <|
  .seq (.alu .add (s + 5) (s + 5) (s + 2)) <| .seq (.const (s + 6) 5) <| .seq (leaves s a) <|
  .seq (.push a (s + 10)) <| .seq (.push a (s + 5)) <|
  .seq (.alu .div (s + 11) (s + 7) (s + 16)) <| .seq (.alu .mul (s + 11) (s + 11) (s + 2)) <|
  .seq (.push a (s + 11)) <| .seq (.push a (s + 5)) <|
  .seq (.alu .add (s + 12) (s + 12) (s + 3)) <|
  .seq (.alu .add (s + 5) (s + 5) (s + 2)) <| .seq (.const (s + 6) 6) <| .seq (leaves s a) <|
  .seq (.push a (s + 10)) <| .seq (.push a (s + 5)) <|
  .seq (.alu .mod (s + 11) (s + 7) (s + 16)) <| .seq (.alu .mul (s + 11) (s + 11) (s + 2)) <|
  .seq (.push a (s + 11)) <| .seq (.push a (s + 5)) <|
  .seq (.alu .add (s + 12) (s + 12) (s + 3)) <|
  .seq (.alu .add (s + 7) (s + 7) s) (.alu .lt (s + 8) (s + 7) (s + 17))

theorem pairLoop_wp {s a u B v : ℕ} {vr pr : ℕ → ℕ} {L : List ℕ}
    (hvr : ∀ x < u, 4 * vr x + 9 ≤ B) (hpr : ∀ t < u * u, 4 * pr t + 9 ≤ B)
    (hw : 2 * ((u + 3 * (u * u)) * B) + v < 2 ^ w) (hEL : a ∉ L) {σ : HState}
    (hP : Pushing s a L u B v vr pr (origList B vr u ++ pairsList u B pr 0) σ)
    (h7 : σ.var (s + 7) = 0) (h8 : σ.var (s + 8) = if 0 < u * u then 1 else 0) :
    WP w (.loop (s + 8) (pairRound s a)) (fun k σ' => k ≤ u * u * (7 * B + 82) + 1 ∧
      Pushing s a L u B v vr pr (origList B vr u ++ pairsList u B pr (u * u)) σ') σ := by
  have hN : (u + 3 * (u * u)) * B = u * B + 3 * (u * u * B) := by ring
  have hlen0 := length_origList_le (B := B) (vr := vr) (fun x hx => by
    have := hvr x hx; omega) (le_refl u)
  refine wp_loop_count_le (u * u) (fun i ρ => ρ.var (s + 7) = i ∧
      ρ.var (s + 8) = (if i < u * u then 1 else 0) ∧
      Pushing s a L u B v vr pr (origList B vr u ++ pairsList u B pr i) ρ)
      (fun _ => 7 * B + 81) ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g8, -⟩
    rw [g8]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g7, g8, gP⟩
    obtain ⟨g0, g1, g2, g3, g4, gu, gq, gV, gR, g12, gE, gL, gU⟩ := gP
    have hc := hpr i hi
    have hlen := length_pairsList_le (B := B) (pr := pr) (fun x hx => by
      have := hpr x hx; omega) hi.le
    have hi3 : i * (3 * B) = 3 * (i * B) := by ring
    have hiB : i * B + B ≤ u * u * B := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have hPB : (u + 3 * i) * B = u * B + 3 * (i * B) := by ring
    have e1 : (u + 3 * i) * B + B = (u + 3 * i + 1) * B := by ring
    have e2 : (u + 3 * i + 1) * B + B = (u + 3 * i + 2) * B := by ring
    have hdiv : i / u * B ≤ i * B := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have hmod : i % u * B ≤ i * B := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    have hu0 : 0 < u := Nat.pos_of_ne_zero fun h => by subst h; simp at hi
    have hBu : B ≤ u * B := Nat.le_mul_of_pos_left _ hu0
    have hu1 : u ≤ u * B := Nat.le_mul_of_pos_right _ (by omega)
    have hi1 : i ≤ i * B := Nat.le_mul_of_pos_right _ (by omega)
    have h1B : (u + 3 * i + 1) * B = u * B + 3 * (i * B) + B := by ring
    have h2B : (u + 3 * i + 2) * B = u * B + 3 * (i * B) + 2 * B := by ring
    wp_simp [pairRound, g7, g0, g1, g2, g3, g4, gu, gR, getD_tab _ hi, length_tab,
      Nat.mul_one]
    refine ⟨hi, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    refine wp_leaves (B := B) (p := u + 3 * i) (c := 4 * pr i + 4)
      (l := origList B vr u ++ pairsList u B pr i) (v := v) (L := L) hEL (by omega)
      (by simp only [List.length_append]; omega) (by simp [g0]) (by simp [g1]) (by simp)
      (by simp) (by simp [g12]) (by simp [gE]) (by simp [gL]) (by simp [gU]) ?_
    wp_simp [g2, e1]
    refine ⟨by omega, by omega, ?_⟩
    refine wp_leaves (B := B) (p := u + 3 * i + 1) (c := 5)
      (l := origList B vr u ++ pairsList u B pr i ++ leafPairs B (u + 3 * i) (4 * pr i + 4))
      (v := v) (L := L) hEL (by omega)
      (by simp only [List.length_append, length_leafPairs]; omega) (by simp [g0])
      (by simp [g1]) (by simp) (by simp) (by simp; omega) (by simp) (by simp [gL])
      (by simp [HState.used_setArr_top, gL, hEL, gU, gE, length_flat]; omega) ?_
    have hdu : i / u ≤ i := Nat.div_le_self _ _
    have hmu : i % u ≤ i := Nat.mod_le _ _
    wp_simp [g2, g3, g7, gu, gL, hEL, HState.used_setArr_top, e2, length_flat,
      length_leafPairs, gU, gE, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, ?_⟩
    refine wp_leaves (B := B) (p := u + 3 * i + 2) (c := 6)
      (l := origList B vr u ++ pairsList u B pr i ++ leafPairs B (u + 3 * i) (4 * pr i + 4) ++
        leafPairs B (u + 3 * i + 1) 5 ++
        [((u + 3 * i) * B, (u + 3 * i + 1) * B), (i / u * B, (u + 3 * i + 1) * B)])
      (v := v) (L := L) hEL (by omega)
      (by simp only [List.length_append, length_leafPairs, List.length_cons,
        List.length_nil]; omega) (by simp [g0])
      (by simp [g1]) (by simp) (by simp) (by simp; omega) (by simp [flat]) (by simp [gL])
      (by simp [HState.used_setArr_top, gL, hEL, gU, gE, length_flat]; omega) ?_
    wp_simp [g0, g2, g3, g7, gu, gq, gL, hEL, HState.used_setArr_top, length_flat,
      length_leafPairs, gU, gE, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by split_ifs <;> omega, by omega, ?_⟩
    refine ⟨by simp [g0], by simp [g1], by simp [g2], by simp [g3], by simp [g4], by simp [gu],
      by simp [gq], by simp [gV], by simp [gR], ?_, ?_, by simp [gL], ?_⟩
    · simp [pairsList_succ]
      omega
    · simp [pairsList_succ, pairList, flat]
    · simp [HState.used_setArr_top, gL, hEL, gU, gE, length_flat, pairsList_succ]
      omega
  · rintro k ρ hk ⟨-, -, gP⟩
    refine ⟨?_, gP⟩
    simpa [Finset.sum_const, Finset.card_range] using hk
  · exact ⟨h7, h8, hP⟩

/-! ### The routine -/

/-- Set the constants and the block size `B = 4 u² + 9`, then append the pendant edges of the
original vertices and the pairs of every ordered pair. -/
def edges (s a : ℕ) : Stmt :=
  .seq (.const s 1) <| .seq (.const (s + 1) 2) <| .seq (.const (s + 3) 4) <|
  .seq (.const (s + 4) 3) <| .seq (.alu .mul (s + 2) (s + 3) (s + 17)) <|
  .seq (.const (s + 9) 9) <| .seq (.alu .add (s + 2) (s + 2) (s + 9)) <|
  .seq (.const (s + 12) 0) <| .seq (.const (s + 7) 0) <|
  .seq (.alu .lt (s + 8) (s + 7) (s + 16)) <| .seq (.loop (s + 8) (origRound s a)) <|
  .seq (.const (s + 7) 0) <| .seq (.alu .lt (s + 8) (s + 7) (s + 17))
    (.loop (s + 8) (pairRound s a))

theorem edges_core {s a u B v : ℕ} {vr pr : ℕ → ℕ} {L : List ℕ} (hB : B = 4 * (u * u) + 9)
    (hvr : ∀ x < u, vr x ≤ u * u) (hpr : ∀ t < u * u, pr t ≤ u * u) (hBw : B < 2 ^ w)
    (hw : 2 * ((u + 3 * (u * u)) * B) + v < 2 ^ w) (hEL : a ∉ L) {σ : HState}
    (h16 : σ.var (s + 16) = u) (h17 : σ.var (s + 17) = u * u)
    (hVR : σ.arr (a + 8) = tab u vr) (hPR : σ.arr (a + 10) = tab (u * u) pr)
    (hE : σ.arr a = []) (hL : σ.live = a :: L) (hu : σ.used = v) :
    WP w (edges s a) (fun k σ' =>
      k ≤ 14 + u * (7 * B + 1) + u * u * (7 * B + 82) ∧
      Pushing s a L u B v vr pr (corePairs u B (mcode u vr pr)) σ') σ := by
  have hvr' : ∀ x < u, 4 * vr x + 9 ≤ B := fun x hx => by have := hvr x hx; omega
  have hpr' : ∀ t < u * u, 4 * pr t + 9 ≤ B := fun t ht => by have := hpr t ht; omega
  wp_simp [edges, h16, h17]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by split_ifs <;> omega, ?_⟩
  refine (origLoop_wp (u := u) (B := B) (v := v) (vr := vr) (pr := pr) (L := L) hvr' hw hEL
    ⟨by simp, by simp, by simp [hB], by simp, by simp, by simp [h16], by simp [h17],
      by simp [hVR], by simp [hPR], by simp [origList], by simp [hE, origList, flat],
      by simp [hL], by simp [hu, origList]⟩ (by simp) (by simp)).mono
    fun k₁ ρ₁ ⟨hk₁, hP₁⟩ => ?_
  wp_simp [hP₁.qq]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine (pairLoop_wp (u := u) (B := B) (v := v) (vr := vr) (pr := pr) (L := L) hvr' hpr' hw
    hEL ⟨by simp [hP₁.one], by simp [hP₁.two], by simp [hP₁.blk], by simp [hP₁.four],
      by simp [hP₁.three], by simp [hP₁.uu], by simp [hP₁.qq], by simp [hP₁.vr],
      by simp [hP₁.pr], by simp [hP₁.len, pairsList], by simp [hP₁.arr, pairsList],
      by simp [hP₁.live], by simp [hP₁.used, pairsList]⟩ (by simp) (by simp)).mono
    fun k₂ ρ₂ ⟨hk₂, hP₂⟩ => ?_
  refine ⟨by omega, ?_⟩
  rw [corePairs_mcode]
  exact hP₂

/-- **Storing the edge list of the gadget.** Let `a` be the most recent array and empty, the
arrays `a + 8` and `a + 10` hold compressed colours `vr` and `pr` at most `u²`, and the
variables `s + 16` and `s + 17` hold `u` and `u²`. Then `edges s a` leaves in `a` the words of
`corePairs u B (mcode u vr pr)` for `B = 4 u² + 9`, their number in `s + 12` and `B` in
`s + 2`, at a cost of at most `14 + u (7 B + 1) + u² (7 B + 82)`; it changes nothing else but
the variables `s, …, s + 15`. -/
theorem edges_wp {s a u B v : ℕ} {vr pr : ℕ → ℕ} {L : List ℕ} (hB : B = 4 * (u * u) + 9)
    (hvr : ∀ x < u, vr x ≤ u * u) (hpr : ∀ t < u * u, pr t ≤ u * u) (hBw : B < 2 ^ w)
    (hw : 2 * ((u + 3 * (u * u)) * B) + v < 2 ^ w) (hEL : a ∉ L) {σ : HState}
    (h16 : σ.var (s + 16) = u) (h17 : σ.var (s + 17) = u * u)
    (hVR : σ.arr (a + 8) = tab u vr) (hPR : σ.arr (a + 10) = tab (u * u) pr)
    (hE : σ.arr a = []) (hL : σ.live = a :: L) (hu : σ.used = v) :
    WP w (edges s a) (fun k σ' =>
      k ≤ 14 + u * (7 * B + 1) + u * u * (7 * B + 82) ∧
      σ'.arr a = flat (corePairs u B (mcode u vr pr)) ∧
      σ'.var (s + 12) = 2 * (corePairs u B (mcode u vr pr)).length ∧
      σ'.used = 2 * (corePairs u B (mcode u vr pr)).length + v ∧ σ'.var (s + 2) = B ∧
      Keeps (fun x => s ≤ x ∧ x ≤ s + 15) (fun A => A = a) σ σ' ∧ σ'.live = σ.live) σ :=
  ((edges_core hB hvr hpr hBw hw hEL h16 h17 hVR hPR hE hL hu).frame').mono
    fun _ _ ⟨⟨hk, hP⟩, hf⟩ => ⟨hk, hP.arr, hP.len, hP.used, hP.blk, hf.keeps (fun x h => by
        simp only [edges, origRound, pairRound, leaves, leafStep, Stmt.Assigns, false_or] at h
        omega)
      (fun A h => by
        simp only [edges, origRound, pairRound, leaves, leafStep, Stmt.Writes, false_or,
          or_false, or_self] at h
        exact h)
      (by simp [edges, origRound, pairRound, leaves, leafStep, Stmt.Reads])
      (by simp [edges, origRound, pairRound, leaves, leafStep, Stmt.Prints])
      (by simp [edges, origRound, pairRound, leaves, leafStep, Stmt.Moves]), hf.live⟩

/-- The cost of storing the edge list is linear in the order `(u + 3 u²) B` of the gadget. -/
theorem edges_cost_le (u : ℕ) {B : ℕ} (hB : 9 ≤ B) :
    14 + u * (7 * B + 1) + u * u * (7 * B + 82) ≤ 8 * ((u + 3 * (u * u)) * B) + 14 := by
  have h1 : u ≤ u * B := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : u * u * 9 ≤ u * u * B := Nat.mul_le_mul_left _ hB
  have e1 : u * (7 * B + 1) = 7 * (u * B) + u := by ring
  have e2 : u * u * (7 * B + 82) = 7 * (u * u * B) + 82 * (u * u) := by ring
  have e3 : (u + 3 * (u * u)) * B = u * B + 3 * (u * u * B) := by ring
  rw [e1, e2, e3]
  omega

end GraphLinear.Routines.Local
