import GraphLinear.NamingMachine.SideB

/-!
# The ranking of `A`, the set `W` and the cells `P` on the word RAM

anchors def::sides, pass 3 of the preparation of a side. For the list `l` of the vertices of `A`
and the marks of `B₀` in `mB0`, `aBlock` ranks `l` by the number of neighbours in `B₀` (the cells
of `A`), counts the cells larger than the cutoff into `v + 70`, and writes the classes after the
shortest prefix reaching `N / 32` vertices (the cells `P`) into `QV`, `QO`, their number into
`v + 25`, the number of their vertices (`|W|`) into `v + 24`, and the marks of `W` into `um`
(`aBlock_wp`).
-/

namespace GraphLinear.NamingMachine.SideA

open Finset Structured Routines GraphLinear.Refine Pilot SideLists SideClass SideMarks
  SideBridge SideRows SideRank SideRead SideB
open scoped Classical

variable {w n : ℕ}

/-- The vertices after the shortest prefix are the vertices of the selected classes. -/
theorem drop_flatten {key : Fin n → ℕ} {l : List (Fin n)} (N : ℕ) :
    (keyCellsL key N l).flatten.drop (headK (below key l) N N) =
      ((selK (below key l) N N).map (cls key l)).flatten := by
  obtain ⟨t, ht⟩ := reachL_prefix N 32 (keyCellsL key N l) 0
  have e : (keyCellsL key N l).flatten =
      (reachL N 32 (keyCellsL key N l) 0).flatten ++ t.flatten := by
    rw [← List.flatten_append, ht]
  have e2 : t = (selK (below key l) N N).map (cls key l) := by
    rw [← selK_map_cls]
    generalize reachL N 32 (keyCellsL key N l) 0 = R at ht ⊢
    rw [← ht, List.drop_left]
  rw [e, headK_eq, List.drop_left, e2]

/-- The continuation after the sort of `A`: the pass over the classes, `|W|` into `v + 48`, the
vertices of `W` into `QV` with their marks in `um`, then `|W|` into `v + 24` and the number of
cells into `v + 25`. -/
def aCont (t v d : ℕ) : Stmt :=
  .seq (classPass t v (d + 35) (d + 26)) <| .seq (.alu .sub (v + 48) (v + 42) (v + 71)) <|
  .seq (wLoop t v (d + 30) (d + 36) (d + 25) (d + 23) (v + 48)) <|
  .seq (.alu .add (v + 24) (v + 48) (v + 41)) (.alu .add (v + 25) (v + 72) (v + 41))

/-- The ranking of `A` (list in `d + 30`, the marks of `B₀` in `d + 22`, length in `v + 42`). -/
def aBlock (t a v d : ℕ) : Stmt :=
  rankBlock t a v (d + 22) (d + 30) (v + 42) (d + 33) (d + 34) (d + 35) (d + 36) (aCont t v d)

/-- The vertices after the shortest prefix, read position by position. -/
theorem range_map_rest {key : Fin n → ℕ} {l : List (Fin n)} {N : ℕ}
    (hK : ∀ x ∈ l, key x < N) :
    (List.range (l.length - headK (below key l) N N)).map
        (fun j => (cellVals (keyCellsL key N l)).getD (headK (below key l) N N + j) 0) =
      cellVals ((selK (below key l) N N).map (cls key l)) := by
  have hP : headK (below key l) N N ≤ l.length :=
    (le_bel (bel := below key l) (N := N) (c := 0) (fun k => below_mono (by omega))
      below_zero N).2.2.1.trans (below_le_length N)
  rw [range_map_drop _ (by rw [length_cellVals hK]; omega), cellVals, cellVals, ← List.map_drop,
    drop_flatten]

theorem length_rest {key : Fin n → ℕ} {l : List (Fin n)} {N : ℕ} (hK : ∀ x ∈ l, key x < N) :
    ((selK (below key l) N N).map (cls key l)).flatten.length =
      l.length - headK (below key l) N N := by
  rw [← drop_flatten, List.length_drop]
  have := length_cellVals (N := N) hK
  rw [cellVals, List.length_map] at this
  rw [this]

theorem aBlock_core {t a v d N c : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {l m : List (Fin n)} {σ : HState} (hes : Input.IsEdgeList X es)
    (hrows : HasRows t a n (Incidence.vals es) σ) (hsep : Dense.Sep t a v d)
    (hN : σ.var (v + 20) = N) (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0)
    (h32 : σ.var (v + 44) = 32) (hlN : l.length ≤ N) (hNn : N ≤ n)
    (hK : ∀ x ∈ l, nbrCount X m.toFinset x < N) (hlen : σ.var (v + 42) = l.length)
    (hLA : σ.arr (d + 30) = tab N fun j => (l.map Fin.val).getD j 0)
    (hMB0 : σ.arr (d + 22) = marksOf n m) (hUM : σ.arr (d + 23) = tab n fun _ => 0)
    (hQV : (σ.arr (d + 25)).length = N) (hQO : (σ.arr (d + 26)).length = N + 1)
    (hdead : ∀ B ∈ [d + 33, d + 34, d + 35, d + 36], B ∉ σ.live)
    (hw : 2 * es.length + 2 < 2 ^ w) (hwn : 32 * n + 2 < 2 ^ w)
    (hcap : σ.used + 4 * N + 2 < 2 ^ w) :
    WP w (aBlock t a v d) (fun k τ => k ≤ 8 * (l.map (deg X)).sum + 72 * N + 37 ∧
      τ.var (v + 70) = badK (below (nbrCount X m.toFinset) l) c N ∧
      τ.var (v + 24) = ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten.length ∧
      τ.var (v + 25) = (selK (below (nbrCount X m.toFinset) l) N N).length ∧
      (τ.arr (d + 25)).take ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten.length =
        cellVals ((selK (below (nbrCount X m.toFinset) l) N N).map
          (cls (nbrCount X m.toFinset) l)) ∧
      (τ.arr (d + 26)).take ((selK (below (nbrCount X m.toFinset) l) N N).length + 1) =
        tab ((selK (below (nbrCount X m.toFinset) l) N N).length + 1)
          (selOff (below (nbrCount X m.toFinset) l) N N) ∧
      τ.arr (d + 23) = marksOf n ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten) σ := by
  obtain ⟨hs1, hs2⟩ := hsep
  set key := nbrCount X m.toFinset with hkey
  have hoff := off_rows es
  have hlenM : (σ.arr (d + 22)).length = n := by rw [hMB0, marksOf, length_tab]
  have hP : headK (below key l) N N ≤ l.length :=
    (le_bel (bel := below key l) (N := N) (c := 0) (fun k => below_mono (by omega))
      below_zero N).2.2.1.trans (below_le_length N)
  rw [length_rest hK]
  refine (rankBlock_wp (xs := l.map Fin.val) (n := n) (N := N) (H := rowsH es)
    (Bk := 28 * N + 15)
    (R := fun ρ => ρ.var (v + 70) = badK (below key l) c N ∧
      ρ.var (v + 24) = l.length - headK (below key l) N N ∧
      ρ.var (v + 25) = (selK (below key l) N N).length ∧
      (ρ.arr (d + 25)).take (l.length - headK (below key l) N N) =
        cellVals ((selK (below key l) N N).map (cls key l)) ∧
      (ρ.arr (d + 26)).take ((selK (below key l) N N).length + 1) =
        tab ((selK (below key l) N N).length + 1) (selOff (below key l) N N) ∧
      ρ.arr (d + 23) = marksOf n ((selK (below key l) N N).map (cls key l)).flatten)
    hs1 (by omega) hrows.var_one hN (by simpa using hlen)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (by simpa using hlN)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [hMB0, markCnt_eq hes]; exact hK y hy)
    hLA hrows.offs hrows.placed.2.2
    (fun x hx y hy => by rw [hlenM]; exact lt_of_mem_row hes hx hy)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by simp) hdead (by rw [hoff]; exact hw) (by omega) hcap fun τ hτ => ?_).mono
    fun k ρ ⟨hk, hR⟩ => ⟨?_, hR⟩
  · have hout := hτ.out
    have hends := hτ.ends
    rw [hMB0, keyfun_eq hes] at hout hends
    simp only [List.length_map] at hout hends
    have hC : τ.arr (d + 35) = tab N fun k => below key l (k + 1) := by
      rw [hends]; exact tab_congr fun k _ => off_keyed_range (k + 1)
    have hv : ∀ x, ¬ (v + 80 ≤ x ∧ x < v + 100 ∨ v + 140 ≤ x ∧ x ≤ v + 145) →
        τ.var x = σ.var x := hτ.keeps.var
    have ha : ∀ B, ¬ (B = d + 33 ∨ B = d + 34 ∨ B = d + 35 ∨ B = d + 36) →
        τ.arr B = σ.arr B := hτ.keeps.arr
    have hbN : below key l N ≤ N := (below_le_length N).trans hlN
    rw [aCont, wp_seq]
    refine (classPass_wp (bel := below key l) (N := N) (c := c) hs1
      (by rw [hv _ (by omega)]; exact hrows.var_one) (by rw [hv _ (by omega)]; exact hN)
      (by rw [hv _ (by omega)]; exact hc) (by rw [hv _ (by omega)]; exact hz)
      (by rw [hv _ (by omega)]; exact h32) (fun k => below_mono (by omega)) below_zero hbN hC
      (by rw [ha _ (by omega)]; exact hQO) (by omega)
      (by omega)).mono
      fun c₁ τ₁ ⟨hc₁, h70, h71, h72, hq, hf₁⟩ => ?_
    have hv₁ : ∀ x, ¬ (v + 60 ≤ x ∧ x < v + 80) → τ₁.var x = τ.var x := hf₁.ext.var
    have ha₁ : ∀ B, B ≠ d + 26 → τ₁.arr B = τ.arr B := hf₁.ext.arr
    have h41 : τ₁.var (v + 41) = 0 := by rw [hv₁ _ (by omega), hv _ (by omega), hz]
    have h42 : τ₁.var (v + 42) = l.length := by rw [hv₁ _ (by omega), hv _ (by omega), hlen]
    have h4 : τ₁.var (t + 4) = 1 := by
      rw [hv₁ _ (by omega), hv _ (by omega)]; exact hrows.var_one
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, h71, h42]
    refine ⟨by omega, ?_⟩
    rw [wp_seq]
    set W := l.length - headK (below key l) N N with hW
    refine (wLoop_wp (n := n) (P₀ := headK (below key l) N N) (W := W)
      (ix := fun j => (sortIdx (keyI key l) N l.length).getD (headK (below key l) N N + j) 0)
      (sv := fun j => (cellVals (keyCellsL key N l)).getD (headK (below key l) N N + j) 0)
      hs1 (by omega) (by omega)
      (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact h4)
      (by simp) (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact h71)
      (fun j hj => by
        obtain ⟨r1, r2, r3⟩ := read_sorted hK hlN (show headK (below key l) N N + j < l.length
          by omega)
        refine ⟨?_, ?_, r3⟩
        · simp only [HState.setVar_arr]
          rw [ha₁ _ (by omega), hout]; exact r1
        · simp only [HState.setVar_arr]
          rw [ha₁ _ (by omega), ha _ (by omega), hLA]; exact r2)
      (by simp only [HState.setVar_arr]; rw [ha₁ _ (by omega), ha _ (by omega), hQV]; omega)
      (by simp only [HState.setVar_arr]; rw [ha₁ _ (by omega), ha _ (by omega), hUM])
      (by omega) (by omega)).mono fun c₂ τ₃ ⟨hc₂, hQV₃, hUM₃, hf₃⟩ => ?_
    have hv₃ : ∀ x, ¬ (v + 120 ≤ x ∧ x < v + 130) → τ₃.var x = _ := hf₃.ext.var
    wp_simp [hv₃ (v + 48) (by omega), hv₃ (v + 41) (by omega), hv₃ (v + 72) (by omega), h41,
      h72]
    have hsel := (le_bel (bel := below key l) (N := N) (c := c)
      (fun k => below_mono (by omega)) below_zero N).1
    have hrest := range_map_rest (N := N) hK
    have h23 : τ₃.arr (d + 23) = segMarks n W
        (fun j => (cellVals (keyCellsL key N l)).getD (headK (below key l) N N + j) 0) := hUM₃
    have h25 := hQV₃
    have h26 : τ₃.arr (d + 26) = τ₁.arr (d + 26) := by
      rw [hf₃.ext.arr _ (by omega)]; rfl
    have h70' : τ₃.var (v + 70) = badK (below key l) c N := by
      rw [hv₃ _ (by omega)]; simp [h70]
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp only [frees, HState.free_var, HState.free_arr, HState.setVar_arr, HState.setVar_var,
      Function.update_apply, show d + 25 ≠ d + 33 by omega, show d + 25 ≠ d + 34 by omega,
      show d + 25 ≠ d + 35 by omega, show d + 25 ≠ d + 36 by omega,
      show d + 26 ≠ d + 33 by omega, show d + 26 ≠ d + 34 by omega,
      show d + 26 ≠ d + 35 by omega, show d + 26 ≠ d + 36 by omega,
      show d + 23 ≠ d + 33 by omega, show d + 23 ≠ d + 34 by omega,
      show d + 23 ≠ d + 35 by omega, show d + 23 ≠ d + 36 by omega,
      show v + 70 ≠ v + 25 by omega, show v + 70 ≠ v + 24 by omega,
      show v + 24 ≠ v + 25 by omega, ↓reduceIte, h70', h25, h26, hq, h23]
    exact ⟨trivial, trivial, trivial, hrest, trivial,
      segMarks_eq_marksOf (by rw [hrest, cellVals])⟩
  · rw [sum_deg_row hes] at hk
    omega

/-- `aBlock` with its frame: it changes only `v + 24`, `v + 25`, `v + 48`, the variables
`v + 60, …, v + 145`, the live arrays `um`, `QV`, `QO` and the dead scratch arrays
`d + 33, …, d + 36`. -/
theorem aBlock_wp {t a v d N c : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {l m : List (Fin n)} {σ : HState} (hes : Input.IsEdgeList X es)
    (hrows : HasRows t a n (Incidence.vals es) σ) (hsep : Dense.Sep t a v d)
    (hN : σ.var (v + 20) = N) (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0)
    (h32 : σ.var (v + 44) = 32) (hlN : l.length ≤ N) (hNn : N ≤ n)
    (hK : ∀ x ∈ l, nbrCount X m.toFinset x < N) (hlen : σ.var (v + 42) = l.length)
    (hLA : σ.arr (d + 30) = tab N fun j => (l.map Fin.val).getD j 0)
    (hMB0 : σ.arr (d + 22) = marksOf n m) (hUM : σ.arr (d + 23) = tab n fun _ => 0)
    (hQV : (σ.arr (d + 25)).length = N) (hQO : (σ.arr (d + 26)).length = N + 1)
    (hdead : ∀ B ∈ [d + 33, d + 34, d + 35, d + 36], B ∉ σ.live ∧ σ.arr B = [])
    (hw : 2 * es.length + 2 < 2 ^ w) (hwn : 32 * n + 2 < 2 ^ w)
    (hcap : σ.used + 4 * N + 2 < 2 ^ w) :
    WP w (aBlock t a v d) (fun k τ => k ≤ 8 * (l.map (deg X)).sum + 72 * N + 37 ∧
      τ.var (v + 70) = badK (below (nbrCount X m.toFinset) l) c N ∧
      τ.var (v + 24) = ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten.length ∧
      τ.var (v + 25) = (selK (below (nbrCount X m.toFinset) l) N N).length ∧
      (τ.arr (d + 25)).take ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten.length =
        cellVals ((selK (below (nbrCount X m.toFinset) l) N N).map
          (cls (nbrCount X m.toFinset) l)) ∧
      (τ.arr (d + 26)).take ((selK (below (nbrCount X m.toFinset) l) N N).length + 1) =
        tab ((selK (below (nbrCount X m.toFinset) l) N N).length + 1)
          (selOff (below (nbrCount X m.toFinset) l) N N) ∧
      τ.arr (d + 23) = marksOf n ((selK (below (nbrCount X m.toFinset) l) N N).map
        (cls (nbrCount X m.toFinset) l)).flatten ∧
      Frm (fun x => x = v + 24 ∨ x = v + 25 ∨ x = v + 48 ∨ v + 60 ≤ x ∧ x < v + 146)
        (fun B => B = d + 23 ∨ B = d + 25 ∨ B = d + 26 ∨ d + 33 ≤ B ∧ B ≤ d + 36) σ τ) σ :=
  (wp_frm (aBlock_core hes hrows hsep hN hc hz h32 hlN hNn hK hlen hLA hMB0 hUM hQV hQO
      (fun B hB => (hdead B hB).1) hw hwn hcap)
    (fun x h => by
      simp only [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Assigns, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Writes, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, scopesArr, or_false, false_or] at h
      have h' : B = d + 33 ∨ B = d + 34 ∨ B = d + 35 ∨ B = d + 36 := by omega
      exact hdead B (by simpa using h'))
    (fun B => by simp [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Pushes])
    (by simp [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Reads])
    (by simp [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Prints])
    (by simp [aBlock, rankBlock, aCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, wLoop,
        wRound, Stmt.Moves])).mono
    fun _ _ ⟨⟨hk, h70, h24, h25, hqv, hqo, h23⟩, hf⟩ => ⟨hk, h70, h24, h25, hqv, hqo, h23, hf⟩

end GraphLinear.NamingMachine.SideA
