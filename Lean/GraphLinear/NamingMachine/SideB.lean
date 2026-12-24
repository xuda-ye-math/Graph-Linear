import GraphLinear.NamingMachine.SideRank
import GraphLinear.NamingMachine.SideRead

/-!
# The ranking of `B` and the marks of `B₀` on the word RAM

anchors def::sides, passes 2 of the preparation of a side. For the list `l` of the vertices of
`B` (marked in `mB`), `bBlock` ranks `l` by the number of neighbours in `B` (the cells of `B`),
counts the cells larger than the cutoff into `v + 47`, and marks the vertices of the shortest
prefix of the cells reaching `N / 32` vertices (the set `B₀`) in `mB0` (`bBlock_wp`).
-/

namespace GraphLinear.NamingMachine.SideB

open Finset Structured Routines GraphLinear.Refine Pilot SideLists SideClass SideMarks
  SideBridge SideRows SideRank SideRead
open scoped Classical

variable {w n : ℕ}

/-- The continuation after the sort of `B`: the pass over the classes, the count of the large
classes into `v + 47`, and the marks of `B₀` in `d + 22`. -/
def bCont (t v d : ℕ) : Stmt :=
  .seq (classPass t v (d + 35) (d + 26)) <| .seq (.alu .add (v + 47) (v + 70) (v + 41)) <|
    markLoop t v (d + 31) (d + 36) (d + 22) (v + 71)

/-- The ranking of `B` (list in `d + 31`, marks in `d + 21`, length in `v + 43`). -/
def bBlock (t a v d : ℕ) : Stmt :=
  rankBlock t a v (d + 21) (d + 31) (v + 43) (d + 32) (d + 34) (d + 35) (d + 36) (bCont t v d)

/-- A vertex has fewer neighbours in a set containing it than the set has vertices. -/
theorem nbrCount_lt {X : Graph n} {Y : Finset (Fin n)} {x : Fin n} (hx : x ∈ Y) :
    nbrCount X Y x < #Y :=
  card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, X.irrefl⟩)

/-- The keys of the machine are the numbers of neighbours in the marked set. -/
theorem keyfun_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (m l : List (Fin n)) :
    (fun j => ((l.map Fin.val).map (markCnt (rowsH es) (marksOf n m) 1)).getD j 0) =
      keyI (nbrCount X m.toFinset) l := by
  funext j
  simp only [keyI, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => markCnt_eq hes m x

/-- The degree sum of a list of vertices read from the rows. -/
theorem sum_deg_row {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (l : List (Fin n)) :
    ((l.map Fin.val).map (Incidence.deg (rowsH es))).sum = (l.map (deg X)).sum := by
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => deg_row_eq hes x

/-- The offsets of the rows end at twice the number of edges. -/
theorem off_rows (es : List (Fin n × Fin n)) :
    Incidence.off (rowsH es) n = 2 * es.length := by
  rw [Incidence.off_eq_length, Incidence.length_half, Incidence.vals, List.length_map]
  intro p hp
  have := Incidence.fst_mem_half (n := n) (es := Incidence.vals es) (fun e he => by
    simp only [Incidence.vals, List.mem_map] at he
    obtain ⟨e', -, rfl⟩ := he
    exact ⟨e'.1.isLt, e'.2.isLt⟩) p hp
  exact this

theorem bBlock_core {t a v d N c : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {l : List (Fin n)} {σ : HState} (hes : Input.IsEdgeList X es)
    (hrows : HasRows t a n (Incidence.vals es) σ) (hsep : Dense.Sep t a v d)
    (hN : σ.var (v + 20) = N) (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0)
    (h32 : σ.var (v + 44) = 32) (hl : l.Nodup) (hlN : l.length ≤ N) (hNn : N ≤ n)
    (hlen : σ.var (v + 43) = l.length)
    (hLB : σ.arr (d + 31) = tab N fun j => (l.map Fin.val).getD j 0)
    (hMB : σ.arr (d + 21) = marksOf n l) (hMB0 : σ.arr (d + 22) = tab n fun _ => 0)
    (hQO : (σ.arr (d + 26)).length = N + 1)
    (hdead : ∀ B ∈ [d + 32, d + 34, d + 35, d + 36], B ∉ σ.live)
    (hw : 2 * es.length + 2 < 2 ^ w) (hwn : 32 * n + 2 < 2 ^ w)
    (hcap : σ.used + 4 * N + 2 < 2 ^ w) :
    WP w (bBlock t a v d) (fun k τ => k ≤ 8 * (l.map (deg X)).sum + 70 * N + 35 ∧
      τ.var (v + 47) = badK (below (nbrCount X l.toFinset) l) c N ∧
      τ.arr (d + 22) =
        marksOf n (reachL N 32 (keyCellsL (nbrCount X l.toFinset) N l) 0).flatten) σ := by
  obtain ⟨hs1, hs2⟩ := hsep
  have hK : ∀ x ∈ l, nbrCount X l.toFinset x < N := fun x hx =>
    (nbrCount_lt (List.mem_toFinset.2 hx)).trans_le
      (by rw [List.toFinset_card_of_nodup hl]; exact hlN)
  have hoff := off_rows es
  have hlenM : (σ.arr (d + 21)).length = n := by rw [hMB, marksOf, length_tab]
  refine (rankBlock_wp (xs := l.map Fin.val) (n := n) (N := N) (H := rowsH es)
    (Bk := 26 * N + 13)
    (R := fun ρ => ρ.var (v + 47) = badK (below (nbrCount X l.toFinset) l) c N ∧
      ρ.arr (d + 22) =
        marksOf n (reachL N 32 (keyCellsL (nbrCount X l.toFinset) N l) 0).flatten)
    hs1 (by omega) hrows.var_one hN (by simpa using hlen)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (by simpa using hlN)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [hMB, markCnt_eq hes]; exact hK y hy)
    hLB hrows.offs hrows.placed.2.2
    (fun x hx y hy => by rw [hlenM]; exact lt_of_mem_row hes hx hy)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by simp) hdead (by rw [hoff]; exact hw) (by omega) hcap fun τ hτ => ?_).mono
    fun k ρ ⟨hk, hR⟩ => ⟨?_, hR⟩
  · set key := nbrCount X l.toFinset with hkey
    have hout := hτ.out
    have hends := hτ.ends
    rw [hMB, keyfun_eq hes] at hout hends
    simp only [List.length_map] at hout hends
    have hC : τ.arr (d + 35) = tab N fun k => below key l (k + 1) := by
      rw [hends]; exact tab_congr fun k _ => off_keyed_range (k + 1)
    have hv : ∀ x, ¬ (v + 80 ≤ x ∧ x < v + 100 ∨ v + 140 ≤ x ∧ x ≤ v + 145) →
        τ.var x = σ.var x := hτ.keeps.var
    have ha : ∀ B, ¬ (B = d + 32 ∨ B = d + 34 ∨ B = d + 35 ∨ B = d + 36) →
        τ.arr B = σ.arr B := hτ.keeps.arr
    have hbl := le_bel (bel := below key l) (N := N) (c := c) (fun k => below_mono (by omega))
      below_zero N
    have hbN : below key l N ≤ N := (below_le_length N).trans hlN
    rw [bCont, wp_seq]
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
    have h4 : τ₁.var (t + 4) = 1 := by
      rw [hv₁ _ (by omega), hv _ (by omega)]; exact hrows.var_one
    have hbad := hbl.2.2.2
    rw [wp_seq, wp_alu]
    simp only [Machine.AluOp.eval, h70, h41, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    have hP : headK (below key l) N N ≤ l.length := hbl.2.2.1.trans (below_le_length N)
    refine (markLoop_wp (n := n) (P := headK (below key l) N N)
      (ix := fun p => (sortIdx (keyI key l) N l.length).getD p 0)
      (sv := fun p => (cellVals (keyCellsL key N l)).getD p 0) hs1 (by omega) (by omega)
      (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact h4)
      (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact h71)
      (fun p hp => by
        obtain ⟨r1, r2, r3⟩ := read_sorted hK hlN (show p < l.length by omega)
        refine ⟨?_, ?_, r3⟩
        · simp only [HState.setVar_arr]
          rw [ha₁ _ (by omega), hout]; exact r1
        · simp only [HState.setVar_arr]
          rw [ha₁ _ (by omega), ha _ (by omega), hLB]; exact r2)
      (by simp only [HState.setVar_arr]; rw [ha₁ _ (by omega), ha _ (by omega), hMB0])
      (by omega) (by omega)).mono fun c₂ τ₃ ⟨hc₂, hMK₃, hf₃⟩ => ?_
    refine ⟨by omega, ?_, ?_⟩
    · simp only [frees, HState.free_var]
      rw [hf₃.ext.var _ (by omega)]
      simp
    · simp only [frees, HState.free_arr]
      simp only [show d + 22 ≠ d + 32 by omega, show d + 22 ≠ d + 34 by omega,
        show d + 22 ≠ d + 35 by omega, show d + 22 ≠ d + 36 by omega, ↓reduceIte, hMK₃]
      exact segMarks_reach hK
  · rw [sum_deg_row hes] at hk
    omega

/-- `bBlock` with its frame: it changes only `v + 47`, the variables `v + 60, …, v + 145`, the
live arrays `QO`, `mB0` and the dead scratch arrays `d + 32`, `d + 34, …, d + 36`. -/
theorem bBlock_wp {t a v d N c : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {l : List (Fin n)} {σ : HState} (hes : Input.IsEdgeList X es)
    (hrows : HasRows t a n (Incidence.vals es) σ) (hsep : Dense.Sep t a v d)
    (hN : σ.var (v + 20) = N) (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0)
    (h32 : σ.var (v + 44) = 32) (hl : l.Nodup) (hlN : l.length ≤ N) (hNn : N ≤ n)
    (hlen : σ.var (v + 43) = l.length)
    (hLB : σ.arr (d + 31) = tab N fun j => (l.map Fin.val).getD j 0)
    (hMB : σ.arr (d + 21) = marksOf n l) (hMB0 : σ.arr (d + 22) = tab n fun _ => 0)
    (hQO : (σ.arr (d + 26)).length = N + 1)
    (hdead : ∀ B ∈ [d + 32, d + 34, d + 35, d + 36], B ∉ σ.live ∧ σ.arr B = [])
    (hw : 2 * es.length + 2 < 2 ^ w) (hwn : 32 * n + 2 < 2 ^ w)
    (hcap : σ.used + 4 * N + 2 < 2 ^ w) :
    WP w (bBlock t a v d) (fun k τ => k ≤ 8 * (l.map (deg X)).sum + 70 * N + 35 ∧
      τ.var (v + 47) = badK (below (nbrCount X l.toFinset) l) c N ∧
      τ.arr (d + 22) =
        marksOf n (reachL N 32 (keyCellsL (nbrCount X l.toFinset) N l) 0).flatten ∧
      Frm (fun x => x = v + 47 ∨ v + 60 ≤ x ∧ x < v + 146)
        (fun B => B = d + 22 ∨ B = d + 26 ∨ B = d + 32 ∨ d + 34 ≤ B ∧ B ≤ d + 36) σ τ) σ :=
  (wp_frm (bBlock_core hes hrows hsep hN hc hz h32 hl hlN hNn hlen hLB hMB hMB0 hQO
      (fun B hB => (hdead B hB).1) hw hwn hcap)
    (fun x h => by
      simp only [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Assigns, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Writes, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, scopesArr, or_false, false_or] at h
      have h' : B = d + 32 ∨ B = d + 34 ∨ B = d + 35 ∨ B = d + 36 := by omega
      exact hdead B (by simpa using h'))
    (fun B => by
      simp [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Pushes])
    (by
      simp [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Reads])
    (by
      simp [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Prints])
    (by
      simp [bBlock, rankBlock, bCont, keyPass, keyRound, rowCnt, cntInner, forLoop,
        sortIdxProg, iotaPass, iotaRound, csortProg, csortBody, countPass, countRound,
        prefixPass, prefixRound, placePass, placeRound, classPass, classRound, markLoop,
        markRound, Stmt.Moves])).mono
    fun _ _ ⟨⟨hk, h47, h22⟩, hf⟩ => ⟨hk, h47, h22, hf⟩

end GraphLinear.NamingMachine.SideB
