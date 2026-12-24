import GraphLinear.NamingMachine.GlueFacts

/-!
# The compared data of the naming on the word RAM

`recordPassImpl` writes the first three cells of the log `d + 7`: `1`, the number `n - |K|` of
remaining vertices, and the number of edges of the graph `J` induced on the remaining vertices.
The last one is half the sum, over the rows of the remaining vertices, of the number of entries
that remain (`rowCount_eq`, `restDeg_eq`). At most `10 n + 12 m + 11` operations
(`recordPassImpl_spec`).
-/

namespace GraphLinear.NamingMachine

open Finset Machine Input Structured Routines GraphLinear.Refine
open Naming (sideOf sideSet)
open scoped Classical

variable {w n : ℕ}

namespace RecordPass

/-- One entry `y` of the row: `s := s + mark[y]`, then the next position and the test. -/
def entryRound (t a v d : ℕ) : Stmt :=
  .seq (.load (v + 51) (a + 2) (v + 48)) <| .seq (.load (v + 52) (d + 4) (v + 51)) <|
  .seq (.alu .add (v + 42) (v + 42) (v + 52)) <| .seq (.alu .add (v + 48) (v + 48) (t + 4))
    (.alu .lt (v + 50) (v + 48) (v + 49))

/-- The row of the vertex `x` in `v + 43`: from the position `off[x]` to `off[x + 1]`. -/
def rowScan (t a v d : ℕ) : Stmt :=
  .seq (.load (v + 48) (a + 3) (v + 43)) <| .seq (.alu .add (v + 49) (v + 43) (t + 4)) <|
  .seq (.load (v + 49) (a + 3) (v + 49)) <| .seq (.alu .lt (v + 50) (v + 48) (v + 49))
    (.loop (v + 50) (entryRound t a v d))

/-- One vertex: its row is scanned when its mark is `1`. -/
def vertexRound (t a v d : ℕ) : Stmt :=
  .seq (.load (v + 47) (d + 4) (v + 43)) (.ite (v + 47) (rowScan t a v d) .skip)

/-- The number of remaining entries of the row of a remaining vertex, `0` for the others. -/
noncomputable def cnt (H : List (ℕ × ℕ)) (R : Finset (Fin n)) (x : ℕ) : ℕ :=
  if inSet R x then rowCount (Incidence.row H) (inSet R) x else 0

theorem cnt_le (H : List (ℕ × ℕ)) (R : Finset (Fin n)) (x : ℕ) :
    cnt H R x ≤ Incidence.deg H x := by
  unfold cnt rowCount Incidence.deg
  split_ifs
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

theorem sum_cnt_le (H : List (ℕ × ℕ)) (R : Finset (Fin n)) (k : ℕ) :
    ∑ x ∈ range k, cnt H R x ≤ Incidence.off H k :=
  Finset.sum_le_sum fun x _ => cnt_le H R x

/-- The counts of the remaining vertices add up to twice the number of edges of `J`. -/
theorem sum_cnt {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (K : List (Fin n)) :
    ∑ x ∈ range n, cnt (Incidence.half (Incidence.vals es))
      (Residual.rest (⟨K, sideOf X⟩ : Residual.Input n)) x =
      2 * edgeCount (Residual.restGraph X ⟨K, sideOf X⟩) := by
  set R := Residual.rest (⟨K, sideOf X⟩ : Residual.Input n)
  have e : ∀ x : Fin n, cnt (Incidence.half (Incidence.vals es)) R x =
      if x ∈ R then nbrCount X R x else 0 := fun x => by
    rw [← rowCount_eq hes R x]
    simp [cnt, inSet, x.isLt]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_mem,
    univ_inter, restDeg_eq]

theorem fst_lt (es : List (Fin n × Fin n)) :
    ∀ p ∈ Incidence.half (Incidence.vals es), p.1 < n :=
  Incidence.fst_mem_half fun e he => by
    simp only [Incidence.vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.isLt, f.2.isLt⟩

theorem row_lt (es : List (Fin n × Fin n)) {x y : ℕ} (hx : x < n)
    (hy : y ∈ Incidence.row (Incidence.half (Incidence.vals es)) x) : y < n := by
  rw [← Incidence.map_val_rowsOf es ⟨x, hx⟩] at hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  exact z.isLt

/-- The mark of a vertex is `1` exactly when it remains. -/
theorem mark_eq (X : Graph n) (K : List (Fin n)) {y : ℕ} (hy : y < n) :
    (List.ofFn fun x : Fin n => if x ∈ K then 0 else 1)[y]?.getD 0 =
      if inSet (Residual.rest (⟨K, sideOf X⟩ : Residual.Input n)) y then 1 else 0 := by
  simp [hy, inSet, Residual.rest]

theorem filter_take_succ {l : List ℕ} {p : ℕ → Bool} {j : ℕ} (hj : j < l.length) :
    ((l.take (j + 1)).filter p).length =
      ((l.take j).filter p).length + if p l[j] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append,
    List.length_append]
  by_cases h : p l[j] <;> simp [h]

/-- **The scan of a row** adds the number of its remaining entries in `6 deg x + 5`
operations and writes no array. -/
theorem rowScan_wp {t a v d x s0 : ℕ} {H : List (ℕ × ℕ)} {R : Finset (Fin n)} {M : List ℕ}
    {ρ : HState} (hx : x < n) (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hsd : a + 4 ≤ d ∨ d + 100 ≤ a)
    (hH : ∀ p ∈ H, p.1 < n) (hrow : ∀ y ∈ Incidence.row H x, y < n)
    (h43 : ρ.var (v + 43) = x) (h1 : ρ.var (t + 4) = 1) (h42 : ρ.var (v + 42) = s0)
    (hs0 : s0 ≤ Incidence.off H x) (hA3 : ρ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hpl : Incidence.Placed a n H H ρ) (hM : ρ.arr (d + 4) = M) (hMl : M.length = n)
    (hMv : ∀ y < n, M[y]?.getD 0 = if inSet R y then 1 else 0) (hw : H.length + 2 < 2 ^ w)
    (hnw : n + 2 < 2 ^ w) :
    WP w (rowScan t a v d) (fun c ρ' => c = 6 * Incidence.deg H x + 5 ∧
      ρ'.var (v + 42) = s0 + rowCount (Incidence.row H) (inSet R) x ∧ ρ'.arr = ρ.arr) ρ := by
  have hlen : (ρ.arr (a + 2)).length = H.length := hpl.2.1
  have hoff1 : Incidence.off H (x + 1) = Incidence.off H x + Incidence.deg H x :=
    Incidence.off_succ H x
  have hoffle : Incidence.off H (x + 1) ≤ H.length := Incidence.off_le_length hH (by omega)
  have hv : ∀ i, i < 196 → t ≠ v + i := fun i hi => by omega
  have g0 := getD_tab (Incidence.off H) (show x < n + 1 by omega)
  have g1 := getD_tab (Incidence.off H) (show x + 1 < n + 1 by omega)
  rw [rowScan]
  wp_simp [h43, hA3, h1, g0, g1, length_tab, hv, Nat.reduceLT]
  refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count (Incidence.deg H x) (fun j ρ' => ρ'.var (v + 48) = Incidence.off H x + j ∧
      ρ'.var (v + 49) = Incidence.off H (x + 1) ∧
      ρ'.var (v + 50) = (if Incidence.off H x + j < Incidence.off H (x + 1) then 1 else 0) ∧
      ρ'.var (v + 42) = s0 + (((Incidence.row H x).take j).filter (inSet R)).length ∧
      ρ'.arr = ρ.arr ∧ ρ'.var (t + 4) = 1) (fun _ => 5) ?_ ?_ ?_ ?_
  · rintro j ρ' hj ⟨-, -, hf, -, -, -⟩
    rw [hf]
    by_cases hlt : Incidence.off H x + j < Incidence.off H (x + 1)
    · rw [ite_eq_left hlt]
      omega
    · rw [ite_eq_right hlt]
      omega
  · rintro j ρ' hj ⟨h48, h49, -, h42', harr, h1'⟩
    have hj' : j < (Incidence.row H x).length := hj
    have hget := hpl.2.2 x hx j hj
    have hy : (Incidence.row H x)[j] < n := hrow _ (List.getElem_mem _)
    have hval : (ρ.arr (a + 2))[Incidence.off H x + j]?.getD 0 = (Incidence.row H x)[j] := by
      rw [hget, List.getElem?_eq_getElem hj']; rfl
    have hfl : (((Incidence.row H x).take j).filter (inSet R)).length ≤ j :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    wp_simp [entryRound, h48, h49, h42', harr, h1', hval, hM, hMv _ hy, hv, Nat.reduceLT]
    refine ⟨by omega, by rw [hMl]; exact hy, by split_ifs <;> omega, by omega,
      by split_ifs <;> omega, by omega, by split_ifs <;> omega, ?_⟩
    rw [filter_take_succ hj']
    omega
  · rintro ρ' ⟨-, -, -, h42', harr, -⟩
    refine ⟨?_, ?_, harr⟩
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    · rw [h42', rowCount, Incidence.deg, List.take_length]
  · refine ⟨by simp, by simp, by simp, by simp [h42], by simp, by
      simp [h1, show t ≠ v + 44 by omega, show t ≠ v + 45 by omega, show t ≠ v + 46 by omega]⟩

end RecordPass

open RecordPass

/-- The compared data: `(d + 7)[0] := 1`, `(d + 7)[1] := n - |K|`, `(d + 7)[2] := |E(J)|`. -/
def recordPassImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 40) 0) <| .seq (.store (d + 7) (v + 40) (t + 4)) <|
  .seq (.alu .sub (v + 41) t (v + 6)) <| .seq (.store (d + 7) (t + 4) (v + 41)) <|
  .seq (.const (v + 42) 0) <|
  .seq (forLoop (v + 43) t (v + 44) (t + 4) (vertexRound t a v d)) <|
  .seq (.alu .add (v + 46) (t + 4) (t + 4)) <| .seq (.alu .div (v + 42) (v + 42) (v + 46))
    (.store (d + 7) (v + 46) (v + 42))

/-- The compared data cost at most `10 n + 12 m + 11` operations. -/
theorem recordPassImpl_spec : RecordPassSpec recordPassImpl := by
  intro w t a v d n r X es K σ hI hK hKn h7
  obtain ⟨hs1, hs2⟩ := hI.sep
  set H := Incidence.half (Incidence.vals es) with hH
  set R := Residual.rest (⟨K, sideOf X⟩ : Residual.Input n) with hRdef
  set E := edgeCount (Residual.restGraph X ⟨K, sideOf X⟩) with hE
  have hR := hI.rows
  have hn : σ.var t = n := hR.var_n
  have h1 : σ.var (t + 4) = 1 := hR.var_one
  have hcap := hI.cap
  have hHl : H.length = 2 * es.length := by
    rw [hH, Incidence.length_half, Incidence.vals, List.length_map]
  have hfst : ∀ p ∈ H, p.1 < n := fst_lt es
  have hoffn : Incidence.off H n = H.length := Incidence.off_eq_length hfst
  have hW := hI.words.2.1
  have hnw : n + 2 < 2 ^ w := by nlinarith
  have hHw : H.length + 2 < 2 ^ w := by omega
  have hv : ∀ i, i < 196 → t ≠ v + i := fun i hi => by omega
  have hMl : (σ.arr (d + 4)).length = n := by rw [hK.marks, List.length_ofFn]
  have hMv : ∀ y < n, (σ.arr (d + 4))[y]?.getD 0 = if inSet R y then 1 else 0 :=
    fun y hy => by rw [hK.marks]; exact mark_eq X K hy
  have hsum : ∑ x ∈ range n, cnt H R x = 2 * E := sum_cnt hI.edges K
  have hEle : 2 * E ≤ H.length := by rw [← hsum, ← hoffn]; exact sum_cnt_le H R n
  have hl7 : (((σ.arr (d + 7)).set 0 1).set 1 (n - K.length)).length =
      (σ.arr (d + 7)).length := by simp
  have hb : ∑ k ∈ range n, (7 + 6 * Incidence.deg H k + 3) = 10 * n + 6 * Incidence.off H n := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, Incidence.off]
    ring
  suffices hres : WP w (recordPassImpl t a v d) (fun c τ => c ≤ 20 * (n + 2 * es.length + 1) ∧
      τ.arr (d + 7) = (((σ.arr (d + 7)).set 0 1).set 1 (n - K.length)).set 2 E) σ by
    refine (GlueFacts.wp_frm (Q := fun c τ => c ≤ 20 * (n + 2 * es.length + 1) ∧
        τ.arr (d + 7) = (((σ.arr (d + 7)).set 0 1).set 1 (n - K.length)).set 2 E)
      (V := fun x => v + 40 ≤ x ∧ x < v + 60) (As := (· = d + 7))
      (hres.mono fun c τ h => ⟨h, fun B hB => by
        simp [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Writes] at hB
        subst hB
        rw [h.2, List.length_set, hl7]⟩)
      (fun x hx => by
        simp [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Assigns] at hx
        omega)
      (fun B hB => by
        simpa [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Writes] using hB)
      (by simp [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Reads])
      (by simp [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Prints])
      (by simp [recordPassImpl, vertexRound, rowScan, entryRound, forLoop, Stmt.Moves])).mono
        fun c τ ⟨⟨hc, h7'⟩, hf⟩ => ⟨hc, ?_, ?_, ?_, hf⟩
    · rw [h7', List.getElem?_set_ne (by norm_num), List.getElem?_set_ne (by norm_num),
        List.getElem?_set_self (by omega)]
    · rw [h7', List.getElem?_set_ne (by norm_num), List.getElem?_set_self (by simp; omega)]
    · rw [h7', List.getElem?_set_self (by simp; omega)]
  rw [recordPassImpl]
  wp_simp [hn, h1, hK.nn, hv, Nat.reduceLT]
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine forLoop_wp n (fun k ρ => ρ.var (v + 42) = ∑ x ∈ range k, cnt H R x ∧
      ρ.arr (a + 3) = tab (n + 1) (Incidence.off H) ∧ Incidence.Placed a n H H ρ ∧
      ρ.arr (d + 4) = σ.arr (d + 4) ∧
      ρ.arr (d + 7) = ((σ.arr (d + 7)).set 0 1).set 1 (n - K.length))
    (fun k => 7 + 6 * Incidence.deg H k)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [vertexRound, rowScan, entryRound, Stmt.Assigns])
    (by simp [vertexRound, rowScan, entryRound, Stmt.Assigns]; omega)
    (by simp [vertexRound, rowScan, entryRound, Stmt.Assigns]; omega)
    (by simp [hn, hv, Nat.reduceLT]) (by simp [h1, hv, Nat.reduceLT]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_ ?_ ?_
  · have e3 : a ≠ d + 4 := by omega
    have e2 : a ≠ d + 5 := by omega
    have e1 : a ≠ d + 6 := by omega
    refine ⟨by simp, by simp [e3, hR.offs, hH], ?_, by simp, by simp⟩
    have hp := hR.placed
    unfold Incidence.Placed at hp ⊢
    simpa [e1, e2] using hp
  · intro k ρ hk ⟨h42, hA3, hpl, hM4, hA7k⟩ hi hl ho
    rw [vertexRound, wp_seq, wp_load]
    refine ⟨by rw [hi, hM4, hMl]; exact hk, ?_⟩
    rw [wp_ite]
    simp only [HState.setVar_apply, ↓reduceIte, hi, hM4, hMv k hk]
    by_cases hin : inSet R k = true
    · simp only [hin, ↓reduceIte, one_ne_zero]
      refine (rowScan_wp (x := k) (M := σ.arr (d + 4)) (R := R) hk hs1 hs2 hfst
        (fun y hy => row_lt es hk hy) (by simp [hi]) (by simp [ho, hv, Nat.reduceLT])
        (by simp [h42]) (sum_cnt_le H R k) (by simp [hA3]) (by simpa using hpl)
        (by simp [hM4]) hMl hMv (by omega) hnw).mono fun c ρ' ⟨hc, h42', harr⟩ => ?_
      simp only [HState.setVar_arr] at harr
      refine ⟨by omega, ?_, by rw [harr]; exact hA3, ?_, by rw [harr]; exact hM4,
        by rw [harr]; exact hA7k⟩
      · rw [h42', Finset.sum_range_succ, cnt, ite_eq_left hin]
      · unfold Incidence.Placed at hpl ⊢
        rw [harr]; exact hpl
    · simp only [hin, Bool.false_eq_true, ↓reduceIte, wp_skip]
      refine ⟨by omega, ?_, by simpa using hA3, by simpa using hpl, by simpa using hM4,
        by simpa using hA7k⟩
      rw [Finset.sum_range_succ, cnt, ite_eq_right hin]
      simpa using h42
  · rintro c ρ hc ⟨h42, -, -, -, hA7k⟩ hi hf hl ho
    rw [hb, hoffn, hHl] at hc
    simp only [ho, h42, hA7k, hsum, hl7]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    congr 1
    omega

end GraphLinear.NamingMachine
