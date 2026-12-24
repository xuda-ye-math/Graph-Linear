import GraphLinear.BlocksMachine.Contracts
import GraphLinear.Routines.ListSetup
import GraphLinear.Routines.SortWithin
import GraphLinear.Routines.ListRank
import GraphLinear.Routines.DenseRank2

/-!
# The written routines of the operations on blocks

The copy of a prefix `copyN` / `copyPre`, the row indices of the entries `rowIdx`, the colours of
the entries `colPass` and one counting round on rows `roundStage`, which sorts the colour lists
of the rows (`sortWithinBody`), ranks them in shortlex order (`listRankBody`) and takes the dense
ranks of the pairs (old colour, rank of the list) (`denseRank2Prog`); the link with the round is
`round_eq_rankBy`. The contracts of the copy (`copyPre_spec`) and of the row indices
(`rowIdx_spec`) are proved here.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-- Copy the first `n` cells (`n` in the variable `nv`) of `A` into `B`: the counter `i`, the
flag `f`, the constant one in `one` (set here), the value in `tmp`. Cost `5 n + 4`. -/
def copyN (i f one tmp nv A B : ℕ) : Stmt :=
  .seq (.const one 1) <|
    forLoop i nv f one (.seq (.load tmp A i) (.store B i tmp))

/-- `copyPre v A B`: copy the first `u` cells of `A` into `B` (variables `v + 40, …, v + 43`). -/
def copyPre (v A B : ℕ) : Stmt := copyN (v + 40) (v + 42) (v + 41) (v + 43) v A B

/-- `rowIdx v OFF S`: for every row `x < u` and every `j` from `OFF[x]` to `OFF[x + 1] - 1`,
`S[j] := x` (variables `v + 40, …, v + 47`). Cost at most `8 u + 5 h + 6 ≤ 10 (u + h + 1)`. -/
def rowIdx (v OFF S : ℕ) : Stmt :=
  .seq (.const (v + 41) 1) <|
    forLoop (v + 40) v (v + 42) (v + 41) <|
      .seq (.load (v + 44) OFF (v + 40)) <|
      .seq (.alu .add (v + 45) (v + 40) (v + 41)) <|
      .seq (.load (v + 46) OFF (v + 45)) <|
      .seq (.alu .lt (v + 47) (v + 44) (v + 46)) <|
      .loop (v + 47) <|
        .seq (.store S (v + 44) (v + 40)) <|
        .seq (.alu .add (v + 44) (v + 44) (v + 41)) (.alu .lt (v + 47) (v + 44) (v + 46))

/-- `colPass v E CI CE`: `CE[i] := CI[E[i]]` for `i < h` (`h` in `v + 1`; variables
`v + 40, …, v + 44`): the colours of the entries of the rows. -/
def colPass (v E CI CE : ℕ) : Stmt :=
  .seq (.const (v + 41) 1) <|
    forLoop (v + 40) (v + 1) (v + 42) (v + 41) <|
      .seq (.load (v + 43) E (v + 40)) <| .seq (.load (v + 44) CI (v + 43))
        (.store CE (v + 40) (v + 44))

/-- **One round on rows** (`RoundSpec`). Arrays: `e` the exact offsets (`u + 1` cells), `e + 1`
the exact entries (`h`), `e + 2` their colours, `e + 3` the sorted colour lists, `e + 4` their
shortlex ranks (`u`); `sortWithinBody` with the arrays `e + 8, …, e + 15` and the variables
`v + 50, …, v + 61`; `listRankBody` with `e + 16, …, e + 35` and `v + 70, …, v + 89`;
`denseRank2Prog` with `e + 36, …, e + 41` and `v + 100, …, v + 111`, whose continuation copies
the ranks into `CO`. The colour bound `M` of the lists and both key bounds are `u` (in `v`).
Hand count: `≤ 432 u + 231 h + 270 ≤ 600 (u + h + 1)` operations, peak
`2 u + 3 h + 1 + 16 (2 u + h + 1) ≤ 64 (u + h + 1)` cells. -/
def roundStage (v e OFF ADJ CI CO : ℕ) : Stmt :=
  .seq (.const (v + 41) 1) <| .seq (.alu .add (v + 44) v (v + 41)) <|
  .scope e (v + 44) <| .scope (e + 1) (v + 1) <| .scope (e + 2) (v + 1) <|
  .scope (e + 3) (v + 1) <| .scope (e + 4) v <|
  .seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 44) OFF e) <|
  .seq (copyN (v + 40) (v + 42) (v + 41) (v + 43) (v + 1) ADJ (e + 1)) <|
  .seq (colPass v (e + 1) CI (e + 2)) <|
  .seq (sortWithinBody (v + 50) v (v + 1) v e (e + 2) (e + 8) (e + 3)) <|
  .seq (listRankBody (v + 70) v (v + 1) v e (e + 3) (e + 16) (e + 4)) <|
  denseRank2Prog (v + 100) v v v CI (e + 4) (e + 36) (e + 37) (e + 38) (e + 39) (e + 40) (e + 41)
    (copyN (v + 40) (v + 42) (v + 41) (v + 43) v (e + 36) CO)

theorem copyPre_spec : CopySpec copyPre := by
  intro w v A B u l σ hu hl hA hB hAB hw
  obtain ⟨r, hr⟩ := hA
  have hlenA : u ≤ (σ.arr A).length := by rw [← hr, List.length_append, hl]; omega
  have hgetA : ∀ k, k < u → (σ.arr A)[k]?.getD 0 = l[k]?.getD 0 := fun k hk => by
    rw [← hr, List.getElem?_append_left (by omega)]
  unfold copyPre copyN
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const u (fun k ρ => (ρ.arr B).take k = l.take k ∧
      Fr (win v 40 200) (· = B) σ ρ) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hu]) (by simp) (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp, Fr.setVar _ (by simp only [win]; omega) _⟩
  · rintro k ρ hk ⟨h1, h2⟩ hi hlim hone
    have hAρ : ρ.arr A = σ.arr A := h2.arr A hAB
    have hBl : (ρ.arr B).length = (σ.arr B).length := h2.len B
    rw [wp_seq, wp_load]
    refine ⟨by rw [hi, hAρ]; omega, ?_⟩
    rw [wp_store]
    simp only [HState.setVar_var, HState.setVar_arr, Function.update_self,
      Function.update_of_ne (show v + 40 ≠ v + 43 by omega), hi]
    refine ⟨by rw [hBl]; omega, by omega, ?_, ?_⟩
    · simp only [HState.setArr_arr, ite_true]
      rw [hAρ, hgetA k hk, List.take_add_one, List.take_add_one, List.take_set, h1,
        List.getElem?_set_self (by omega)]
      rw [List.set_eq_of_length_le (by simp), List.getElem?_eq_getElem (by omega)]
      rfl
    · refine (h2.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans ⟨fun _ _ => rfl,
        fun C hC => by simp [hC], fun C => ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [HState.setArr_arr]
      split_ifs with h
      · subst h; simp
      · rfl
  · rintro c ρ hc ⟨h1, h2⟩ - - - -
    refine ⟨by omega, ?_, h2⟩
    rw [List.prefix_iff_eq_take, hl, h1, List.take_of_length_le (by omega)]

/-! ### The row indices -/

/-- The row indices of the entries of the rows are the lists of the entries of the family of
the rows (`lstOf`). -/
theorem map_fst_rowPairs {u : ℕ} (M : Mat u) :
    (rowPairs M).map Prod.fst = tab (onesOn M univ) (lstOf (rowsOf M)) := by
  have hA : (ents (rowsOf M)).length = onesOn M univ := by
    rw [length_ents, length_flatten_rowsOf]
  have e1 : tab (onesOn M univ) (lstOf (rowsOf M)) = (ents (rowsOf M)).map Prod.fst := by
    refine List.ext_getElem (by simp [hA]) fun i h₁ h₂ => ?_
    simp only [tab, List.getElem_map, List.getElem_range, lstOf]
    rw [List.getD_eq_getElem _ _ (by simpa using h₂)]
  rw [e1, rowPairs, ents, List.map_flatMap, List.map_flatten, List.map_map, length_rowsOf,
    List.flatMap_def, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hl : len (rowsOf M) x = (rowL M x).length := by
    rw [len, List.getD_eq_getElem _ _ (by simp)]
    simp [rowsOf]
  simp only [Function.comp_apply, List.map_map, hl]
  rw [show (Prod.fst ∘ fun y => ((x : ℕ), y)) = Function.const ℕ (x : ℕ) from rfl,
    List.map_const, List.map_const, List.length_range]

namespace Code

/-- A store into an array of the written set stays inside a frame. -/
theorem fr_set {W B : ℕ → Prop} {σ ρ : HState} (h : Fr W B σ ρ) {A : ℕ} (hA : B A)
    (i x : ℕ) : Fr W B σ (ρ.setArr A ((ρ.arr A).set i x)) :=
  h.trans ⟨fun _ _ => rfl, fun C hC => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · exact absurd (by subst e; exact hA) hC
      · rfl, fun C => by
      simp only [HState.setArr_arr]
      split_ifs with e
      · subst e; simp
      · rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One more cell of a prefix. -/
theorem take_succ_set {l T : List ℕ} {n a : ℕ} (hn : n < l.length) (hT : T[n]? = some a)
    (h : l.take n = T.take n) : (l.set n a).take (n + 1) = T.take (n + 1) := by
  rw [List.take_add_one, List.take_add_one, List.take_set, h, List.getElem?_set_self hn, hT,
    List.set_eq_of_length_le (by simp)]

end Code

open Code in
/-- **The row indices** (`RowIdxSpec`): `rowIdx` writes the row of every entry of the rows, in
at most `8 u + 4 h + 4` operations. -/
theorem rowIdx_spec : RowIdxSpec rowIdx := by
  intro w v OFF ADJ S u M σ hu hh hrows hS hSO hw
  have hlen : (rowsOf M).length = u := length_rowsOf M
  have hfl : (rowsOf M).flatten.length = onesOn M univ := length_flatten_rowsOf M
  obtain ⟨r, hr⟩ := hrows.off
  have hOFFl : u + 1 ≤ (σ.arr OFF).length := by
    rw [← hr, List.length_append, length_tab]; omega
  have hOFF : ∀ x, x ≤ u → (σ.arr OFF)[x]?.getD 0 = offs (rowsOf M) x := fun x hx => by
    rw [← hr, List.getElem?_append_left (by rw [length_tab]; omega), getD_tab _ (by omega)]
  have hsucc : ∀ x, x < u → offs (rowsOf M) (x + 1) = offs (rowsOf M) x + len (rowsOf M) x :=
    fun x hx => offs_succ (by omega)
  have hU : offs (rowsOf M) u = onesOn M univ := by
    have h : offs (rowsOf M) (rowsOf M).length = (rowsOf M).flatten.length := offs_length
    rwa [hlen, hfl] at h
  have hle : ∀ x, x ≤ u → offs (rowsOf M) x ≤ onesOn M univ := fun x hx => by
    rw [← hfl]; exact offs_le (by omega)
  have hsum : ∑ x ∈ range u, len (rowsOf M) x = onesOn M univ := by
    rw [← offs_eq_sum (ls := rowsOf M) (i := u) (by omega), hU]
  set T := tab (onesOn M univ) (lstOf (rowsOf M)) with hT
  have hTx : ∀ x k, x < u → k < len (rowsOf M) x →
      T[offs (rowsOf M) x + k]? = some x := fun x k hx hk => by
    have h1 := hsucc x hx
    have h2 := hle (x + 1) (by omega)
    rw [hT, getElem?_tab _ (by omega), lstOf_offs (by omega) hk]
  have hTl : T.length = onesOn M univ := length_tab _ _
  unfold rowIdx
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp u (fun x ρ => (ρ.arr S).take (offs (rowsOf M) x) =
      T.take (offs (rowsOf M) x) ∧ Fr (win v 40 200) (· = S) σ ρ)
    (fun x => 4 * len (rowsOf M) x + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hu]) (by simp) (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp [offs], Fr.setVar _ (by simp only [win]; omega) _⟩
  · rintro k ρ hk ⟨h1, h2⟩ hi hlim hone
    have hOFFρ : ρ.arr OFF = σ.arr OFF := h2.arr OFF fun e => hSO e.symm
    have hSl : (ρ.arr S).length = (σ.arr S).length := h2.len S
    have hs := hsucc k hk
    have hl1 := hle (k + 1) (by omega)
    have o0 := hOFF k (by omega)
    have o1 := hOFF (k + 1) (by omega)
    wp_simp [hi, hone, hOFFρ, o0, o1]
    refine ⟨by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
    refine wp_loop_count_const (len (rowsOf M) k) (fun j τ =>
        τ.var (v + 44) = offs (rowsOf M) k + j ∧
        τ.var (v + 47) = (if offs (rowsOf M) k + j < offs (rowsOf M) (k + 1) then 1 else 0) ∧
        τ.var (v + 46) = offs (rowsOf M) (k + 1) ∧ τ.var (v + 40) = k ∧ τ.var (v + 41) = 1 ∧
        (τ.arr S).take (offs (rowsOf M) k + j) = T.take (offs (rowsOf M) k + j) ∧
        Fr (win v 40 200) (· = S) σ τ) 3 ?_ ?_ ?_ ?_
    · rintro j τ hj ⟨-, hf, -⟩
      rw [hf]
      split_ifs <;> simp <;> omega
    · rintro j τ hj ⟨t44, t47, t46, t40, t41, tS, tF⟩
      wp_simp [t44, t41, t46, t40]
      refine ⟨by rw [tF.len]; omega, by omega, by split_ifs <;> omega, by omega,
        by rw [Nat.add_assoc], ?_, ?_⟩
      · rw [← Nat.add_assoc]
        exact take_succ_set (by rw [tF.len]; omega) (hTx k j hk hj) tS
      · exact ((fr_set tF rfl _ _).trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
          (Fr.setVar _ (by simp only [win]; omega) _)
    · rintro τ ⟨-, -, -, -, -, tS, tF⟩
      refine ⟨by omega, ?_, tF⟩
      rw [hs]
      exact tS
    · refine ⟨by simp, by simp, by simp, by simp [hi], by simp [hone], by simpa using h1, ?_⟩
      exact (((h2.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
        (Fr.setVar _ (by simp only [win]; omega) _)).trans
        (Fr.setVar _ (by simp only [win]; omega) _)).trans
        (Fr.setVar _ (by simp only [win]; omega) _)
  · rintro c ρ hc ⟨h1, h2⟩ - - - -
    have e : ∑ k ∈ range u, (4 * len (rowsOf M) k + 5 + 3) = 4 * onesOn M univ + 8 * u := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp
      ring
    refine ⟨by omega, ?_, h2⟩
    rw [map_fst_rowPairs, List.prefix_iff_eq_take, ← hT, hTl, ← hU, h1, hU, ← hTl,
      List.take_length]

end GraphLinear.BlocksMachine
