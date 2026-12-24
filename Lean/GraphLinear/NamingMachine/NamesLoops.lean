import GraphLinear.NamingMachine.CellScan

/-!
# The scans of the names on the word RAM

The two scans of the current cells made by the names (Algorithm batches, `Naming.names`, on
lists `namesL`):

* `nmCntLoop_wp`: the number of the singleton cells into `v + 40`, in `10 nq + 3` operations;
* `nmWrLoop_wp`: the vertices of the singleton cells, in the order of the cells, appended to the
  names `K` (`NamesAt`): each is written at the position `v + 6` of `d + 3` and unmarked in
  `d + 4`, in `13 nq + 3` operations.
-/

namespace GraphLinear.NamingMachine

open Structured Routines CellScan

variable {n : ℕ} {w : ℕ}

/-- One round of the count of the singleton cells: `v + 40 += 1` when the cell has size `1`. -/
def nmCntBody (v d : ℕ) : Stmt :=
  .seq (cellSize v d) <| .seq (.alu .eq (v + 54) (v + 53) (v + 57)) <|
    .ite (v + 54) (.alu .add (v + 40) (v + 40) (v + 57)) .skip

/-- The count of the singleton cells. -/
def nmCntLoop (v d : ℕ) : Stmt := forLoop (v + 48) (v + 25) (v + 49) (v + 57) (nmCntBody v d)

/-- One round of the writing of the names: the vertex `x = QV[QO[j]]` of a singleton cell is
written at the position `v + 6` of `d + 3`, its mark in `d + 4` becomes `v + 56` (zero), and
`v + 6` grows by one. -/
def nmWrBody (v d : ℕ) : Stmt :=
  .seq (cellSize v d) <| .seq (.alu .eq (v + 54) (v + 53) (v + 57)) <|
    .ite (v + 54)
      (.seq (.load (v + 55) (d + 25) (v + 50)) <| .seq (.store (d + 3) (v + 6) (v + 55)) <|
        .seq (.store (d + 4) (v + 55) (v + 56)) (.alu .add (v + 6) (v + 6) (v + 57)))
      .skip

/-- The writing of the names. -/
def nmWrLoop (v d : ℕ) : Stmt := forLoop (v + 48) (v + 25) (v + 49) (v + 57) (nmWrBody v d)

namespace NamesLoops

/-- Every cell gives at most one name. -/
theorem length_namesL_le (ls : CellsL n) : (namesL ls).length ≤ ls.length := by
  induction ls with
  | nil => simp [namesL]
  | cons l ls ih =>
    have e : namesL (l :: ls) = (if l.length = 1 then l else []) ++ namesL ls := by
      simp [namesL]
    rw [e, List.length_append, List.length_cons]
    split_ifs with h <;> simp [h] <;> omega

/-- Writing at the end of a prefix. -/
theorem take_set_succ {l M : List ℕ} {p y : ℕ} (h : l.take p = M) (hp : p < l.length) :
    (l.set p y).take (p + 1) = M ++ [y] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl, h, List.getElem?_set_self hp]
  rfl

/-- Unmarking a vertex. -/
theorem set_marks (K : List (Fin n)) (x : Fin n) :
    (List.ofFn fun y : Fin n => if y ∈ K then 0 else 1).set x.val 0 =
      List.ofFn fun y : Fin n => if y ∈ K ++ [x] then 0 else 1 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_ofFn, List.mem_append, List.mem_singleton]
  by_cases hi : x.val = i
  · subst hi
    simp
  · have hne : (⟨i, by simpa using h2⟩ : Fin n) ≠ x := fun e => hi (by rw [← e])
    simp [hi, hne]

/-- The names survive an assignment of a variable other than their number. -/
theorem namesAt_setVar {v d x y : ℕ} {K : List (Fin n)} {ρ : HState} (h : NamesAt v d K ρ)
    (hx : v + 6 ≠ x) : NamesAt v d K (ρ.setVar x y) :=
  ⟨by rw [HState.setVar_apply, ite_eq_right hx]; exact h.nn, h.names, h.marks⟩

end NamesLoops

open NamesLoops

/-- **The count of the singleton cells.** With the offsets of the cells `ls` at the start of
`QO` and `0` in `v + 40`, the scan leaves the number of names `|namesL ls|` in `v + 40`, in
`10 |ls| + 3` operations. -/
theorem nmCntLoop_wp {v d : ℕ} {ls : CellsL n} {σ : HState}
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hnq : σ.var (v + 25) = ls.length) (h1 : σ.var (v + 57) = 1) (h0 : σ.var (v + 40) = 0)
    (hw : ls.length + 1 < 2 ^ w) (hwf : ls.flatten.length < 2 ^ w) :
    WP w (nmCntLoop v d) (fun c τ => c ≤ 10 * ls.length + 3 ∧
      τ.var (v + 40) = (namesL ls).length) σ := by
  refine forLoop_wp_const ls.length (fun k ρ => ρ.arr (d + 26) = σ.arr (d + 26) ∧
      ρ.var (v + 40) = (namesL (ls.take k)).length) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [nmCntBody, cellSize, Stmt.Assigns]) (by simp [nmCntBody, cellSize, Stmt.Assigns])
    (by simp [nmCntBody, cellSize, Stmt.Assigns]) hnq h1 hw
    (fun k ρ x ⟨h₁, h₂⟩ => ⟨by simpa using h₁, by simpa using h₂⟩)
    (fun k ρ x ⟨h₁, h₂⟩ => ⟨by simpa using h₁, by simpa using h₂⟩)
    ⟨rfl, by simp [h0, namesL]⟩ (fun k ρ hk ⟨ha, hs⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, hs⟩ _ _ _ _ => ⟨by omega, by rw [hs, List.take_of_length_le le_rfl]⟩)
  have hq' : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls) := by
    rw [ha]; exact hqo
  have hL := length_namesL_le (ls.take (k + 1))
  rw [namesL_take_succ hk] at hL
  rw [nmCntBody, wp_seq]
  refine cellSize_wp hq' hk hi hone hw hwf ?_
  wp_simp [hs, hone]
  rw [namesL_take_succ hk]
  by_cases hb : ls[k].length = 1
  · simp only [hb, ↓reduceIte, List.length_append, List.length_take] at hL ⊢
    refine ⟨by omega, ?_⟩
    rw [ite_eq_right one_ne_zero]
    exact ⟨by omega, le_rfl, ha, trivial⟩
  · simp only [hb, ↓reduceIte, List.length_append, List.length_nil] at hL ⊢
    exact ⟨by omega, by omega, ha, by omega⟩

/-- **The writing of the names.** With the cells `ls` in `QV`, `QO`, the names `K` written
(`NamesAt`), `n` cells in `d + 3`, room for the names of `ls` after `K`, and `0` in `v + 56`, the
scan appends the names `namesL ls` to `K`, in `13 |ls| + 3` operations. -/
theorem nmWrLoop_wp {v d : ℕ} {ls : CellsL n} {K : List (Fin n)} {σ : HState}
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hqv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls)
    (hnq : σ.var (v + 25) = ls.length) (h1 : σ.var (v + 57) = 1) (h56 : σ.var (v + 56) = 0)
    (hK : NamesAt v d K σ) (h3 : (σ.arr (d + 3)).length = n)
    (hKn : K.length + (namesL ls).length ≤ n) (hw : ls.length + 1 < 2 ^ w)
    (hnw : n + 1 < 2 ^ w) (hwf : ls.flatten.length < 2 ^ w) :
    WP w (nmWrLoop v d) (fun c τ => c ≤ 13 * ls.length + 3 ∧ NamesAt v d (K ++ namesL ls) τ ∧
      (τ.arr (d + 3)).length = n) σ := by
  refine forLoop_wp_const ls.length (fun k ρ => ρ.arr (d + 26) = σ.arr (d + 26) ∧
      ρ.arr (d + 25) = σ.arr (d + 25) ∧ ρ.var (v + 56) = 0 ∧
      NamesAt v d (K ++ namesL (ls.take k)) ρ ∧ (ρ.arr (d + 3)).length = n) 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [nmWrBody, cellSize, Stmt.Assigns]) (by simp [nmWrBody, cellSize, Stmt.Assigns])
    (by simp [nmWrBody, cellSize, Stmt.Assigns]) hnq h1 hw
    (fun k ρ x ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, by simpa using h₃,
      namesAt_setVar h₄ (by omega), h₅⟩)
    (fun k ρ x ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, by simpa using h₃,
      namesAt_setVar h₄ (by omega), h₅⟩)
    ⟨rfl, rfl, h56, by
      rw [List.take_zero, show namesL ([] : CellsL n) = [] from rfl, List.append_nil]; exact hK,
      h3⟩
    (fun k ρ hk ⟨ha, hb, h56', hN, h3'⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, _, hN, h3'⟩ _ _ _ _ => ⟨by omega, by
      rw [List.take_of_length_le le_rfl] at hN; exact hN, h3'⟩)
  have hq' : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls) := by
    rw [ha]; exact hqo
  have hv' : (ρ.arr (d + 25)).take ls.flatten.length = cellVals ls := by rw [hb]; exact hqv
  have hP := (namesL_take_prefix ls (k + 1)).length_le
  rw [nmWrBody, wp_seq]
  refine cellSize_wp hq' hk hi hone hw hwf ?_
  by_cases hb1 : ls[k].length = 1
  · obtain ⟨hql, hqx⟩ := qv_get hv' hk (by omega)
    have hm := hN.marks
    have hxe : ls[k] = [ls[k][0]'(by omega)] := List.ext_getElem (by simp [hb1]) fun i _ h2 => by
      have hi : i = 0 := by simp at h2; omega
      subst hi
      rfl
    have hnk : namesL (ls.take (k + 1)) = namesL (ls.take k) ++ [ls[k][0]'(by omega)] := by
      rw [namesL_take_succ hk, ite_eq_left hb1]
      exact congrArg _ hxe
    rw [hnk, List.length_append, List.length_singleton] at hP
    wp_simp [hone, hb1, hqx, hN.nn, h56']
    refine ⟨by omega, hql, by omega, by rw [hm, List.length_ofFn]; exact (ls[k][0]).isLt,
      by omega, le_rfl, ha, hb, ⟨?_, ?_, ?_⟩, h3'⟩
    · simp [hnk]
      omega
    · simp only [HState.setVar_arr, HState.setArr_arr, Nat.add_left_cancel_iff,
        Nat.reduceEqDiff, ↓reduceIte]
      have hn := hN.names
      simp only [List.length_append, List.map_append] at hn
      rw [hnk, show (K ++ (namesL (ls.take k) ++ [ls[k][0]])).length =
        K.length + (namesL (ls.take k)).length + 1 by simp; omega, take_set_succ hn (by omega)]
      simp
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      rw [hm, hnk, ← List.append_assoc, set_marks]
  · wp_simp [hone, hb1]
    have hnk : namesL (ls.take (k + 1)) = namesL (ls.take k) := by
      rw [namesL_take_succ hk, ite_eq_right hb1, List.append_nil]
    rw [hnk]
    exact ⟨by omega, ha, hb, h56', namesAt_setVar (namesAt_setVar (namesAt_setVar
      (namesAt_setVar (namesAt_setVar hN (by omega)) (by omega)) (by omega)) (by omega))
      (by omega), h3'⟩

end GraphLinear.NamingMachine
