import GraphLinear.PhasesMachine.Contracts
import GraphLinear.Dense.CompStart
import GraphLinear.BlocksMachine.Code
import GraphLinear.PhasesMachine.FrTac

/-!
# The components of the cut matrix on the word RAM: the code and the scan of a row

The routine `comps` (`CompsSpec`) finds the components of a symmetric compact matrix `E`
ignoring its loops, by breadth-first search over its rows (`RowsAt E OFFE ADJE`, the arrays
`d + 106`, `d + 107`). The array `CL = d + 110` is the queue: the points are appended at the
tail `v + 1201`, component by component, and read at the head `v + 1202`; the scoped array
`d + 300` marks the reached points, `CID = d + 108` receives the index of the component of every
reached point (the counter `v + 214`), and `COFF = d + 109` the offsets of the components.

This file holds the code, the description of the queue (`QAt`), the static context (`Ctx`), the
rows of a point as a list of numbers (`rowN`) and the scan of one row (`row_wp`): an entry that
is not reached yet is marked and appended, in at most `8` operations per entry.
-/

namespace GraphLinear.PhasesMachine.CompSearch

open Finset Blocks Structured Routines BlocksMachine Dense.Comp
open scoped Classical

/-! ### The code -/

/-- One entry of the row being scanned: the position `OFF[y] + j`, the entry `z`, and, if `z`
is not marked, mark it, append it to the queue and give it the current component index. -/
def entry (v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 1212) (v + 1207) (v + 1210)) <|
  .seq (.load (v + 1213) (d + 107) (v + 1212)) <| .seq (.load (v + 1214) (d + 300) (v + 1213)) <|
  .ite (v + 1214) .skip
    (.seq (.store (d + 300) (v + 1213) (v + 204)) <|
      .seq (.store (d + 110) (v + 1201) (v + 1213)) <|
      .seq (.store (d + 108) (v + 1213) (v + 214)) (.alu .add (v + 1201) (v + 1201) (v + 204)))

/-- One step of the search: dequeue the point `y` at the head, scan its row, and set the loop
flag `v + 1215` to `head < tail`. -/
def step (v d : ℕ) : Stmt :=
  .seq (.load (v + 1206) (d + 110) (v + 1202)) <|
  .seq (.alu .add (v + 1202) (v + 1202) (v + 204)) <|
  .seq (.load (v + 1207) (d + 106) (v + 1206)) <|
  .seq (.alu .add (v + 1208) (v + 1206) (v + 204)) <|
  .seq (.load (v + 1209) (d + 106) (v + 1208)) <|
  .seq (.alu .sub (v + 1209) (v + 1209) (v + 1207)) <|
  .seq (forLoop (v + 1210) (v + 1209) (v + 1211) (v + 204) (entry v d)) <|
  .alu .lt (v + 1215) (v + 1202) (v + 1201)

/-- A new component, opened by the unmarked point `x` (in `v + 1203`): its offset into `COFF`,
`x` marked and appended, the search, and the counter of the components. -/
def newComp (v d : ℕ) : Stmt :=
  .seq (.store (d + 109) (v + 214) (v + 1201)) <|
  .seq (.store (d + 300) (v + 1203) (v + 204)) <|
  .seq (.store (d + 110) (v + 1201) (v + 1203)) <|
  .seq (.store (d + 108) (v + 1203) (v + 214)) <|
  .seq (.alu .mul (v + 1202) (v + 1201) (v + 204)) <|
  .seq (.alu .add (v + 1201) (v + 1201) (v + 204)) <|
  .seq (.alu .lt (v + 1215) (v + 1202) (v + 1201)) <|
  .seq (.loop (v + 1215) (step v d)) (.alu .add (v + 214) (v + 214) (v + 204))

/-- One point `x` (in `v + 1203`) of the scan: an unmarked point opens a new component. -/
def scanBody (v d : ℕ) : Stmt :=
  .seq (.load (v + 1205) (d + 300) (v + 1203)) (.ite (v + 1205) .skip (newComp v d))

/-! ### Rows as lists of numbers -/

variable {u : ℕ}

/-- The row of a point given as a number (empty from `u` on). -/
def rowN (E : Mat u) (y : ℕ) : List ℕ := if h : y < u then rowL E ⟨y, h⟩ else []

theorem rowN_of_lt (E : Mat u) {y : ℕ} (hy : y < u) : rowN E y = rowL E ⟨y, hy⟩ := by
  simp [rowN, hy]

theorem lt_of_mem_rowN {E : Mat u} {y z : ℕ} (h : z ∈ rowN E y) : z < u := by
  unfold rowN at h
  split_ifs at h
  · exact lt_of_mem_rowL h
  · simp at h

theorem len_rowsOf (E : Mat u) {y : ℕ} (hy : y < u) : len (rowsOf E) y = (rowN E y).length := by
  rw [len, List.getD_eq_getElem _ _ (by simpa using hy), rowN_of_lt E hy]
  simp [rowsOf]

/-- The rows of all points hold `h_E` entries. -/
theorem sum_rowN (E : Mat u) : ∑ y ∈ range u, (rowN E y).length = onesOn E univ := by
  rw [← length_flatten_rowsOf, ← offs_length, length_rowsOf,
    offs_eq_sum (by rw [length_rowsOf])]
  exact Finset.sum_congr rfl fun y hy => (len_rowsOf E (mem_range.1 hy)).symm

/-- The offsets of the row of `y` in the rows form. -/
theorem rowsAt_offs {E : Mat u} {OFF ADJ : ℕ} {ρ : HState} (h : RowsAt E OFF ADJ ρ) {y : ℕ}
    (hy : y < u) :
    y + 1 < (ρ.arr OFF).length ∧ (ρ.arr OFF)[y]?.getD 0 = offs (rowsOf E) y ∧
      (ρ.arr OFF)[y + 1]?.getD 0 = offs (rowsOf E) y + (rowN E y).length ∧
      offs (rowsOf E) y + (rowN E y).length ≤ onesOn E univ := by
  obtain ⟨r, hr⟩ := h.off
  have hs : offs (rowsOf E) (y + 1) = offs (rowsOf E) y + (rowN E y).length := by
    rw [offs_succ (by simpa using hy), len_rowsOf E hy]
  refine ⟨by rw [← hr, List.length_append, length_tab]; omega, ?_, ?_, ?_⟩
  · rw [← hr, List.getElem?_append_left (by rw [length_tab]; omega), getD_tab _ (by omega)]
  · rw [← hr, List.getElem?_append_left (by rw [length_tab]; omega), getD_tab _ (by omega), hs]
  · rw [← hs, ← length_flatten_rowsOf]
    exact offs_le (by simp; omega)

/-- The entry `j` of the row of `y` in the rows form. -/
theorem rowsAt_entry {E : Mat u} {OFF ADJ : ℕ} {ρ : HState} (h : RowsAt E OFF ADJ ρ) {y j : ℕ}
    (hy : y < u) (hj : j < (rowN E y).length) :
    offs (rowsOf E) y + j < (ρ.arr ADJ).length ∧
      (ρ.arr ADJ)[offs (rowsOf E) y + j]?.getD 0 = (rowN E y)[j] := by
  obtain ⟨r, hr⟩ := h.adj
  have hj' : j < len (rowsOf E) y := by rw [len_rowsOf E hy]; exact hj
  have e := getElem?_flatten (ls := rowsOf E) (by simpa using hy) hj'
  have hl : offs (rowsOf E) y + j < (rowsOf E).flatten.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at e
    exact absurd e (by simp)
  refine ⟨by rw [← hr, List.length_append]; omega, ?_⟩
  rw [← hr, List.getElem?_append_left hl, e, Option.getD_some]
  have e2 : (rowsOf E).getD y [] = rowN E y := by
    rw [List.getD_eq_getElem _ _ (by simpa using hy), rowN_of_lt E hy]
    simp [rowsOf]
  rw [e2, List.getD_eq_getElem _ _ hj]

/-! ### The context and the queue -/

/-- The static context of the search: the rows of `E`, the constant one, the order `u`, the
lengths of the capacity arrays, and the word bound. -/
structure Ctx (w v d u : ℕ) (E : Mat u) (ρ : HState) : Prop where
  rows : RowsAt E (d + 106) (d + 107) ρ
  one : ρ.var (v + 204) = 1
  size : ρ.var (v + 1000) = u
  lcid : u ≤ (ρ.arr (d + 108)).length
  lcoff : u + 1 ≤ (ρ.arr (d + 109)).length
  lcl : u ≤ (ρ.arr (d + 110)).length
  word : onesOn E univ + u + 2 < 2 ^ w

/-- The context passes along a frame that keeps the rows, the one and the order. -/
theorem Ctx.of_fr {w v d : ℕ} {E : Mat u} {ρ ρ' : HState} {W B : ℕ → Prop}
    (h : Ctx w v d u E ρ) (hf : Fr W B ρ ρ') (h1 : ¬ W (v + 204)) (h2 : ¬ W (v + 1000))
    (h6 : ¬ B (d + 106)) (h7 : ¬ B (d + 107)) : Ctx w v d u E ρ' where
  rows := h.rows.of_eq (hf.arr _ h6) (hf.arr _ h7)
  one := by rw [hf.var _ h1, h.one]
  size := by rw [hf.var _ h2, h.size]
  lcid := by rw [hf.len]; exact h.lcid
  lcoff := by rw [hf.len]; exact h.lcoff
  lcl := by rw [hf.len]; exact h.lcl
  word := h.word

/-- **The queue** `Q` (all points reached so far, component by component): its length in the
tail `v + 1201`, its cells at the front of `CL`, the marks of its points in the scoped array
`d + 300` (`u` cells), and the component index `cid z` of every point `z` of `Q` in `CID`. -/
structure QAt (v d u : ℕ) (Q : List ℕ) (cid : ℕ → ℕ) (ρ : HState) : Prop where
  tl : ρ.var (v + 1201) = Q.length
  cl : (ρ.arr (d + 110)).take Q.length = Q
  marks : ρ.arr (d + 300) = tab u fun z => if z ∈ Q then 1 else 0
  cid : ∀ z ∈ Q, (ρ.arr (d + 108))[z]? = some (cid z)
  nodup : Q.Nodup
  lt : ∀ z ∈ Q, z < u

theorem QAt.of_eq {v d : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ ρ' : HState} (h : QAt v d u Q cid ρ)
    (h1 : ρ'.var (v + 1201) = ρ.var (v + 1201)) (h2 : ρ'.arr (d + 110) = ρ.arr (d + 110))
    (h3 : ρ'.arr (d + 300) = ρ.arr (d + 300)) (h4 : ρ'.arr (d + 108) = ρ.arr (d + 108)) :
    QAt v d u Q cid ρ' :=
  ⟨h1.trans h.tl, h2 ▸ h.cl, h3.trans h.marks, fun z hz => h4 ▸ h.cid z hz, h.nodup, h.lt⟩

theorem QAt.length_le {v d : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ : HState}
    (h : QAt v d u Q cid ρ) : Q.length ≤ u :=
  length_le_of_nodup h.nodup h.lt

/-- The queue after appending the unmarked point `z`. -/
theorem QAt.append {v d : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ ρ' : HState} {z : ℕ}
    (h : QAt v d u Q cid ρ) (hz : z < u) (hzQ : z ∉ Q) (hcl : u ≤ (ρ.arr (d + 110)).length)
    (hci : u ≤ (ρ.arr (d + 108)).length) (h1 : ρ'.var (v + 1201) = Q.length + 1)
    (h2 : ρ'.arr (d + 110) = (ρ.arr (d + 110)).set Q.length z)
    (h3 : ρ'.arr (d + 300) = (ρ.arr (d + 300)).set z 1)
    (h4 : ρ'.arr (d + 108) = (ρ.arr (d + 108)).set z (cid z)) :
    QAt v d u (Q ++ [z]) cid ρ' := by
  have hnd : (Q ++ [z]).Nodup := List.nodup_append.2 ⟨h.nodup, List.nodup_singleton z,
    fun a ha b hb e => by rw [List.mem_singleton] at hb; subst hb; subst e; exact hzQ ha⟩
  have hlt : ∀ y ∈ Q ++ [z], y < u := fun y hy => by
    rcases List.mem_append.1 hy with h' | h'
    · exact h.lt y h'
    · rw [List.mem_singleton.1 h']; exact hz
  have hlen : Q.length < u := by
    have := length_le_of_nodup hnd hlt
    simp at this; omega
  refine ⟨by rw [h1, List.length_append, List.length_singleton], ?_, ?_, fun y hy => ?_, hnd, hlt⟩
  · rw [h2, List.length_append, List.length_singleton, take_set_succ (by omega), h.cl]
  · rw [h3, h.marks, set_tab]
    refine tab_congr fun y _ => ?_
    rw [Function.update_apply]
    by_cases e : y = z
    · simp [e]
    · simp [e]
  · rw [h4]
    by_cases e : y = z
    · subst e
      rw [List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm e)]
      exact h.cid y (by simpa [e] using hy)

/-- The marks of the queue, read by a load. -/
theorem QAt.mark {v d : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ : HState} (h : QAt v d u Q cid ρ)
    {z : ℕ} (hz : z < u) :
    z < (ρ.arr (d + 300)).length ∧
      (ρ.arr (d + 300))[z]?.getD 0 = if z ∈ Q then 1 else 0 := by
  rw [h.marks, length_tab, getD_tab _ hz]
  exact ⟨hz, rfl⟩

/-! ### One entry -/


/-- The frame of the scan of a row. -/
def WR (v : ℕ) (x : ℕ) : Prop := x = v + 1201 ∨ v + 1210 ≤ x ∧ x ≤ v + 1214

/-- The arrays written by the search. -/
def BS (d : ℕ) (B : ℕ) : Prop := B = d + 108 ∨ B = d + 110 ∨ B = d + 300

open Code in
/-- **One entry** `z` of the row of `y`: if it is not reached yet, it is marked, appended and
given the current component index; at most `8` operations. -/
theorem entry_wp {w v d : ℕ} {E : Mat u} {y j : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ : HState}
    (hC : Ctx w v d u E ρ) (hy : y < u) (hj : j < (rowN E y).length)
    (h07 : ρ.var (v + 1207) = offs (rowsOf E) y) (h10 : ρ.var (v + 1210) = j)
    (hq : QAt v d u Q cid ρ) (hck : ∀ z, z ∉ Q → cid z = ρ.var (v + 214)) :
    WP w (entry v d) (fun c ρ' => c ≤ 8 ∧ QAt v d u (visit (fun _ => 1) Q (rowN E y)[j]) cid ρ' ∧
      Fr (WR v) (BS d) ρ ρ') ρ := by
  obtain ⟨o1, -, -, o4⟩ := rowsAt_offs hC.rows hy
  obtain ⟨e1, e2⟩ := rowsAt_entry hC.rows hy hj
  set z := (rowN E y)[j] with hzdef
  have hz : z < u := lt_of_mem_rowN (List.getElem_mem hj)
  obtain ⟨m1, m2⟩ := hq.mark hz
  have hQl := hq.length_le
  have hw := hC.word
  by_cases hzQ : z ∈ Q
  · have hv : visit (fun _ => 1) Q z = Q := by simp [visit, hzQ]
    rw [hv]
    wp_simp [entry, h07, h10, e2, m2, hzQ]
    refine ⟨by omega, e1, m1, by omega, hq.of_eq (by simp) (by simp) (by simp) (by simp), ?_⟩
    fr_close [WR, BS]
  · have hv : visit (fun _ => 1) Q z = Q ++ [z] := by simp [visit, hzQ]
    have hlt : Q.length < u := by
      have := length_le_of_nodup (List.nodup_append.2 ⟨hq.nodup, List.nodup_singleton z,
        fun a ha b hb e => by rw [List.mem_singleton] at hb; subst hb; subst e; exact hzQ ha⟩)
        (n := u) fun a ha => by
          rcases List.mem_append.1 ha with h' | h'
          · exact hq.lt a h'
          · rw [List.mem_singleton.1 h']; exact hz
      simp at this; omega
    rw [hv]
    wp_simp [entry, h07, h10, e2, m2, hzQ, hq.tl, hC.one]
    refine ⟨by omega, e1, m1, m1, by have := hC.lcl; omega, by have := hC.lcid; omega,
      by omega, le_rfl, ?_, ?_⟩
    · refine hq.append hz hzQ hC.lcl hC.lcid (by simp) (by simp) (by simp) ?_
      simp only [HState.setVar_arr, HState.setArr_arr]
      rw [hck z hzQ]
      simp
    · fr_close [WR, BS]

/-! ### The scan of a row -/

/-- **The scan of the row of `y`** (its offset in `v + 1207`, its length in `v + 1209`) visits
its entries in order, in at most `11 |row y| + 3` operations. -/
theorem row_wp {w v d : ℕ} {E : Mat u} {y : ℕ} {Q : List ℕ} {cid : ℕ → ℕ} {ρ : HState}
    (hC : Ctx w v d u E ρ) (hy : y < u)
    (h07 : ρ.var (v + 1207) = offs (rowsOf E) y) (h09 : ρ.var (v + 1209) = (rowN E y).length)
    (hq : QAt v d u Q cid ρ) (hck : ∀ z, z ∉ Q → cid z = ρ.var (v + 214)) :
    WP w (forLoop (v + 1210) (v + 1209) (v + 1211) (v + 204) (entry v d)) (fun c ρ' =>
      c ≤ 11 * (rowN E y).length + 3 ∧
      QAt v d u ((rowN E y).foldl (visit (fun _ => 1)) Q) cid ρ' ∧ Fr (WR v) (BS d) ρ ρ') ρ := by
  have hle := (rowsAt_offs hC.rows hy).2.2.2
  have hw := hC.word
  refine forLoop_wp_const (rowN E y).length (fun j ρ' =>
      QAt v d u (((rowN E y).take j).foldl (visit (fun _ => 1)) Q) cid ρ' ∧
        Fr (WR v) (BS d) ρ ρ') 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [entry, Stmt.Assigns]) (by simp [entry, Stmt.Assigns])
    (by simp [entry, Stmt.Assigns]) h09 hC.one (by omega)
    (fun j ρ' x h => ?_) (fun j ρ' x h => ?_) ⟨by simpa using hq, Fr.refl ρ⟩
    (fun j ρ' hj ⟨hq', hf⟩ hi _ _ => ?_) (fun c ρ' hc ⟨hq', hf⟩ _ _ _ _ => ?_)
  · exact ⟨h.1.of_eq (by simp) (by simp) (by simp) (by simp),
      h.2.trans (Fr.setVar _ (by simp [WR]) _)⟩
  · exact ⟨h.1.of_eq (by simp) (by simp) (by simp) (by simp),
      h.2.trans (Fr.setVar _ (by simp [WR]) _)⟩
  · have hC' := hC.of_fr hf (by simp [WR]) (by simp [WR]) (by simp [BS]) (by simp [BS])
    have hsub : Q <+: ((rowN E y).take j).foldl (visit (fun _ => 1)) Q :=
      prefix_foldl_visit _ _ Q
    refine (entry_wp hC' hy hj (by rw [hf.var _ (by simp [WR]), h07]) hi hq'
      (fun z hz => ?_)).mono fun c ρ'' ⟨hc, hq'', hf'⟩ => ⟨hc, ?_, hf.trans hf'⟩
    · rw [hf.var _ (by simp [WR])]
      exact hck z fun h => hz (hsub.subset h)
    · rw [foldl_visit_take_succ _ hj]
      exact hq''
  · rw [List.take_length] at hq'
    exact ⟨by omega, hq', hf⟩

end GraphLinear.PhasesMachine.CompSearch
