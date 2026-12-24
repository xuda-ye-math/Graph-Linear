import GraphLinear.NamingMachine.ScanLists
import GraphLinear.NamingMachine.PassBasics
import GraphLinear.Structured.ForLoop

/-!
# The scan of the rows of the batch on the word RAM: one entry

Algorithm batches, `Send(S)`: the code of the scan (`scanPairsImpl`) and its state `SAt` after
the incidences `E`: `np = |E|`, the receivers `RV = firstOcc E₁` and their number `nr`, the
local indices `PL` and the cell indices `PC` of the incidences, and `seen[y]` the local index
plus one of every receiver (`0` elsewhere). One entry `y` of a row (`entry_wp`): if `y` is
unused, the incidence `(y, i)` is emitted, `y` becoming a new receiver unless it was reached
before; at most `14` operations.
-/

namespace GraphLinear.NamingMachine

open Finset Structured Routines GraphLinear.Refine
open scoped Classical

/-- A new receiver `y` (in `v + 58`): `seen[y] := nr + 1`, `RV[nr] := y`, `nr += 1`. -/
def spNew (t v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 59) (v + 41) (t + 4)) <| .seq (.store (d + 24) (v + 58) (v + 59)) <|
  .seq (.store (d + 32) (v + 41) (v + 58)) (.alu .add (v + 41) (v + 41) (t + 4))

/-- An unused entry `y` (in `v + 58`): a new receiver if `seen[y] = 0`; then
`PL[np] := seen[y] - 1`, `PC[np] := i` (`i` in `v + 46`) and `np += 1`. -/
def spUsed (t v d : ℕ) : Stmt :=
  .seq (.load (v + 59) (d + 24) (v + 58)) <| .seq (.ite (v + 59) .skip (spNew t v d)) <|
  .seq (.alu .sub (v + 59) (v + 59) (t + 4)) <| .seq (.store (d + 30) (v + 42) (v + 59)) <|
  .seq (.store (d + 31) (v + 42) (v + 46)) (.alu .add (v + 42) (v + 42) (t + 4))

/-- The entry `r` (in `v + 56`) of the row of the sender whose row starts at `v + 54`: the
entry `y`, and the incidence if `um[y] = 1`. -/
def spEntry (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 58) (v + 54) (v + 56)) <| .seq (.load (v + 58) (a + 2) (v + 58)) <|
  .seq (.load (v + 59) (d + 23) (v + 58)) (.ite (v + 59) (spUsed t v d) .skip)

/-- The sender `k` (in `v + 51`) of the cell starting at `v + 47`: `x := QV[s + k]`, its row
`off[x], …, off[x + 1] - 1` entry by entry. -/
def spSender (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 53) (v + 47) (v + 51)) <| .seq (.load (v + 53) (d + 25) (v + 53)) <|
  .seq (.load (v + 54) (a + 3) (v + 53)) <| .seq (.alu .add (v + 55) (v + 53) (t + 4)) <|
  .seq (.load (v + 55) (a + 3) (v + 55)) <| .seq (.alu .sub (v + 55) (v + 55) (v + 54)) <|
    forLoop (v + 56) (v + 55) (v + 57) (t + 4) (spEntry t a v d)

/-- The current cell `j` (in `v + 44`): its start and length from `QO`; if it is eligible
(`|C| ≤ N / 2^r`, `N` in `v + 20`, `2^r` in `v + 38`) its senders, and the batch index `i`
(in `v + 46`) moves on. -/
def spCell (t a v d : ℕ) : Stmt :=
  .seq (.load (v + 47) (d + 26) (v + 44)) <| .seq (.alu .add (v + 48) (v + 44) (t + 4)) <|
  .seq (.load (v + 48) (d + 26) (v + 48)) <| .seq (.alu .sub (v + 49) (v + 48) (v + 47)) <|
  .seq (.alu .div (v + 50) (v + 20) (v + 38)) <| .seq (.alu .lt (v + 50) (v + 50) (v + 49)) <|
  .ite (v + 50) .skip
    (.seq (forLoop (v + 51) (v + 49) (v + 52) (t + 4) (spSender t a v d))
      (.alu .add (v + 46) (v + 46) (t + 4)))

/-- **The scan of the rows of the batch**: `nr := 0`, `np := 0`, `i := 0`; the current cells
`j < jcut` (`jcut` in `v + 35`); `v + 43 := nr + 1`. -/
def scanPairsImpl (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 41) 0) <| .seq (.const (v + 42) 0) <| .seq (.const (v + 46) 0) <|
  .seq (forLoop (v + 44) (v + 35) (v + 45) (t + 4) (spCell t a v d)) <|
    .alu .add (v + 43) (v + 41) (t + 4)

namespace ScanPairs

open PassBasics ScanLists

variable {w n : ℕ}

/-- The receivers of the incidences `E`. -/
abbrev rcv (E : List (ℕ × ℕ)) : List ℕ := firstOcc (E.map Prod.fst)

/-- The state of the scan after the incidences `E`. -/
structure SAt (v d n : ℕ) (σ : HState) (E : List (ℕ × ℕ)) (ρ : HState) : Prop where
  arr : ∀ B, B ≠ d + 24 → B ≠ d + 30 → B ≠ d + 31 → B ≠ d + 32 → ρ.arr B = σ.arr B
  np : ρ.var (v + 42) = E.length
  nr : ρ.var (v + 41) = (rcv E).length
  pl : (ρ.arr (d + 30)).take E.length = E.map fun p => (rcv E).idxOf p.1
  pc : (ρ.arr (d + 31)).take E.length = E.map Prod.snd
  rv : (ρ.arr (d + 32)).take (rcv E).length = rcv E
  seen : ∀ y < n, (ρ.arr (d + 24))[y]? =
    some (if y ∈ E.map Prod.fst then (rcv E).idxOf y + 1 else 0)
  len : ∀ B, (ρ.arr B).length = (σ.arr B).length
  keep : ∀ y, y < v + 41 ∨ v + 60 ≤ y → ρ.var y = σ.var y

theorem SAt.setVar {v d : ℕ} {σ ρ : HState} {E : List (ℕ × ℕ)} (h : SAt v d n σ E ρ) {x : ℕ}
    (h1 : v + 42 < x) (h2 : x < v + 60) (y : ℕ) : SAt v d n σ E (ρ.setVar x y) :=
  ⟨h.arr, by simp [show v + 42 ≠ x by omega, h.np], by simp [show v + 41 ≠ x by omega, h.nr],
    h.pl, h.pc, h.rv, h.seen, h.len, fun z hz => by simp [show z ≠ x by omega, h.keep z hz]⟩

theorem idxOf_append_singleton_self {l : List ℕ} {y : ℕ} (hy : y ∉ l) :
    (l ++ [y]).idxOf y = l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz : z ≠ y := fun h => hy (h ▸ List.mem_cons_self)
    rw [List.cons_append, List.idxOf_cons_ne _ hz, ih fun h => hy (List.mem_cons_of_mem _ h)]
    simp

/-- The value of `um` at an entry. -/
theorem um_get {Y : Finset (Fin n)} {y : ℕ} (hy : y < n) :
    (List.ofFn fun z : Fin n => if z ∈ Y then 1 else 0)[y]?.getD 0 =
      if inSet Y y then 1 else 0 := by
  rw [List.getElem?_ofFn]
  simp [inSet, hy]

theorem rcv_append (E : List (ℕ × ℕ)) (y i : ℕ) :
    rcv (E ++ [(y, i)]) = if y ∈ E.map Prod.fst then rcv E else rcv E ++ [y] := by
  simp only [rcv, List.map_append, List.map_cons, List.map_nil]
  exact firstOcc_append_singleton _ _

theorem mem_rcv {E : List (ℕ × ℕ)} {y : ℕ} : y ∈ rcv E ↔ y ∈ E.map Prod.fst :=
  mem_firstOcc _ _

theorem length_rcv_le (E : List (ℕ × ℕ)) : (rcv E).length ≤ E.length := by
  have := length_firstOcc_le (E.map Prod.fst)
  simpa using this

/-- The variables that the code of an entry does not assign. -/
def Kept (v : ℕ) (ρ ρ' : HState) : Prop :=
  ∀ z, z ≠ v + 41 → z ≠ v + 42 → z ≠ v + 58 → z ≠ v + 59 → ρ'.var z = ρ.var z

/-- An entry that was reached before. -/
theorem used_old_wp {t v d D y i : ℕ} {σ ρ : HState} {E : List (ℕ × ℕ)}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hS : SAt v d n σ E ρ) (h58 : ρ.var (v + 58) = y)
    (h46 : ρ.var (v + 46) = i) (hone : ρ.var (t + 4) = 1) (hy : y < n)
    (hm : y ∈ E.map Prod.fst) (hl24 : (σ.arr (d + 24)).length = n)
    (hl30 : (σ.arr (d + 30)).length = D) (hl31 : (σ.arr (d + 31)).length = D)
    (hED : E.length < D) (hw : D + 1 < 2 ^ w) :
    WP w (spUsed t v d) (fun c ρ' => c ≤ 10 ∧ SAt v d n σ (E ++ [(y, i)]) ρ' ∧
      Kept v ρ ρ') ρ := by
  have hsy : (ρ.arr (d + 24))[y]?.getD 0 = (rcv E).idxOf y + 1 := by
    rw [hS.seen y hy]; simp [hm]
  have hr := rcv_append E y i
  simp only [hm, ↓reduceIte] at hr
  have l24 : y < (ρ.arr (d + 24)).length := by rw [hS.len]; omega
  have l30 : E.length < (ρ.arr (d + 30)).length := by rw [hS.len]; omega
  have l31 : E.length < (ρ.arr (d + 31)).length := by rw [hS.len]; omega
  have e1 : t ≠ v + 55 := by omega
  wp_simp [spUsed, h58, hsy, hone, hS.np, h46, l24, l30, l31, e1]
  have hix : (rcv E).idxOf y < (rcv E).length := List.idxOf_lt_length_of_mem (mem_rcv.2 hm)
  have hrl := length_rcv_le E
  simp only [Nat.add_sub_cancel]
  refine ⟨by omega, by omega, by omega, ⟨fun B h24 h30 h31 h32 => ?_, by simp, ?_, ?_, ?_, ?_,
    ?_, fun B => ?_, fun z hz => ?_⟩, fun z h1 h2 h3 h4 => ?_⟩
  · simp [h30, h31, hS.arr B h24 h30 h31 h32]
  · simp [hr, hS.nr]
  · simp only [HState.setVar_arr, HState.setArr_arr, show d + 30 ≠ d + 31 by omega, ↓reduceIte]
    rw [hr, List.length_append, List.length_singleton, take_set_self l30, hS.pl]
    simp
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
    rw [List.length_append, List.length_singleton, take_set_self l31, hS.pc]
    simp
  · simp only [HState.setVar_arr, HState.setArr_arr, show d + 32 ≠ d + 31 by omega,
      show d + 32 ≠ d + 30 by omega, ↓reduceIte]
    rw [hr]
    exact hS.rv
  · intro y' hy'
    simp only [HState.setVar_arr, HState.setArr_arr, show d + 24 ≠ d + 31 by omega,
      show d + 24 ≠ d + 30 by omega, ↓reduceIte]
    rw [hS.seen y' hy', hr]
    by_cases hyy : y' = y
    · subst hyy
      simp [hm]
    · simp [hyy]
  · simp only [HState.setVar_arr, HState.setArr_arr]
    split_ifs with h1 h2
    · subst h1; simp [hS.len]
    · subst h2; simp [hS.len]
    · exact hS.len B
  · simp [show z ≠ v + 42 by omega, show z ≠ v + 59 by omega, hS.keep z hz]
  · simp [h2, h4]

/-- An entry reached for the first time: a new receiver. -/
theorem used_new_wp {t v d D y i : ℕ} {σ ρ : HState} {E : List (ℕ × ℕ)}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hS : SAt v d n σ E ρ) (h58 : ρ.var (v + 58) = y)
    (h46 : ρ.var (v + 46) = i) (hone : ρ.var (t + 4) = 1) (hy : y < n)
    (hm : y ∉ E.map Prod.fst) (hl24 : (σ.arr (d + 24)).length = n)
    (hl30 : (σ.arr (d + 30)).length = D) (hl31 : (σ.arr (d + 31)).length = D)
    (hl32 : (σ.arr (d + 32)).length = D) (hED : E.length < D) (hw : D + 1 < 2 ^ w) :
    WP w (spUsed t v d) (fun c ρ' => c ≤ 10 ∧ SAt v d n σ (E ++ [(y, i)]) ρ' ∧
      Kept v ρ ρ') ρ := by
  have hsy : (ρ.arr (d + 24))[y]?.getD 0 = 0 := by
    rw [hS.seen y hy]; simp [hm]
  have hr := rcv_append E y i
  simp only [hm, ↓reduceIte] at hr
  have hrl := length_rcv_le E
  have hmr : y ∉ rcv E := fun h => hm (mem_rcv.1 h)
  have l24 : y < (ρ.arr (d + 24)).length := by rw [hS.len]; omega
  have l30 : E.length < (ρ.arr (d + 30)).length := by rw [hS.len]; omega
  have l31 : E.length < (ρ.arr (d + 31)).length := by rw [hS.len]; omega
  have l32 : (rcv E).length < (ρ.arr (d + 32)).length := by rw [hS.len]; omega
  have e1 : t ≠ v + 55 := by omega
  have e2 : t ≠ v + 37 := by omega
  wp_simp [spUsed, spNew, h58, hsy, hone, hS.np, hS.nr, h46, l24, l30, l31, l32, e1, e2]
  simp only [Nat.add_sub_cancel]
  refine ⟨by omega, by omega, by omega, by omega, le_rfl, ⟨fun B h24 h30 h31 h32 => ?_,
    by simp, ?_, ?_, ?_, ?_, ?_, fun B => ?_, fun z hz => ?_⟩, fun z h1 h2 h3 h4 => ?_⟩
  · simp [h24, h30, h31, h32, hS.arr B h24 h30 h31 h32]
  · simp [hr]
  · simp only [HState.setVar_arr, HState.setArr_arr, show d + 30 ≠ d + 31 by omega, ↓reduceIte]
    rw [hr, List.length_append, List.length_singleton, take_set_self l30, hS.pl]
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 1
    · exact List.map_congr_left fun p hp =>
        (List.idxOf_append_of_mem (mem_rcv.2 (List.mem_map_of_mem hp))).symm
    · rw [idxOf_append_singleton_self hmr]
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
    rw [List.length_append, List.length_singleton, take_set_self l31, hS.pc]
    simp
  · simp only [HState.setVar_arr, HState.setArr_arr, show d + 32 ≠ d + 31 by omega,
      show d + 32 ≠ d + 30 by omega, ↓reduceIte]
    rw [hr, List.length_append, List.length_singleton, take_set_self l32, hS.rv]
  · intro y' hy'
    simp only [HState.setVar_arr, HState.setArr_arr, show d + 24 ≠ d + 31 by omega,
      show d + 24 ≠ d + 30 by omega, show d + 24 ≠ d + 32 by omega, ↓reduceIte]
    rw [List.getElem?_set, hr]
    by_cases hyy : y = y'
    · subst hyy
      simp [l24, idxOf_append_singleton_self hmr]
    · simp only [hyy, ↓reduceIte]
      rw [hS.seen y' hy']
      by_cases hm' : y' ∈ E.map Prod.fst
      · simp [hm', List.idxOf_append_of_mem (mem_rcv.2 hm')]
      · simp [hm', Ne.symm hyy]
  · simp only [HState.setVar_arr, HState.setArr_arr]
    split_ifs with h1 h2 h3 h4
    · subst h1; simp [hS.len]
    · subst h2; simp [hS.len]
    · subst h3; simp [hS.len]
    · subst h4; simp [hS.len]
    · exact hS.len B
  · simp [show z ≠ v + 42 by omega, show z ≠ v + 59 by omega, show z ≠ v + 41 by omega,
      hS.keep z hz]
  · simp [h1, h2, h4]

theorem Kept.trans {v : ℕ} {ρ ρ₁ ρ₂ : HState} (h₁ : Kept v ρ ρ₁) (h₂ : Kept v ρ₁ ρ₂) :
    Kept v ρ ρ₂ := fun z a b c e => (h₂ z a b c e).trans (h₁ z a b c e)

/-- **One entry of a row**: the entry `y = R x [r]`; if it is unused the incidence `(y, i)` is
emitted. -/
theorem entry_wp {t a v d D x r i : ℕ} {es : List (Fin n × Fin n)} {Y : Finset (Fin n)}
    {σ ρ : HState} {E : List (ℕ × ℕ)} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hrows : Pilot.HasRows t a n (Incidence.vals es) σ)
    (hum : σ.arr (d + 23) = List.ofFn fun z : Fin n => if z ∈ Y then 1 else 0)
    (hl24 : (σ.arr (d + 24)).length = n) (hl30 : (σ.arr (d + 30)).length = D)
    (hl31 : (σ.arr (d + 31)).length = D) (hl32 : (σ.arr (d + 32)).length = D)
    (hw : D + 1 < 2 ^ w) (hwe : 2 * es.length < 2 ^ w)
    (hS : SAt v d n σ E ρ) (hx : x < n) (hr : r < (rowsOf es x).length)
    (h54 : ρ.var (v + 54) = Incidence.off (Incidence.half (Incidence.vals es)) x)
    (h56 : ρ.var (v + 56) = r) (h46 : ρ.var (v + 46) = i) (hone : ρ.var (t + 4) = 1)
    (hED : E.length < D) :
    WP w (spEntry t a v d) (fun c ρ' => c ≤ 14 ∧
      SAt v d n σ (E ++ if inSet Y ((rowsOf es x).getD r 0) then
        [((rowsOf es x).getD r 0, i)] else []) ρ' ∧ Kept v ρ ρ') ρ := by
  obtain ⟨-, hl2, hrow⟩ := hrows.placed
  set H := Incidence.half (Incidence.vals es) with hH
  set y := (rowsOf es x).getD r 0 with hy_def
  have hr' : r < Incidence.deg H x := hr
  have hyr : (ρ.arr (a + 2))[Incidence.off H x + r]?.getD 0 = y := by
    rw [hS.arr _ (by omega) (by omega) (by omega) (by omega), hrow x hx r hr']
    rfl
  have hle : Incidence.off H (x + 1) ≤ 2 * es.length := off_succ_le hx
  have hos := Incidence.off_succ H x
  have hHl : H.length = 2 * es.length := length_half
  have hlt2 : Incidence.off H x + r < (ρ.arr (a + 2)).length := by
    rw [hS.arr _ (by omega) (by omega) (by omega) (by omega), hl2, hHl]
    omega
  have hyn : y < n := lt_of_mem_rowsOf (es := es) (x := x)
    (by rw [hy_def, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _)
  have hu : (ρ.arr (d + 23))[y]?.getD 0 = if inSet Y y then 1 else 0 := by
    rw [hS.arr _ (by omega) (by omega) (by omega) (by omega), hum]
    exact um_get hyn
  have l23 : y < (ρ.arr (d + 23)).length := by
    rw [hS.arr _ (by omega) (by omega) (by omega) (by omega), hum]
    simpa using hyn
  wp_simp [spEntry, h54, h56, hyr, hlt2, hu, l23]
  have hS₃ := ((hS.setVar (x := v + 58) (by omega) (by omega) (Incidence.off H x + r)).setVar
    (x := v + 58) (by omega) (by omega) y).setVar (x := v + 59) (by omega) (by omega)
    (if inSet Y y then 1 else 0)
  have hK₃ : Kept v ρ (((ρ.setVar (v + 58) (Incidence.off H x + r)).setVar (v + 58) y).setVar
      (v + 59) (if inSet Y y then 1 else 0)) := fun z _ _ h3 h4 => by simp [h3, h4]
  refine ⟨by omega, ?_⟩
  by_cases hU : inSet Y y = true
  · simp only [hU, ↓reduceIte, one_ne_zero] at hS₃ hK₃ ⊢
    have h58 : (((ρ.setVar (v + 58) (Incidence.off H x + r)).setVar (v + 58) y).setVar
        (v + 59) 1).var (v + 58) = y := by simp
    have h46' : (((ρ.setVar (v + 58) (Incidence.off H x + r)).setVar (v + 58) y).setVar
        (v + 59) 1).var (v + 46) = i := by simp [h46]
    have hone' : (((ρ.setVar (v + 58) (Incidence.off H x + r)).setVar (v + 58) y).setVar
        (v + 59) 1).var (t + 4) = 1 := by
      simp [show t ≠ v + 54 by omega, show t ≠ v + 55 by omega, hone]
    by_cases hm : y ∈ E.map Prod.fst
    · exact (used_old_wp ht hS₃ h58 h46' hone' hyn hm hl24 hl30 hl31 hED hw).mono
        fun c ρ' ⟨hc, hS', hK⟩ => ⟨by omega, hS', hK₃.trans hK⟩
    · exact (used_new_wp ht hS₃ h58 h46' hone' hyn hm hl24 hl30 hl31 hl32 hED hw).mono
        fun c ρ' ⟨hc, hS', hK⟩ => ⟨by omega, hS', hK₃.trans hK⟩
  · simp only [hU, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hS₃ hK₃ ⊢
    exact ⟨by omega, hS₃, hK₃⟩

end ScanPairs

end GraphLinear.NamingMachine
