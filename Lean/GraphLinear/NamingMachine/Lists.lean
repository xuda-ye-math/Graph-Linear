import GraphLinear.Naming.Work
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.Arrays

/-!
# The naming by sides on lists: sides, cells, prefixes and names

anchors def::sides and Algorithm batches, in the form the machine stores them: the side of every
vertex (`sideTab`), the vertices of side `0` then of side `1` (`sideOrder`), ordered cells as
lists of vertices (`CellsL`) with their concatenation (`cellVals`) and offsets (`cellOffs`), the
rankings by a key (`keyCellsL`), the shortest prefix by a size rule (`reachL`), the prefix of the
batches (`prefixL`, with the number `cutL` of cells it scans) and the names (`namesL`). Each list
form is linked to the set form of `Naming`: `reachL_toCells`, `eligibleL_toCells`,
`prefixL_toCells`, `eligibleL_take_cutL`, `names_toCells`.
-/

namespace GraphLinear.NamingMachine

open Finset Structured Routines GraphLinear.Refine
open Naming (sideOf sideSet prefixCells ParamOK)
open scoped Classical

variable {n : ℕ}

/-! ### The sides -/

/-- The side `sideOf X` of every vertex, as a table. -/
noncomputable def sideTab (X : Graph n) : List ℕ :=
  tab n fun i => if h : i < n then sideOf X ⟨i, h⟩ else 0

/-- The vertices of side `i`, increasing. -/
noncomputable def sideList (X : Graph n) (i : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun x => sideOf X x = i

/-- The vertices of side `0`, then those of side `1`. -/
noncomputable def sideOrder (X : Graph n) : List ℕ := (sideList X 0 ++ sideList X 1).map Fin.val

theorem sideOf_lt_two (X : Graph n) (x : Fin n) : sideOf X x < 2 := Nat.mod_lt _ (by norm_num)

theorem nodup_sideList (X : Graph n) (i : ℕ) : (sideList X i).Nodup :=
  (List.nodup_finRange n).filter _

theorem toFinset_sideList (X : Graph n) (i : ℕ) : (sideList X i).toFinset = sideSet X i := by
  ext x
  simp [sideList, Naming.sideSet]

theorem length_sideList (X : Graph n) (i : ℕ) : (sideList X i).length = #(sideSet X i) := by
  rw [← toFinset_sideList, List.toFinset_card_of_nodup (nodup_sideList X i)]

/-! ### Rows and counts -/

/-- The number of entries of the row of `x` that satisfy `p`. -/
def rowCount (R : ℕ → List ℕ) (p : ℕ → Bool) (x : ℕ) : ℕ := ((R x).filter p).length

/-- The test "the value is a vertex of `Y`". -/
def inSet (Y : Finset (Fin n)) (y : ℕ) : Bool := decide (∃ h : y < n, (⟨y, h⟩ : Fin n) ∈ Y)

/-! ### Cells as lists -/

/-- An ordered list of cells given as lists of vertices. -/
abbrev CellsL (n : ℕ) := List (List (Fin n))

/-- The cells as sets. -/
def toCells (ls : CellsL n) : Naming.Cells n := ls.map List.toFinset

/-- The cells concatenated, as numbers. -/
def cellVals (ls : CellsL n) : List ℕ := ls.flatten.map Fin.val

/-- The offsets of the cells. -/
def cellOffs (ls : CellsL n) (i : ℕ) : ℕ := offs (ls.map fun l => l.map Fin.val) i

/-- No vertex occurs twice. -/
def WF (ls : CellsL n) : Prop := ls.flatten.Nodup

theorem WF.nodup {ls : CellsL n} (h : WF ls) {l : List (Fin n)} (hl : l ∈ ls) : l.Nodup :=
  (List.nodup_flatten.1 h).1 l hl

theorem size_toCells' {ls : CellsL n} (h : ∀ l ∈ ls, l.Nodup) :
    Naming.size (toCells ls) = ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : l.Nodup := h l List.mem_cons_self
    have ih' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [toCells, List.map_cons, Naming.size_cons, List.flatten_cons, List.length_append]
    rw [List.toFinset_card_of_nodup hl, ← ih']
    rfl

theorem size_toCells {ls : CellsL n} (h : WF ls) :
    Naming.size (toCells ls) = ls.flatten.length :=
  size_toCells' fun _ hl => h.nodup hl

theorem length_toCells (ls : CellsL n) : (toCells ls).length = ls.length := by simp [toCells]

/-- The classes of `key` on a list, in increasing order of the key, each in the order of the
list, empty classes dropped. -/
def keyCellsL (key : Fin n → ℕ) (K : ℕ) (l : List (Fin n)) : CellsL n :=
  ((List.range K).map fun k => l.filter fun x => key x = k).filter (· ≠ [])

/-- The shortest prefix of whole cells by a size rule, on lists (`Naming.reach`). -/
def reachL (N m : ℕ) : CellsL n → ℕ → CellsL n
  | [], _ => []
  | C :: Cs, acc => if N ≤ m * acc then [] else C :: reachL N m Cs (acc + C.length)

theorem reachL_toCells (N m : ℕ) {ls : CellsL n} (h : ∀ l ∈ ls, l.Nodup) (acc : ℕ) :
    toCells (reachL N m ls acc) = Naming.reach N m (toCells ls) acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons C Cs ih =>
    have hC : C.Nodup := h C List.mem_cons_self
    have hCs : ∀ l ∈ Cs, l.Nodup := fun l hl => h l (List.mem_cons_of_mem _ hl)
    simp only [toCells, List.map_cons, reachL, Naming.reach, List.toFinset_card_of_nodup hC]
    split_ifs
    · rfl
    · simp only [List.map_cons, List.cons.injEq, true_and]
      exact ih hCs _

/-! ### The prefix -/

/-- The eligible cells, on lists. -/
def eligibleL (N r : ℕ) (ls : CellsL n) : CellsL n := ls.filter fun C => 2 ^ r * C.length ≤ N

/-- `Prefix(Q, h, r)` on lists. -/
def prefixL (N h r : ℕ) (ls : CellsL n) : Option (CellsL n) :=
  if ParamOK N h r ∧ N ≤ 2 ^ h * (eligibleL N r ls).flatten.length then
    some (reachL N (2 ^ h) (eligibleL N r ls) 0)
  else none

/-- The number of current cells scanned by the prefix: the batch consists of the eligible cells
among the first `cutL` cells (`eligibleL_take_cutL`). -/
def cutL (N m r : ℕ) : CellsL n → ℕ → ℕ
  | [], _ => 0
  | C :: Cs, acc =>
    if 2 ^ r * C.length ≤ N then (if N ≤ m * acc then 0 else cutL N m r Cs (acc + C.length) + 1)
    else cutL N m r Cs acc + 1

theorem eligibleL_take_cutL (N m r : ℕ) (ls : CellsL n) (acc : ℕ) :
    eligibleL N r (ls.take (cutL N m r ls acc)) = reachL N m (eligibleL N r ls) acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons C Cs ih =>
    unfold cutL
    by_cases h1 : 2 ^ r * C.length ≤ N
    · by_cases h2 : N ≤ m * acc
      · simp [h1, h2, eligibleL, reachL]
      · simp only [h1, h2, ↓reduceIte, List.take_succ_cons]
        simp only [eligibleL, List.filter_cons, h1, decide_true, ↓reduceIte, reachL, h2] at ih ⊢
        rw [ih]
    · simp only [h1, ↓reduceIte, List.take_succ_cons]
      simp only [eligibleL, List.filter_cons, h1, decide_false] at ih ⊢
      exact ih acc

theorem cutL_le (N m r : ℕ) (ls : CellsL n) (acc : ℕ) : cutL N m r ls acc ≤ ls.length := by
  induction ls generalizing acc with
  | nil => simp [cutL]
  | cons C Cs ih =>
    unfold cutL
    have := ih acc
    have := ih (acc + C.length)
    split_ifs <;> simp <;> omega

theorem eligibleL_toCells (N r : ℕ) {ls : CellsL n} (h : ∀ l ∈ ls, l.Nodup) :
    toCells (eligibleL N r ls) = Naming.eligible N r (toCells ls) := by
  induction ls with
  | nil => rfl
  | cons C Cs ih =>
    have hC : C.Nodup := h C List.mem_cons_self
    have ih' := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    rw [show toCells (C :: Cs) = C.toFinset :: toCells Cs from rfl, Naming.eligible_cons, ← ih',
      List.toFinset_card_of_nodup hC]
    by_cases h1 : 2 ^ r * C.length ≤ N
    · simp [eligibleL, h1, toCells]
    · simp [eligibleL, h1, toCells]

theorem prefixL_toCells (N h r : ℕ) {ls : CellsL n} (hw : WF ls) :
    (prefixL N h r ls).map toCells = prefixCells N h r (toCells ls) := by
  have hnd : ∀ l ∈ ls, l.Nodup := fun l hl => hw.nodup hl
  have hnd' : ∀ l ∈ eligibleL N r ls, l.Nodup := fun l hl => hnd l (List.mem_filter.1 hl).1
  have hsup : Naming.supply N r (toCells ls) = (eligibleL N r ls).flatten.length := by
    rw [Naming.supply, ← eligibleL_toCells N r hnd, size_toCells' hnd']
  unfold prefixL prefixCells
  rw [hsup, ← eligibleL_toCells N r hnd, ← reachL_toCells _ _ hnd']
  split_ifs <;> rfl

/-! ### The names -/

/-- The singleton cells in order, on lists (`Naming.names`). -/
def namesL (ls : CellsL n) : List (Fin n) := ls.flatMap fun l => if l.length = 1 then l else []

theorem names_toCells {ls : CellsL n} (h : ∀ l ∈ ls, l.Nodup) :
    Naming.names (toCells ls) = namesL ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : l.Nodup := h l List.mem_cons_self
    have ih' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [toCells, List.map_cons, Naming.names, List.flatMap_cons, namesL] at ih' ⊢
    rw [ih', List.toFinset_card_of_nodup hl]
    congr 1
    split_ifs with h1
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
      simp
    · rfl

end GraphLinear.NamingMachine
