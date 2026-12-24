import GraphLinear.NamingMachine.SideClass
import GraphLinear.NamingMachine.SideSplit
import GraphLinear.NamingMachine.SendLists

/-!
# The machine values of the preparation of a side and def::sides

anchors def::sides. The counts of the machine passes are the counts of def::sides: the count on
the own side is the degree inside the side (`sideCnt_eq`), the count of the marked entries is the
number of neighbours in the marked set (`markCnt_eq`), the length of a row is the degree
(`deg_row_eq`). The functions of the pass over the classes (`SideClass`) on the classes of a key
on a list are the prefix reaching `N / 32` vertices (`headK_eq`, `flatten_reachL_eq_take`), the
classes after it (`selK_map_cls`) and the cell test (`badK_eq_zero_iff`).
-/

namespace GraphLinear.NamingMachine.SideBridge

open Finset Structured Routines GraphLinear.Refine SideLists SideClass SideRows SideSplit
open Naming (sideOf sideSet r₀)
open scoped Classical

variable {n : ℕ}

/-- The rows of an edge list. -/
abbrev rowsH {n : ℕ} (es : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  Incidence.half (Incidence.vals es)

theorem lt_of_mem_row {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    {x y : ℕ} (hx : x < n) (hy : y ∈ Incidence.row (rowsH es) x) : y < n :=
  ((Incidence.mem_row_half_iff_adj hes ⟨x, hx⟩ y).1 hy).1

/-- A count of the entries of a row by a test that agrees with membership in `Y` on the
vertices is the number of neighbours in `Y`. -/
theorem filter_row_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (Y : Finset (Fin n)) (x : Fin n) (p : ℕ → Bool)
    (hp : ∀ y (h : y < n), p y = decide ((⟨y, h⟩ : Fin n) ∈ Y)) :
    ((Incidence.row (rowsH es) x).filter p).length = nbrCount X Y x := by
  rw [← rowCount_eq hes Y x, rowCount]
  congr 1
  refine List.filter_congr fun y hy => ?_
  have hyn := lt_of_mem_row hes x.isLt hy
  rw [hp y hyn]
  simp [inSet, hyn]

/-- The length of a row is the degree. -/
theorem deg_row_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (x : Fin n) : Incidence.deg (rowsH es) x = deg X x := by
  have h := filter_row_eq hes univ x (fun _ => true) (fun y h => by simp)
  rw [List.filter_true] at h
  rw [Incidence.deg, h, nbrCount, deg, nbrs]

/-- The count on the own side is the degree inside the side. -/
theorem sideCnt_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (x : Fin n) : sideCnt (rowsH es) (sideTab X) x = nbrCount X (sideSet X (sideOf X x)) x := by
  rw [sideCnt, markCnt]
  refine filter_row_eq hes _ x _ fun y h => ?_
  have e1 : (sideTab X)[y]?.getD 0 = sideOf X ⟨y, h⟩ := by
    rw [← List.getD_eq_getElem?_getD]; exact sideTab_getD X h
  have e2 : (sideTab X)[x.val]?.getD 0 = sideOf X x := by
    rw [← List.getD_eq_getElem?_getD]; exact sideTab_getD X x.isLt
  rw [e1, e2]
  simp [Naming.sideSet]

/-- The marks of a list of vertices. -/
def marksOf (n : ℕ) (l : List (Fin n)) : List ℕ :=
  tab n fun y => if y ∈ l.map Fin.val then 1 else 0

theorem mem_map_val_iff (l : List (Fin n)) {y : ℕ} (h : y < n) :
    y ∈ l.map Fin.val ↔ (⟨y, h⟩ : Fin n) ∈ l := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hx
  · intro hy
    exact List.mem_map.2 ⟨_, hy, rfl⟩

theorem marksOf_eq_ofFn (l : List (Fin n)) :
    marksOf n l = List.ofFn fun x : Fin n => if x ∈ l.toFinset then 1 else 0 := by
  refine List.ext_getElem (by simp [marksOf]) fun y h₁ h₂ => ?_
  simp only [marksOf, length_tab] at h₁
  rw [List.getElem_ofFn]
  simp only [marksOf, tab, List.getElem_map, List.getElem_range, List.mem_toFinset,
    mem_map_val_iff l h₁]

/-- The count of the entries marked `1` is the number of neighbours in the marked set. -/
theorem markCnt_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : Input.IsEdgeList X es)
    (l : List (Fin n)) (x : Fin n) :
    markCnt (rowsH es) (marksOf n l) 1 x = nbrCount X l.toFinset x := by
  rw [markCnt]
  refine filter_row_eq hes _ x _ fun y h => ?_
  rw [marksOf, getD_tab _ h]
  by_cases hy : (⟨y, h⟩ : Fin n) ∈ l
  · simp [(mem_map_val_iff l h).2 hy, hy]
  · simp [mt (mem_map_val_iff l h).1 hy, hy]

/-! ### The classes -/

variable {key : Fin n → ℕ} {l : List (Fin n)}

theorem cntOf_below (k : ℕ) : cntOf (below key l) k = (cls key l k).length := by
  rw [cntOf, below_succ]; omega

/-- The sum of the class sizes over the classes with a property. -/
theorem sum_cls_filter (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ((((List.range K).filter fun k => cls key l k ≠ [] ∧ P k).map (cls key l)).flatten).length =
      ((List.range K).map fun k => if P k then (cls key l k).length else 0).sum := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.flatten_append,
      List.length_append, ih, List.map_append, List.sum_append]
    congr 1
    by_cases hP : P K
    · by_cases hc : cls key l K = []
      · simp [hc, hP]
      · simp [hc, hP]
    · simp [hP]

/-- `headK` is the size of the shortest prefix reaching `N / 32` vertices. -/
theorem headK_eq (N K : ℕ) :
    headK (below key l) N K =
      ((reachL N 32 (keyCellsL key K l) 0).flatten).length := by
  have h := (reach_split (key := key) (l := l) N 32 K 0).1
  rw [below_zero] at h
  rw [keyCellsL_eq, List.range_eq_range', h, ← List.range_eq_range', sum_cls_filter, headK]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [cntOf_below]
  simp only [not_le]

/-- The vertices of the shortest prefix are the first ones of the sorted vertices. -/
theorem flatten_reachL_eq_take (N K : ℕ) :
    (reachL N 32 (keyCellsL key K l) 0).flatten =
      (keyCellsL key K l).flatten.take (headK (below key l) N K) := by
  obtain ⟨t, ht⟩ := reachL_prefix N 32 (keyCellsL key K l) 0
  have e : (keyCellsL key K l).flatten =
      (reachL N 32 (keyCellsL key K l) 0).flatten ++ t.flatten := by
    rw [← List.flatten_append, ht]
  rw [e, headK_eq, List.take_left]

/-- The classes after the shortest prefix are the selected classes. -/
theorem selK_map_cls (N K : ℕ) :
    (keyCellsL key K l).drop (reachL N 32 (keyCellsL key K l) 0).length =
      (selK (below key l) N K).map (cls key l) := by
  have h := (reach_split (key := key) (l := l) N 32 K 0).2
  rw [below_zero] at h
  rw [keyCellsL_eq, List.range_eq_range', h, ← List.range_eq_range', selK]
  congr 1
  refine List.filter_congr fun k _ => ?_
  simp only [cntOf_below, List.length_pos_iff]

/-- The cell test on the classes: no class is larger than `⌊N / 2^r₀⌋`. -/
theorem badK_eq_zero_iff {N K : ℕ} (hl : l.Nodup) (hK : ∀ x ∈ l, key x < K) :
    badK (below key l) (N / 2 ^ r₀) K = 0 ↔
      ∀ C ∈ Naming.keyCells key l.toFinset, 2 ^ r₀ * #C ≤ N := by
  rw [badK, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  have hp : 0 < 2 ^ r₀ := Nat.two_pow_pos _
  constructor
  · intro h C hC
    obtain ⟨x, hx, rfl⟩ := Naming.mem_keyCells.1 hC
    have hxl : x ∈ l := List.mem_toFinset.1 hx
    have h1 := h (key x) (List.mem_range.2 (hK x hxl))
    have e : (l.toFinset.filter fun y => key y = key x) = (cls key l (key x)).toFinset := by
      ext y; simp [cls]
    have hnd : (cls key l (key x)).Nodup := hl.filter _
    rw [e, List.toFinset_card_of_nodup hnd, mul_comm, ← Nat.le_div_iff_mul_le hp,
      ← cntOf_below]
    simpa using h1
  · intro h k hk
    simp only [decide_eq_true_eq, not_lt]
    rw [cntOf_below]
    by_cases hc : cls key l k = []
    · simp [hc]
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hc
      have hxk : key x = k := by simp [cls] at hx; exact hx.2
      have hxl : x ∈ l := by simp [cls] at hx; exact hx.1
      have h1 := h _ (Naming.mem_keyCells.2 ⟨x, List.mem_toFinset.2 hxl, rfl⟩)
      have e : (l.toFinset.filter fun y => key y = key x) = (cls key l k).toFinset := by
        ext y; simp [cls, hxk]
      have hnd : (cls key l k).Nodup := hl.filter _
      rw [e, List.toFinset_card_of_nodup hnd, mul_comm,
        ← Nat.le_div_iff_mul_le hp] at h1
      exact h1

end GraphLinear.NamingMachine.SideBridge
