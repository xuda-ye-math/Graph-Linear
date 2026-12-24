import GraphLinear.Routines.SortSpec
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.Arrays

/-!
# The new cells as lists

Algorithm batches, `Send(S)`, the last step: the receivers `RV` (distinct, `nr` of them) with
their ranks `RES` (below `nr`) are grouped into the classes `cls RV RES nr`, the class `c`
holding the receivers of rank `c` in the order of `RV`. The stable sort of the indices by the
rank lists the classes one after the other (`flatten_cls`); the class `c` has
`deg (keyed RES (range nr)) c` receivers (`length_cls`), so the vertices of the first `c` classes
are `off (keyed RES (range nr)) c` (`length_flatten_take_cls`). The offsets of a list of lists
extend under appending (`offs_append_le`, `offs_append_single`).
-/

namespace GraphLinear.NamingMachine.WriteCellsLists

open Structured Structured.Incidence Routines

/-- The classes of the receivers `RV` by their rank `RES`, ranks `0, …, nr - 1`. -/
def cls (RV RES : List ℕ) (nr : ℕ) : List (List ℕ) :=
  (List.range nr).map fun k => RV.filter fun y => RES.getD (RV.idxOf y) 0 = k

variable {RV RES : List ℕ} {nr : ℕ}

theorem idxOf_getD (hl : RV.length = nr) (hnd : RV.Nodup) {i : ℕ} (hi : i < nr) :
    RV.idxOf (RV.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hnd.idxOf_getElem i (by omega)

theorem map_getD_range (hl : RV.length = nr) :
    (List.range nr).map (fun i => RV.getD i 0) = RV := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

theorem filter_eq_map (hl : RV.length = nr) (hnd : RV.Nodup) (c : ℕ) :
    RV.filter (fun y => RES.getD (RV.idxOf y) 0 = c) =
      ((List.range nr).filter fun i => RES.getD i 0 = c).map fun i => RV.getD i 0 := by
  refine (congrArg (List.filter _) (map_getD_range hl).symm).trans ?_
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun i hi => ?_
  simp only [Function.comp_apply, idxOf_getD hl hnd (List.mem_range.1 hi)]

theorem getD_cls {c : ℕ} (hc : c < nr) :
    (cls RV RES nr).getD c [] = RV.filter fun y => RES.getD (RV.idxOf y) 0 = c := by
  rw [cls, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

theorem length_cls (hl : RV.length = nr) (hnd : RV.Nodup) {c : ℕ} (hc : c < nr) :
    ((cls RV RES nr).getD c []).length =
      deg (keyed (fun k => RES.getD k 0) (List.range nr)) c := by
  rw [getD_cls hc, filter_eq_map hl hnd, List.length_map, deg, row_keyed]

/-- **The sort by rank lists the classes.** -/
theorem flatten_cls (hl : RV.length = nr) (hnd : RV.Nodup) :
    (cls RV RES nr).flatten =
      (sortIdx (fun k => RES.getD k 0) nr nr).map fun k => RV.getD k 0 := by
  rw [sortIdx, csort, List.map_flatMap, cls, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun c _ => filter_eq_map hl hnd c

theorem length_flatten_take_cls (hl : RV.length = nr) (hnd : RV.Nodup) :
    ∀ {c : ℕ}, c ≤ nr → ((cls RV RES nr).take c).flatten.length =
      off (keyed (fun k => RES.getD k 0) (List.range nr)) c
  | 0, _ => by simp [off]
  | c + 1, hc => by
    have hlen : c < (cls RV RES nr).length := by simp [cls]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.flatten_append, List.length_append, length_flatten_take_cls hl hnd (by omega),
      off_succ, List.flatten_singleton, ← length_cls hl hnd (by omega),
      List.getD_eq_getElem _ _ hlen]

theorem offs_append_le (F G : List (List ℕ)) {i : ℕ} (hi : i ≤ F.length) :
    offs (F ++ G) i = offs F i := by
  rw [offs, offs, List.map_append, List.take_append_of_le_length (by simpa using hi)]

theorem offs_append_single (F : List (List ℕ)) (x : List ℕ) :
    offs (F ++ [x]) (F.length + 1) = offs F F.length + x.length := by
  rw [offs, offs, List.map_append, List.take_of_length_le (by simp),
    List.take_of_length_le (by simp)]
  simp

end GraphLinear.NamingMachine.WriteCellsLists
