import GraphLinear.NamingMachine.ContractsSide
import GraphLinear.NamingMachine.Links
import GraphLinear.NamingMachine.SendLists
import GraphLinear.Structured.Parse.Build

/-!
# Facts for the passes of the sides, the clearing and the compared data

A run of a statement without input, output or tape that keeps the lengths of the arrays it
writes is a frame `Frm` (`frm_of_frame`, `wp_frm`). The parity of the difference of two
consecutive offsets of the incidence lists is the side of the vertex (`sideTab_getD_off`); the
side `0` has as many vertices as the indices of key `0` (`card_side0_eq`); `VS` has `n` entries
and lists the side `i` from its start (`length_sideOrder`, `sideOrder_getElem?`).
-/

namespace GraphLinear.NamingMachine.GlueFacts

open Finset Structured Structured.Incidence Input Routines
open Naming (sideOf sideSet)

variable {w n : ℕ}

/-- A run of a statement without input, output or tape that keeps the lengths of the arrays it
writes keeps everything outside the variables it assigns and the arrays it writes. -/
theorem frm_of_frame {s : Stmt} {V As : ℕ → Prop} {σ τ : HState} (hf : Frame s σ τ)
    (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → As B) (hr : ¬ s.Reads)
    (hp : ¬ s.Prints) (hm : ¬ s.Moves)
    (hlen : ∀ B, s.Writes B → (τ.arr B).length = (σ.arr B).length) : Frm V As σ τ := by
  have hlen' : ∀ B, (τ.arr B).length = (σ.arr B).length := fun B => by
    by_cases hB : s.Writes B
    · exact hlen B hB
    · rw [hf.arr B hB]
  refine ⟨⟨fun x hx => hf.var x fun h => hx (hV x h), fun B hB => hf.arr B fun h => hB (hA B h),
    by rw [hf.live]; rfl, ?_, hf.out hp, (hf.tape hm).1, (hf.tape hm).2⟩, hf.inp hr, hlen'⟩
  simp only [HState.used, hf.live, Nat.add_zero]
  exact usedOf_congr fun B _ => hlen' B

/-- The frame `Frm` of a statement without input, output or tape that keeps the lengths of the
arrays it writes. -/
theorem wp_frm {s : Stmt} {V As : ℕ → Prop} {Q : ℕ → HState → Prop} {σ : HState}
    (h : WP w s (fun c τ => Q c τ ∧ ∀ B, s.Writes B → (τ.arr B).length = (σ.arr B).length) σ)
    (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → As B) (hr : ¬ s.Reads)
    (hp : ¬ s.Prints) (hm : ¬ s.Moves) : WP w s (fun c τ => Q c τ ∧ Frm V As σ τ) σ :=
  h.frame'.mono fun _ _ ⟨⟨hq, hl⟩, hf⟩ => ⟨hq, frm_of_frame hf hV hA hr hp hm hl⟩

/-- The side of a vertex is the parity of the difference of its two offsets. -/
theorem sideTab_getD_off {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {i : ℕ} (hi : i < n) :
    (sideTab X).getD i 0 = (off (half (vals es)) (i + 1) - off (half (vals es)) i) % 2 := by
  classical
  rw [sideTab_getD X hi, off_succ, Nat.add_sub_cancel_left]
  have h := Parse.deg_half_eq_degree hes ⟨i, hi⟩
  simp only at h
  rw [h, Naming.sideOf, Refine.deg_eq_degree]

/-- The indices below `n` of key `c` are the vertices of side `c`. -/
theorem filter_range_sideTab (X : Graph n) (c : ℕ) :
    (List.range n).filter (fun i => (sideTab X).getD i 0 = c) = (sideList X c).map Fin.val := by
  have hr : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hr, List.filter_map, sideList]
  congr 1
  exact List.filter_congr fun x _ => by
    simp only [Function.comp_apply, sideTab_getD X x.isLt, Fin.eta]

/-- The side `0` has as many vertices as the indices of key `0`. -/
theorem card_side0_eq (X : Graph n) :
    ((List.range n).filter (fun i => (sideTab X).getD i 0 = 0)).length = #(sideSet X 0) := by
  rw [filter_range_sideTab, List.length_map, length_sideList]

/-- `VS` has `n` entries. -/
theorem length_sideOrder (X : Graph n) : (sideOrder X).length = n := by
  rw [← sortIdx_sideTab X, (sortIdx_perm fun i hi => ?_).length_eq, List.length_range]
  by_cases h : i < (sideTab X).length
  · rw [List.getD_eq_getElem _ _ h]
    have := sideTab_getD X (show i < n from hi)
    rw [List.getD_eq_getElem _ _ h] at this
    rw [this]
    exact sideOf_lt_two X _
  · rw [List.getD_eq_default _ _ (by omega)]
    norm_num

/-- The two sides together have `n` vertices. -/
theorem card_sides (X : Graph n) : #(sideSet X 0) + #(sideSet X 1) = n := by
  have h := length_sideOrder X
  rw [sideOrder, List.length_map, List.length_append, length_sideList, length_sideList] at h
  exact h

/-- `VS` lists the vertices of side `i` from the start of the side. -/
theorem sideOrder_getElem? (X : Graph n) {i j : ℕ} (hi : i < 2) (hj : j < #(sideSet X i)) :
    (sideOrder X)[sideStart X i + j]? =
      some ((sideList X i)[j]'(by rw [length_sideList]; exact hj)).val := by
  have hj' : j < (sideList X i).length := by rw [length_sideList]; exact hj
  rw [sideOrder, List.getElem?_map]
  interval_cases i
  · simp only [sideStart, ↓reduceIte, Nat.zero_add]
    rw [List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
    rfl
  · simp only [sideStart, one_ne_zero, ↓reduceIte]
    rw [← length_sideList X 0, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj']
    rfl

/-- The entries of `VS` are vertices. -/
theorem sideOrder_lt (X : Graph n) {x : ℕ} (hx : x ∈ sideOrder X) : x < n := by
  simp only [sideOrder, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.isLt

end GraphLinear.NamingMachine.GlueFacts
