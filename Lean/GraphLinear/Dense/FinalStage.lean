import GraphLinear.Dense.Contracts
import GraphLinear.Dense.FinalLoops
import GraphLinear.Propagation.Compare

/-!
# The final naming of the propagation phase

The contract `FinalStageSpec` of the routine `finalStage` (propagation def::steps, the final
naming): from the state `b` of the propagation phase it gives the input `residualInput X c` of
the residual completion in at most `29 |S_{b-1}| + 11 ≤ 100 (|S_{b-1}| + 1)` operations.

For an enumeration `l` of a set `S` of vertices with a colouring `col`:

* `count_map_eq`: the number of entries of colour `k` is the size of the cell of `k` in `S`;
* `map_batch_eq`: the colours of the batch (the members of the singleton cells, in colour order)
  are the colours below `s` with exactly one entry;
* `batchVals_eq`: the naming loop appends exactly the batch.
-/

namespace GraphLinear.Dense

open Finset Scales Structured Refine Propagation Pilot

namespace FinalStage

variable {n : ℕ}

/-- The number of entries of colour `k` in an enumeration of `S` is the size of the cell of `k`
in `S`. -/
theorem count_map_eq {S : Finset (Fin n)} {l : List (Fin n)} (hnd : l.Nodup)
    (hS : l.toFinset = S) (col : Fin n → ℕ) (k : ℕ) :
    (l.map col).count k = #(S.filter fun y => col y = k) := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← hS,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext y
  simp

/-- A vertex of `S` outside the nonsingleton cells is alone in its cell. -/
theorem card_cell_eq_one {S : Finset (Fin n)} {col : Fin n → ℕ} {x : Fin n}
    (hx : x ∈ S \ nonsingletonsIn S col) : #(S.filter fun y => col y = col x) = 1 := by
  rw [mem_sdiff, nonsingletonsIn, mem_filter] at hx
  have h1 : 1 ≤ #(S.filter fun y => col y = col x) :=
    card_pos.2 ⟨x, mem_filter.2 ⟨hx.1, rfl⟩⟩
  have h2 : ¬ 2 ≤ #(S.filter fun y => col y = col x) := fun h => hx.2 ⟨hx.1, h⟩
  omega

/-- Two vertices of a singleton cell are equal. -/
theorem eq_of_cell {S : Finset (Fin n)} {col : Fin n → ℕ} {x y : Fin n}
    (hx : x ∈ S \ nonsingletonsIn S col) (hy : y ∈ S) (hc : col y = col x) : y = x := by
  have h := card_cell_eq_one hx
  have hx' : x ∈ S := (mem_sdiff.1 hx).1
  exact card_le_one.1 h.le y (mem_filter.2 ⟨hy, hc⟩) x (mem_filter.2 ⟨hx', rfl⟩)

/-- The colours of the batch, in its order, are the colours below `s` of exactly one entry of
the enumeration, in increasing order. -/
theorem map_batch_eq {S : Finset (Fin n)} {l : List (Fin n)} {col : Fin n → ℕ} (hnd : l.Nodup)
    (hS : l.toFinset = S) (hlt : ∀ x ∈ S, col x < l.length) :
    (sortByColour col (S \ nonsingletonsIn S col)).map col =
      (List.range l.length).filter fun j => (l.map col).count j = 1 := by
  set B := sortByColour col (S \ nonsingletonsIn S col)
  have hmem : ∀ j, j ∈ B.map col ↔
      j ∈ (List.range l.length).filter fun j => (l.map col).count j = 1 := by
    intro j
    simp only [List.mem_map, B, mem_sortByColour, List.mem_filter, List.mem_range,
      decide_eq_true_eq, count_map_eq hnd hS]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hlt x (mem_sdiff.1 hx).1, card_cell_eq_one hx⟩
    · rintro ⟨-, h⟩
      obtain ⟨x, hx⟩ := card_eq_one.1 h
      have hxm : x ∈ S.filter fun y => col y = j := by rw [hx]; exact mem_singleton_self x
      rw [mem_filter] at hxm
      refine ⟨x, mem_sdiff.2 ⟨hxm.1, fun hk => ?_⟩, hxm.2⟩
      rw [nonsingletonsIn, mem_filter, hxm.2, h] at hk
      omega
  have hinj : ∀ x ∈ B, ∀ y ∈ B, col x = col y → x = y := fun x hx y hy e => by
    rw [mem_sortByColour] at hx hy
    exact (eq_of_cell hx (mem_sdiff.1 hy).1 e.symm).symm
  have hnd1 : (B.map col).Nodup := (sortByColour_nodup _ _).map_on hinj
  have hp1 : (B.map col).Pairwise (· < ·) :=
    ((List.pairwise_map.2 (pairwise_sortByColour col _)).and hnd1).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hp2 : ((List.range l.length).filter fun j => (l.map col).count j = 1).Pairwise
      (· < ·) := (List.pairwise_lt_range).filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) hp1 hp2 ?_
  exact (List.perm_ext_iff_of_nodup hnd1 (hp2.imp ne_of_lt)).2 hmem

/-- **The naming loop appends the batch**: with a member of every cell in `who`, the entries
appended by the naming loop are the members of the singleton cells in the order of their
colours. -/
theorem batchVals_eq {S : Finset (Fin n)} {l : List (Fin n)} {col : Fin n → ℕ} (hnd : l.Nodup)
    (hS : l.toFinset = S) (hlt : ∀ x ∈ S, col x < l.length) {who : List ℕ}
    (hwho : WhoOK (l.map (·.val)) (l.map col) l.length who) :
    batchVals (l.map col) who l.length =
      (sortByColour col (S \ nonsingletonsIn S col)).map (·.val) := by
  unfold batchVals
  rw [← map_batch_eq hnd hS hlt, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  rw [mem_sortByColour] at hx
  have hxS := (mem_sdiff.1 hx).1
  have hxl : x ∈ l := by rw [← List.mem_toFinset, hS]; exact hxS
  obtain ⟨j, hj, e1, e2⟩ := hwho.2 (col x) (List.mem_map_of_mem hxl)
  rw [getD_eq (by simpa using hj), List.getElem_map] at e1
  have hjS : l[j] ∈ S := by rw [← hS, List.mem_toFinset]; exact List.getElem_mem _
  have hjx := eq_of_cell hx hjS e1
  simp only [Function.comp_apply]
  rw [e2, getD_eq (by simpa using hj), List.getElem_map, hjx]

/-- The marks left by the marking loop: the indicator of a set `R` of active vertices, the codes
of the inactive vertices being `0`. -/
theorem marks_eq {l : List (Fin n)} {R : Finset (Fin n)} (hR : ∀ x ∈ R, x ∈ l) :
    tab n (fun y => if y ∈ l.map (·.val) then indFn R y else stCode (l.map (·.val)) y) =
      List.ofFn fun x : Fin n => if x ∈ R then 1 else 0 := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  have hi : i < n := by simpa using h₁
  simp only [tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hm : i ∈ l.map (·.val)
  · simp [hm, indFn, hi]
  · have hn : (⟨i, hi⟩ : Fin n) ∉ R := fun h =>
      hm (List.mem_map.2 ⟨_, hR _ h, rfl⟩)
    simp only [hm, ↓reduceIte, stCode, hn]

end FinalStage

open FinalStage in
/-- **The final naming** (`FinalStageSpec`), in at most `29 |S_{b-1}| + 11` operations. -/
theorem finalStage_spec : FinalStageSpec finalStage := by
  intro w M t a v d n X es c σ _ hE hP
  obtain ⟨l, hnd, hS, hv7, h5, h6, h4⟩ := hP.act
  obtain ⟨k0, hk0⟩ : ∃ k, b n = k + 1 := ⟨b n - 1, by have := one_le_b n; omega⟩
  have hsl : #(Sset X c (b n)) = l.length := by rw [← hS, List.toFinset_card_of_nodup hnd]
  have hlt : ∀ x ∈ Sset X c (b n), colAt X c (b n) x < l.length := fun x hx => by
    have h := colAt_lt X c k0 (v := x) (by rw [← hk0]; exact hx)
    rw [← hk0, hsl] at h
    exact h
  have hsn : l.length ≤ n := by simpa using hnd.length_le_card
  have hmemS : ∀ x, x ∈ Sset X c (b n) ↔ x ∈ l := fun x => by rw [← hS, List.mem_toFinset]
  have hkept : Residual.rest (residualInput X c) =
      nonsingletonsIn (Sset X c (b n)) (colAt X c (b n)) := by
    rw [rest_residualInput]; rfl
  have hcap := hE.cap
  have hw : n + 2 < 2 ^ w := by
    have := Nat.zero_le (n * n); omega
  have hB : ∀ who, WhoOK (l.map (·.val)) (l.map (colAt X c (b n))) l.length who →
      (stateAt X c (b n)).names.length +
        (batchVals (l.map (colAt X c (b n))) who l.length).length ≤ n := fun who hwho => by
    rw [batchVals_eq hnd hS hlt hwho, List.length_map]
    have := (names_nodup X c).length_le_card
    have e : (final X c).names = (stateAt X c (b n)).names ++ sortByColour (colAt X c (b n))
        (Sset X c (b n) \ nonsingletonsIn (Sset X c (b n)) (colAt X c (b n))) := rfl
    rw [e, List.length_append, Fintype.card_fin] at this
    exact this
  have hg : ∀ j < l.length,
      indFn (nonsingletonsIn (Sset X c (b n)) (colAt X c (b n))) ((l.map (·.val)).getD j 0) =
        if 1 < (l.map (colAt X c (b n))).count ((l.map (colAt X c (b n))).getD j 0)
        then 1 else 0 := fun j hj => by
    rw [getD_eq (by simpa using hj), getD_eq (by simpa using hj), List.getElem_map,
      List.getElem_map, count_map_eq hnd hS]
    have hjS : l[j] ∈ Sset X c (b n) := (hmemS _).2 (List.getElem_mem _)
    simp only [indFn, l[j].isLt, ↓reduceDIte, Fin.eta, nonsingletonsIn, mem_filter, hjS,
      true_and]
    by_cases h2 : 2 ≤ #((Sset X c (b n)).filter fun y => colAt X c (b n) y =
      colAt X c (b n) l[j])
    · simp only [h2, ↓reduceIte, show 1 < #((Sset X c (b n)).filter fun y =>
        colAt X c (b n) y = colAt X c (b n) l[j]) by omega]
    · simp only [h2, ↓reduceIte, show ¬ 1 < #((Sset X c (b n)).filter fun y =>
        colAt X c (b n) y = colAt X c (b n) l[j]) by omega]
  have hs := hE.sep.1
  refine (((finalStage_wp (a := a) (code := stCode (l.map (·.val))) hs hE.rows.var_one hv7
    (List.length_map _) (List.length_map _)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt)
    (fun k hk => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk; exact hlt y ((hmemS y).2 hy))
    (hnd.map Fin.val_injective) h5 h6 (hE.len 0 (by omega) (by omega) (by omega)) h4 hP.nn
    hP.names (hE.len 3 (by omega) (by omega) (by omega))
    (hE.scratch 20 (by omega) (by omega)) (hE.scratch 21 (by omega) (by omega))
    (by omega) hg hB hsn hw).frame'.used_frame
    (fun B _ => by simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody,
      nameBody, Stmt.Pushes])).dead_nil).mono
    fun cost τ ⟨⟨⟨⟨hcost, ⟨who, hwho, e6, e3⟩, e3l, e4, edl, ed⟩, hf⟩, hu⟩, hdead⟩ => ?_
  have hbv := batchVals_eq hnd hS hlt hwho
  rw [hbv, List.length_map] at e6 e3
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [e6]
    show _ = ((stateAt X c (b n)).names ++ (stateAt X c (b n)).batch).length
    rw [List.length_append]
    rfl
  · show List.take ((stateAt X c (b n)).names ++ _).length _ = List.map _ (_ ++ _)
    rw [List.length_append, List.map_append]
    exact e3
  · rw [e4, hkept]
    exact marks_eq fun x hx => (hmemS x).1 (mem_filter.1 hx).1
  · intro x hx
    rw [hkept] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmemS x).1 (mem_filter.1 hx).1)
    have h := ed j hj
    rw [getD_eq (by simpa using hj), getD_eq (by simpa using hj), List.getElem_map,
      List.getElem_map] at h
    exact h
  · intro x hx
    simp only [win] at hx
    exact hf.var x (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody,
        Stmt.Assigns]
      omega)
  · intro B hB
    exact hf.arr B (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody,
        Stmt.Writes]
      omega)
  · rw [hf.live]; rfl
  · rw [hu]; rfl
  · exact hf.out (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody, Stmt.Prints])
  · exact (hf.tape (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody,
        Stmt.Moves])).1
  · exact (hf.tape (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody,
        Stmt.Moves])).2
  · exact hf.inp (by
      simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody, Stmt.Reads])
  · intro B
    by_cases hW : B = d ∨ B = d + 3 ∨ B = d + 4 ∨ B = d + 20 ∨ B = d + 21
    · rcases hW with h | h | h | h | h <;> rw [h]
      · rw [edl]; exact (hE.len 0 (by omega) (by omega) (by omega)).symm
      · rw [e3l, hE.len 3 (by omega) (by omega) (by omega)]
      · rw [e4, length_tab, hE.len 4 (by omega) (by omega) (by omega)]
      · rw [hdead _ (hE.scratch 20 (by omega) (by omega)) (hE.dead 20 (by omega) (by omega)),
          hE.dead 20 (by omega) (by omega)]
      · rw [hdead _ (hE.scratch 21 (by omega) (by omega)) (hE.dead 21 (by omega) (by omega)),
          hE.dead 21 (by omega) (by omega)]
    · rw [hf.arr B (by
        simp [finalStage, actLoop, forLoop, FinalStage.countBody, markBody, nameBody,
          Stmt.Writes]
        omega)]

end GraphLinear.Dense
