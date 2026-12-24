import GraphLinear.NamingMachine.SideRows

/-!
# The pass over the classes of a ranking on the word RAM

anchors def::sides, the classes of a ranking after the index sort. The block ends `C[k]` of the
stable index sort are given as `bel (k + 1)` for a nondecreasing `bel` with `bel 0 = 0`, so the
class `k` has `cntOf bel k = bel (k + 1) - bel k` entries. One pass over the classes `k < K`
computes (`classPass_wp`, at most `20 K + 9` operations):

* the number of classes larger than the cutoff `c` (`badK`), for the cell test;
* the number of entries in the classes `k` with `32 · bel k < N` (`headK`), the size of the
  shortest prefix reaching `N / 32` vertices;
* the nonempty classes with `N ≤ 32 · bel k` (`selK`), their number, their total size and
  their offsets, written into `QO`.
-/

namespace GraphLinear.NamingMachine.SideClass

open Structured Routines SideRows

variable {w : ℕ}

/-! ### The functions of the pass -/

/-- The size of the class `k`. -/
def cntOf (bel : ℕ → ℕ) (k : ℕ) : ℕ := bel (k + 1) - bel k

/-- The nonempty classes below `K` that are not in the prefix reaching `N / 32` vertices. -/
def selK (bel : ℕ → ℕ) (N K : ℕ) : List ℕ :=
  (List.range K).filter fun k => 0 < cntOf bel k ∧ N ≤ 32 * bel k

/-- The number of classes below `K` larger than `c`. -/
def badK (bel : ℕ → ℕ) (c K : ℕ) : ℕ := ((List.range K).filter fun k => c < cntOf bel k).length

/-- The number of entries of the classes below `K` in the prefix reaching `N / 32` vertices. -/
def headK (bel : ℕ → ℕ) (N K : ℕ) : ℕ :=
  ((List.range K).map fun k => if 32 * bel k < N then cntOf bel k else 0).sum

/-- The offsets of the selected classes. -/
def selOff (bel : ℕ → ℕ) (N K i : ℕ) : ℕ := (((selK bel N K).map (cntOf bel)).take i).sum

variable {bel : ℕ → ℕ} {N c : ℕ}

theorem selK_succ (K : ℕ) : selK bel N (K + 1) =
    selK bel N K ++ if 0 < cntOf bel K ∧ N ≤ 32 * bel K then [K] else [] := by
  rw [selK, List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem badK_succ (K : ℕ) :
    badK bel c (K + 1) = badK bel c K + if c < cntOf bel K then 1 else 0 := by
  rw [badK, badK, List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases h : c < cntOf bel K <;> simp [h]

theorem headK_succ (K : ℕ) :
    headK bel N (K + 1) = headK bel N K + if 32 * bel K < N then cntOf bel K else 0 := by
  rw [headK, headK, List.range_succ, List.map_append, List.sum_append]
  simp

/-- With nondecreasing `bel`, the counts are bounded by the number of entries. -/
theorem le_bel (hmono : ∀ k, bel k ≤ bel (k + 1)) (h0 : bel 0 = 0) : ∀ K,
    (selK bel N K).length ≤ bel K ∧ ((selK bel N K).map (cntOf bel)).sum ≤ bel K ∧
      headK bel N K ≤ bel K ∧ badK bel c K ≤ K
  | 0 => by simp [selK, headK, badK, h0]
  | K + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := le_bel hmono h0 K
    have hm := hmono K
    rw [selK_succ, headK_succ, badK_succ]
    simp only [List.length_append, List.map_append, List.sum_append]
    unfold cntOf at *
    by_cases hs : 0 < bel (K + 1) - bel K ∧ N ≤ 32 * bel K <;>
      by_cases hb : c < bel (K + 1) - bel K <;> by_cases hh : 32 * bel K < N <;>
      simp only [hs, hb, hh, ↓reduceIte, List.length_cons, List.length_nil, and_self,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

/-- The offsets of the selected classes do not change when a class is added after them. -/
theorem selOff_succ {K i : ℕ} (hi : i ≤ (selK bel N K).length) :
    selOff bel N (K + 1) i = selOff bel N K i := by
  rw [selOff, selOff, selK_succ, List.map_append, List.take_append_of_le_length (by simpa)]

/-- Storing the next value after a prefix of an array. -/
theorem take_set_succ {l : List ℕ} {q : ℕ} (hq : q < l.length) (x : ℕ) :
    (l.set q x).take (q + 1) = l.take q ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self hq, List.take_set_of_le (le_refl q)]
  rfl

/-! ### The pass -/

/-- One round of the pass over the classes, for the class `k` (in `v + 60`; `prev` in `v + 62`):
the size `cnt` of the class, the count of the classes larger than the cutoff (`v + 70`), the
entries of the prefix (`v + 71`), and for a selected class its offset into `QO[q]`, `q` in
`v + 72` and the total size in `v + 73`. -/
def classRound (t v C QO : ℕ) : Stmt :=
  .seq (.load (v + 63) C (v + 60)) <| .seq (.alu .sub (v + 64) (v + 63) (v + 62)) <|
  .seq (.alu .lt (v + 65) (v + 40) (v + 64)) <| .seq (.alu .add (v + 70) (v + 70) (v + 65)) <|
  .seq (.alu .mul (v + 66) (v + 62) (v + 44)) <| .seq (.alu .lt (v + 67) (v + 66) (v + 20)) <|
  .seq (.alu .mul (v + 68) (v + 67) (v + 64)) <| .seq (.alu .add (v + 71) (v + 71) (v + 68)) <|
  .seq (.alu .eq (v + 68) (v + 67) (v + 41)) <| .seq (.alu .lt (v + 69) (v + 41) (v + 64)) <|
  .seq (.alu .mul (v + 69) (v + 68) (v + 69)) <|
  .seq (.ite (v + 69)
      (.seq (.store QO (v + 72) (v + 73)) <| .seq (.alu .add (v + 72) (v + 72) (t + 4))
        (.alu .add (v + 73) (v + 73) (v + 64)))
      .skip)
    (.alu .add (v + 62) (v + 63) (v + 41))

/-- The pass over the classes `k < N` (`N` in `v + 20`, the cutoff in `v + 40`, `0` in
`v + 41`, `32` in `v + 44`), with the final offset stored after the selected classes. -/
def classPass (t v C QO : ℕ) : Stmt :=
  .seq (.const (v + 62) 0) <| .seq (.const (v + 70) 0) <| .seq (.const (v + 71) 0) <|
  .seq (.const (v + 72) 0) <| .seq (.const (v + 73) 0) <|
  .seq (forLoop (v + 60) (v + 20) (v + 61) (t + 4) (classRound t v C QO))
    (.store QO (v + 72) (v + 73))

theorem bel_mono (hmono : ∀ k, bel k ≤ bel (k + 1)) {k k' : ℕ} (h : k ≤ k') : bel k ≤ bel k' :=
  monotone_nat_of_le_succ hmono h

theorem classPass_core {t v C QO : ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hN : σ.var (v + 20) = N)
    (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0) (h32 : σ.var (v + 44) = 32)
    (hmono : ∀ k, bel k ≤ bel (k + 1)) (h0 : bel 0 = 0) (hbN : bel N ≤ N)
    (hC : σ.arr C = tab N fun k => bel (k + 1)) (hQO : (σ.arr QO).length = N + 1)
    (hCQ : C ≠ QO) (hw : 32 * N + 2 < 2 ^ w) :
    WP w (classPass t v C QO) (fun k τ => k ≤ 20 * N + 9 ∧
      τ.var (v + 70) = badK bel c N ∧ τ.var (v + 71) = headK bel N N ∧
      τ.var (v + 72) = (selK bel N N).length ∧
      (τ.arr QO).take ((selK bel N N).length + 1) =
        tab ((selK bel N N).length + 1) (selOff bel N N)) σ := by
  have htv : ∀ i, i < 200 → (t + 4 = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have e1 : v + 60 ≠ t + 4 := by omega
  have e2 : v + 61 ≠ t + 4 := by omega
  have e3 : ¬ (classRound t v C QO).Assigns (v + 60) := by
    simp only [classRound, Stmt.Assigns, or_false, false_or]; omega
  have e4 : ¬ (classRound t v C QO).Assigns (v + 20) := by
    simp only [classRound, Stmt.Assigns, or_false, false_or]; omega
  have e5 : ¬ (classRound t v C QO).Assigns (t + 4) := by
    simp only [classRound, Stmt.Assigns, or_false, false_or]; omega
  have hbl := fun k => le_bel (c := c) (N := N) hmono h0 k
  wp_simp [classPass, htv, htv0]
  refine forLoop_wp_const N (fun k ρ =>
      (∀ B, B ≠ QO → ρ.arr B = σ.arr B) ∧ (ρ.arr QO).length = N + 1 ∧
      (ρ.arr QO).take (selK bel N k).length = tab (selK bel N k).length (selOff bel N k) ∧
      ρ.var (v + 20) = N ∧ ρ.var (v + 40) = c ∧ ρ.var (v + 41) = 0 ∧ ρ.var (v + 44) = 32 ∧
      ρ.var (v + 62) = bel k ∧ ρ.var (v + 70) = badK bel c k ∧
      ρ.var (v + 71) = headK bel N k ∧ ρ.var (v + 72) = (selK bel N k).length ∧
      ρ.var (v + 73) = ((selK bel N k).map (cntOf bel)).sum) 17
    (by omega) (by omega) e1 (by omega) e2 e3 e4 e5 (by simp [hN]) (by simp [htv0, h1])
    (by omega)
    (fun k ρ y h => by
      obtain ⟨hA, hl, hq, h20, h40, h41, h44, h62, h70, h71, h72, h73⟩ := h
      refine ⟨hA, hl, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [HState.setVar_var, Function.update_apply] <;> split_ifs <;> omega)
    (fun k ρ y h => by
      obtain ⟨hA, hl, hq, h20, h40, h41, h44, h62, h70, h71, h72, h73⟩ := h
      refine ⟨hA, hl, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [HState.setVar_var, Function.update_apply] <;> split_ifs <;> omega)
    ⟨fun _ _ => rfl, hQO, by simp [selK], by simp [hN], by simp [hc],
      by simp [hz], by simp [h32], by simp [h0], by simp [badK],
      by simp [headK], by simp [selK], by simp [selK]⟩
    (fun k ρ hk hP hi hl ho => ?_) (fun c' ρ hc' hP _ _ _ _ => ?_)
  · obtain ⟨hA, hl, hq, h20, h40, h41, h44, h62, h70, h71, h72, h73⟩ := hP
    have hCk : (ρ.arr C)[k]?.getD 0 = bel (k + 1) := by
      rw [hA C hCQ, hC, getD_tab _ hk]
    have hCl : k < (ρ.arr C).length := by rw [hA C hCQ, hC, length_tab]; exact hk
    obtain ⟨hq1, hs1, hh1, hb1⟩ := hbl k
    have hbk : bel (k + 1) ≤ N := (bel_mono hmono (show k + 1 ≤ N by omega)).trans hbN
    have hm := hmono k
    have hcnt : bel (k + 1) - bel k = cntOf bel k := rfl
    wp_simp [classRound, hi, hCk, h62, h40, h70, h44, h20, h71, h41, h72, h73, hcnt, htv,
      htv0, Nat.reduceLT]
    have hcl : cntOf bel k ≤ N := by unfold cntOf; omega
    have hbk' : bel k ≤ N := by omega
    have hcb : bel (k + 1) = bel k + cntOf bel k := by unfold cntOf; omega
    have hlq := (hbl k).1
    have hsq := (hbl k).2.1
    have hqN : (selK bel N k).length < N + 1 := by omega
    have hoff : ∀ i ≤ (selK bel N k).length, selOff bel N (k + 1) i = selOff bel N k i :=
      fun i hi => selOff_succ hi
    rw [selK_succ, badK_succ, headK_succ]
    by_cases hu : bel k * 32 < N
    · have hG : ¬ (0 < cntOf bel k ∧ N ≤ 32 * bel k) := by omega
      have hu2 : 32 * bel k < N := by omega
      simp only [hu, hu2, hG, ↓reduceIte, one_ne_zero, zero_mul, List.append_nil, one_mul]
      refine ⟨hCl, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega,
        by omega, by omega, by omega, by split_ifs <;> omega, by omega, by omega, by omega, hA,
        hl, by rw [hq]; exact tab_congr fun i hi => (hoff i hi.le).symm, trivial, trivial,
        trivial, trivial⟩
    · have hu2 : ¬ 32 * bel k < N := by omega
      by_cases hp : 0 < cntOf bel k
      · have hG : 0 < cntOf bel k ∧ N ≤ 32 * bel k := ⟨hp, by omega⟩
        simp only [hu, hu2, hp, hG, ↓reduceIte, one_ne_zero, zero_mul, mul_one, and_self, ho,
          List.length_append, List.length_singleton, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        refine ⟨hCl, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, fun B hB => ?_, by simp [hl], ?_⟩
        · simp only [hB, ↓reduceIte]
          exact hA B hB
        · rw [take_set_succ (by omega), hq, tab_succ]
          refine ⟨?_, trivial⟩
          congr 1
          · exact tab_congr fun i hi => (hoff i hi.le).symm
          · rw [hoff _ le_rfl, selOff, List.take_of_length_le (by simp)]
      · have hG : ¬ (0 < cntOf bel k ∧ N ≤ 32 * bel k) := by omega
        simp only [hu, hu2, hp, ↓reduceIte, zero_mul, mul_zero, false_and, List.append_nil]
        refine ⟨hCl, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, hA, hl,
          by rw [hq]; exact tab_congr fun i hi => (hoff i hi.le).symm, trivial, trivial, trivial,
          trivial⟩
  · obtain ⟨hA, hl, hq, -, -, -, -, -, h70, h71, h72, h73⟩ := hP
    have hqN := (hbl N).1
    refine ⟨by rw [h72, hl]; omega, by omega, h70, h71, h72, ?_⟩
    rw [h72, h73, take_set_succ (by omega), hq, tab_succ, selOff,
      List.take_of_length_le (by simp)]

/-- `classPass` with its frame: it changes only the variables `v + 60, …, v + 79` and the live
array `QO`. -/
theorem classPass_wp {t v C QO : ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1) (hN : σ.var (v + 20) = N)
    (hc : σ.var (v + 40) = c) (hz : σ.var (v + 41) = 0) (h32 : σ.var (v + 44) = 32)
    (hmono : ∀ k, bel k ≤ bel (k + 1)) (h0 : bel 0 = 0) (hbN : bel N ≤ N)
    (hC : σ.arr C = tab N fun k => bel (k + 1)) (hQO : (σ.arr QO).length = N + 1)
    (hCQ : C ≠ QO) (hw : 32 * N + 2 < 2 ^ w) :
    WP w (classPass t v C QO) (fun k τ => k ≤ 20 * N + 9 ∧
      τ.var (v + 70) = badK bel c N ∧ τ.var (v + 71) = headK bel N N ∧
      τ.var (v + 72) = (selK bel N N).length ∧
      (τ.arr QO).take ((selK bel N N).length + 1) =
        tab ((selK bel N N).length + 1) (selOff bel N N) ∧
      Frm (fun z => v + 60 ≤ z ∧ z < v + 80) (· = QO) σ τ) σ :=
  (wp_frm (classPass_core ht h1 hN hc hz h32 hmono h0 hbN hC hQO hCQ hw)
    (fun z h => by
      simp only [classPass, classRound, forLoop, Stmt.Assigns, or_false, false_or] at h
      omega)
    (fun B h => by
      simp only [classPass, classRound, forLoop, Stmt.Writes, or_false, false_or, or_self] at h
      exact h)
    (fun B h => by simp [classPass, classRound, forLoop, scopesArr] at h)
    (fun B => by simp [classPass, classRound, forLoop, Stmt.Pushes])
    (by simp [classPass, classRound, forLoop, Stmt.Reads])
    (by simp [classPass, classRound, forLoop, Stmt.Prints])
    (by simp [classPass, classRound, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc', h70, h71, h72, hq⟩, hf⟩ => ⟨hc', h70, h71, h72, hq, hf⟩

end GraphLinear.NamingMachine.SideClass
