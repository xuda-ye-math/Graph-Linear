import GraphLinear.NamingMachine.ScanSender

/-!
# The scan of the rows of the batch on the word RAM: one current cell

Algorithm batches, `Send(S)`: the current cell `j` (its start and length read from `QO`) is
eligible when `|C| ≤ N / 2^r`, i.e. `2^r |C| ≤ N`; then its senders are scanned with the batch
index `i` and `i` moves on (`cell_wp`): the incidences of the batch of the first `j + 1` cells.
At most `12 |C| + 17 ∑_{x ∈ C} deg x + 11` operations for an eligible cell, `7` otherwise.
-/

namespace GraphLinear.NamingMachine.ScanPairs

open Finset Structured Routines GraphLinear.Refine PassBasics ScanLists RetireCells
open scoped Classical

variable {w n : ℕ}

/-- The number of row entries of a list of senders. -/
def rl (es : List (Fin n × Fin n)) (L : List ℕ) : ℕ := (L.map fun x => (rowsOf es x).length).sum

/-- The number of row entries of the cell `j` if it is eligible, `0` otherwise. -/
def rle (es : List (Fin n × Fin n)) (N r : ℕ) (ls : CellsL n) (j : ℕ) : ℕ :=
  if 2 ^ r * (ls.getD j []).length ≤ N then rl es ((ls.getD j []).map Fin.val) else 0

theorem rl_append (es : List (Fin n × Fin n)) (L L' : List ℕ) :
    rl es (L ++ L') = rl es L + rl es L' := by
  simp [rl, List.sum_append]

theorem rl_le_of_sublist (es : List (Fin n × Fin n)) {L L' : List ℕ} (h : List.Sublist L L') :
    rl es L ≤ rl es L' :=
  (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem sum_range_getD (f : ℕ → ℕ) : ∀ (L : List ℕ),
    ∑ k ∈ range L.length, f (L.getD k 0) = (L.map f).sum
  | [] => by simp
  | x :: L => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD f L]
    simp [add_comm]

theorem sum_rle (es : List (Fin n × Fin n)) (N r : ℕ) {ls : CellsL n} : ∀ {j : ℕ},
    j ≤ ls.length → ∑ i ∈ range j, rle es N r ls i = rl es (batchVals N r ls j).flatten
  | 0, _ => by simp [rl, batchVals, eligibleL]
  | j + 1, hj => by
    rw [sum_range_succ, sum_rle es N r (by omega), batchVals_succ N r (by omega), rle]
    split_ifs <;> simp [rl_append]

theorem le_div_iff {N p len : ℕ} : len ≤ N / 2 ^ p ↔ 2 ^ p * len ≤ N := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos p), Nat.mul_comm]

/-- **One current cell**: if it is eligible, its senders with the batch index `i`. -/
theorem cell_wp {t a v d D N r j : ℕ} {es : List (Fin n × Fin n)} {Y : Finset (Fin n)}
    {ls : CellsL n} {σ ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hrows : Pilot.HasRows t a n (Incidence.vals es) σ)
    (hum : σ.arr (d + 23) = List.ofFn fun z : Fin n => if z ∈ Y then 1 else 0)
    (hl24 : (σ.arr (d + 24)).length = n) (hl30 : (σ.arr (d + 30)).length = D)
    (hl31 : (σ.arr (d + 31)).length = D) (hl32 : (σ.arr (d + 32)).length = D)
    (hw : D + 1 < 2 ^ w) (hwe : 2 * es.length + n + 1 < 2 ^ w)
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hqv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls)
    (h20 : σ.var (v + 20) = N) (h38 : σ.var (v + 38) = 2 ^ r) (hN : N ≤ n)
    (hlsN : ls.length ≤ N) (hfn : ls.flatten.length ≤ n)
    (hS : SAt v d n σ (incidL (rowsOf es) (inSet Y) (batchVals N r ls j)) ρ)
    (h46 : ρ.var (v + 46) = (batchVals N r ls j).length) (h44 : ρ.var (v + 44) = j)
    (hj : j < ls.length) (hone : ρ.var (t + 4) = 1)
    (hDb : rl es (batchVals N r ls (j + 1)).flatten ≤ D) :
    WP w (spCell t a v d) (fun c ρ' => c ≤ 12 * elen N r ls j + 17 * rle es N r ls j + 11 ∧
      SAt v d n σ (incidL (rowsOf es) (inSet Y) (batchVals N r ls (j + 1))) ρ' ∧
      ρ'.var (v + 46) = (batchVals N r ls (j + 1)).length) ρ := by
  obtain ⟨hlt0, hq0⟩ := qo_get hqo (j := j) hj.le
  obtain ⟨hlt1, hq1⟩ := qo_get hqo (j := j + 1) hj
  have hs := cellOffs_succ hj
  set C := ls.getD j [] with hC
  set s := cellOffs ls j with hs_def
  set Bj := batchVals N r ls j with hBj
  have hsk : ∀ k (hk : k < C.length), s + k < (σ.arr (d + 25)).length ∧
      (σ.arr (d + 25))[s + k]?.getD 0 = (C[k]'hk).val := fun k hk =>
    qv_get hqv hj hk (List.getElem?_eq_getElem hk)
  have hflat := length_flatten_le hqv
  have hsC : s + C.length ≤ ls.flatten.length := by
    rw [← hs, cellOffs, offs]
    have h1 := (List.take_sublist (j + 1) ((ls.map fun l => l.map Fin.val).map
      List.length)).sum_le_sum fun _ _ => Nat.zero_le _
    simpa [List.length_flatten, List.map_map, Function.comp_def] using h1
  have h26 : ρ.arr (d + 26) = σ.arr (d + 26) := hS.arr _ (by omega) (by omega) (by omega)
    (by omega)
  have h20' : ρ.var (v + 20) = N := (hS.keep _ (by omega)).trans h20
  have h38' : ρ.var (v + 38) = 2 ^ r := (hS.keep _ (by omega)).trans h38
  have hsub : s + C.length - s = C.length := by omega
  have hdiv : N / 2 ^ r ≤ N := Nat.div_le_self _ _
  wp_simp [spCell, h44, hone, h26, hlt0, hlt1, hq0, hq1, hs, hsub, h20', h38',
    show t ≠ v + 43 by omega]
  have hpre := batchVals_succ N r (ls := ls) hj
  rw [← hC, ← hBj] at hpre
  by_cases he : 2 ^ r * C.length ≤ N
  · have hne : ¬ N / 2 ^ r < C.length := by rw [not_lt, le_div_iff]; exact he
    simp only [hne, he, ↓reduceIte] at hpre ⊢
    refine ⟨by omega, by omega, by omega, Nat.two_pow_pos w, ?_⟩
    have hS₆ := (((((hS.setVar (x := v + 47) (by omega) (by omega) s).setVar (x := v + 48)
      (by omega) (by omega) (j + 1)).setVar (x := v + 48) (by omega) (by omega)
      (s + C.length)).setVar (x := v + 49) (by omega) (by omega) C.length).setVar
      (x := v + 50) (by omega) (by omega) (N / 2 ^ r)).setVar (x := v + 50) (by omega)
      (by omega) 0
    set C' := C.map Fin.val with hC'
    have hC'l : C'.length = C.length := by simp [hC']
    have hBl : Bj.length ≤ j := by
      rw [hBj, batchVals, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hD1 : rl es Bj.flatten + rl es C' ≤ D := by
      have := hDb
      rw [hpre, List.flatten_append, List.flatten_singleton, rl_append] at this
      exact this
    refine forLoop_wp C.length (fun k ρ' =>
        SAt v d n σ (incidL (rowsOf es) (inSet Y) Bj ++
          cellE (rowsOf es) (inSet Y) (C'.take k) Bj.length) ρ' ∧
        ρ'.var (v + 47) = s ∧ ρ'.var (v + 46) = Bj.length)
      (fun k => 17 * (rowsOf es (C'.getD k 0)).length + 9)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns])
      (by simp [spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns])
      (by simp [spSender, spEntry, spUsed, spNew, forLoop, Stmt.Assigns]; omega)
      (by simp) (by simp [show t ≠ v + 43 by omega, show t ≠ v + 44 by omega,
        show t ≠ v + 45 by omega, show t ≠ v + 46 by omega, hone]) (by omega)
      (fun k ρ' y ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2],
        by simp [h3]⟩)
      (fun k ρ' y ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2],
        by simp [h3]⟩)
      ⟨by simpa [cellE] using hS₆, by simp, by simp [h46]⟩
      (fun k ρ' hk ⟨h1, h2, h3⟩ hkv _ hone' => ?_)
      (fun c ρ' hc ⟨h1, h2, h3⟩ _ _ _ hone' => ?_)
    · have hk' : k < C'.length := by omega
      have hxk : C'.getD k 0 = (C[k]'hk).val := by
        rw [List.getD_eq_getElem _ _ hk']
        simp [hC']
      obtain ⟨hl25, hg25⟩ := hsk k hk
      have hx : C'.getD k 0 < n := by rw [hxk]; exact (C[k]'hk).isLt
      have hI := length_incidL_le (R := rowsOf es) (inU := inSet Y) Bj
      have hE := length_cellE_le (R := rowsOf es) (inU := inSet Y) (C'.take k) Bj.length
      have hrk : rl es (C'.take k) + (rowsOf es (C'.getD k 0)).length ≤ rl es C' := by
        have h1 := rl_le_of_sublist es (List.take_sublist (k + 1) C')
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, rl_append,
          ← List.getD_eq_getElem _ _ hk'] at h1
        simpa [rl] using h1
      refine (sender_wp ht hda hrows hum hl24 hl30 hl31 hl32 hw hwe h1 h2 hkv h3 hone' hl25
        (by rw [hg25, hxk]) hx (by omega)
        (by rw [List.length_append]; simp only [rl] at hI hrk hD1; omega)).mono
        fun c ρ'' ⟨hc, hS', h47', h46'⟩ => ⟨hc, ?_, h47', h46'⟩
      rwa [cellE_take_succ C' Bj.length hk', ← List.append_assoc]
    · have hsum := sum_range_getD (fun x => (rowsOf es x).length) C'
      rw [hC'l] at hsum
      have hcost : ∑ k ∈ range C.length, (17 * (rowsOf es (C'.getD k 0)).length + 9 + 3) =
          17 * rl es C' + 12 * C.length := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsum]
        simp [rl]
        ring
      have hBs : Bj.length + 1 = (batchVals N r ls (j + 1)).length := by rw [hpre]; simp
      rw [h3, hone']
      refine ⟨by omega, ?_, ?_, hBs⟩
      · simp only [elen, rle, ← hC, he, ↓reduceIte, ← hC']
        omega
      · rw [hpre, incidL_append]
        rw [List.take_of_length_le (by omega)] at h1
        exact h1.setVar (by omega) (by omega) _
  · have hne : N / 2 ^ r < C.length := by rw [← not_le, le_div_iff]; exact he
    simp only [hne, he, ↓reduceIte, List.append_nil] at hpre ⊢
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    refine ⟨by omega, ?_, by rw [hpre]; exact h46⟩
    rw [hpre]
    exact (((((hS.setVar (x := v + 47) (by omega) (by omega) s).setVar (x := v + 48)
      (by omega) (by omega) (j + 1)).setVar (x := v + 48) (by omega) (by omega)
      (s + C.length)).setVar (x := v + 49) (by omega) (by omega) C.length).setVar
      (x := v + 50) (by omega) (by omega) (N / 2 ^ r)).setVar (x := v + 50) (by omega)
      (by omega) 1

end GraphLinear.NamingMachine.ScanPairs
