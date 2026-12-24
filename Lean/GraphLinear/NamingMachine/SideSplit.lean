import GraphLinear.NamingMachine.SideRows

/-!
# Splitting a side by the parity of the inner degree on the word RAM

anchors def::sides, pass 1 of the preparation of a side: for the vertices `x` of the side, read
in `VS` from its start, the number of entries of the row of `x` on the same side (the mark
`SD[y] = SD[x]`) is counted; by its parity `x` is appended to the list `LA` (even) or to the list
`LB` (odd), and the vertices of `LB` are marked in `MB`. In at most `8 D + 19 N + 6` operations
for `N` vertices of degree sum `D` (`splitPass_wp`).
-/

namespace GraphLinear.NamingMachine.SideSplit

open Structured Routines Pilot SideRows

variable {w : ℕ}

/-- One round of the split, for the position `j` (in `v + 100`): `x := VS[start + j]`, the count
of the entries `y` of its row with `SD[y] = SD[x]`, and `x` appended to `LB` (marked in `MB`) or
to `LA` by the parity of the count. -/
def splitRound (t a v SD VS LA LB MB : ℕ) : Stmt :=
  .seq (.alu .add (v + 102) (v + 21) (v + 100)) <| .seq (.load (v + 103) VS (v + 102)) <|
  .seq (.load (v + 104) SD (v + 103)) <| .seq (rowCnt t a v SD (v + 104) (v + 103)) <|
  .seq (.alu .mod (v + 105) (v + 84) (v + 45)) <|
  .ite (v + 105)
    (.seq (.store LB (v + 43) (v + 103)) <| .seq (.alu .add (v + 43) (v + 43) (t + 4))
      (.store MB (v + 103) (t + 4)))
    (.seq (.store LA (v + 42) (v + 103)) (.alu .add (v + 42) (v + 42) (t + 4)))

/-- The split of the `N` vertices (`N` in `v + 20`, start in `v + 21`): `|A|` into `v + 42`,
`|B|` into `v + 43`, the constant `2` into `v + 45`. -/
def splitPass (t a v SD VS LA LB MB : ℕ) : Stmt :=
  .seq (.const (v + 42) 0) <| .seq (.const (v + 43) 0) <| .seq (.const (v + 45) 2) <|
    forLoop (v + 100) (v + 20) (v + 101) (t + 4) (splitRound t a v SD VS LA LB MB)

/-- The count of the entries of the row of `y` on its own side. -/
def sideCnt (H : List (ℕ × ℕ)) (SDl : List ℕ) (y : ℕ) : ℕ :=
  markCnt H SDl (SDl[y]?.getD 0) y

/-- The test "even count on its own side". -/
def evenS (H : List (ℕ × ℕ)) (SDl : List ℕ) (y : ℕ) : Bool := sideCnt H SDl y % 2 = 0

/-- The test "odd count on its own side". -/
def oddS (H : List (ℕ × ℕ)) (SDl : List ℕ) (y : ℕ) : Bool := sideCnt H SDl y % 2 ≠ 0

/-- Appending a value to a list kept in an array. -/
theorem set_tab_getD (NL : ℕ) (l : List ℕ) (x : ℕ) :
    (tab NL fun p => l.getD p 0).set l.length x = tab NL fun p => (l ++ [x]).getD p 0 := by
  rw [set_tab, update_getD_length]

/-- The marks of a list of vertices. -/
theorem set_tab_mark (n : ℕ) (l : List ℕ) (x : ℕ) :
    (tab n fun y => if y ∈ l then 1 else 0).set x 1 =
      tab n fun y => if y ∈ l ++ [x] then 1 else 0 := by
  rw [set_tab]
  refine tab_congr fun y _ => ?_
  rw [Function.update_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem splitPass_core {t a v SD VS LA LB MB n NL st : ℕ} {H : List (ℕ × ℕ)} {xs : List ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1)
    (hN0 : σ.var (v + 20) = xs.length) (hst : σ.var (v + 21) = st)
    (hVS : ∀ j < xs.length, (σ.arr VS)[st + j]? = xs[j]?) (hxs : ∀ x ∈ xs, x < n)
    (hSD : (σ.arr SD).length = n) (hNL : xs.length ≤ NL)
    (hLA : σ.arr LA = tab NL fun _ => 0) (hLB : σ.arr LB = tab NL fun _ => 0)
    (hMB : σ.arr MB = tab n fun _ => 0)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hM : ∀ x < n, ∀ y ∈ Incidence.row H x, y < n)
    (hd : ∀ B ∈ [a + 2, a + 3, SD, VS], B ≠ LA ∧ B ≠ LB ∧ B ≠ MB)
    (hdd : LA ≠ LB ∧ LA ≠ MB ∧ LB ≠ MB)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w) (hwN : NL + st + 1 < 2 ^ w) :
    WP w (splitPass t a v SD VS LA LB MB) (fun c τ =>
      c ≤ 8 * (xs.map (Incidence.deg H)).sum + 19 * xs.length + 6 ∧
      τ.var (v + 42) = (xs.filter (evenS H (σ.arr SD))).length ∧
      τ.var (v + 43) = (xs.filter (oddS H (σ.arr SD))).length ∧
      τ.var (v + 45) = 2 ∧
      (τ.arr LA = tab NL fun p => (xs.filter (evenS H (σ.arr SD))).getD p 0) ∧
      (τ.arr LB = tab NL fun p => (xs.filter (oddS H (σ.arr SD))).getD p 0) ∧
      τ.arr MB = tab n fun y => if y ∈ xs.filter (oddS H (σ.arr SD)) then 1 else 0) σ := by
  have htv : ∀ i, i < 200 → (t + 4 = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have htv0 : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => iff_false_intro (by omega)
  have hlenA : ∀ j, ((xs.take j).filter (evenS H (σ.arr SD))).length ≤ j := fun j =>
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hlenB : ∀ j, ((xs.take j).filter (oddS H (σ.arr SD))).length ≤ j := fun j =>
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  wp_simp [splitPass, htv, htv0]
  refine ⟨by omega, ?_⟩
  have e1 : v + 100 ≠ t + 4 := by omega
  have e2 : v + 101 ≠ t + 4 := by omega
  have e3 : ¬ (splitRound t a v SD VS LA LB MB).Assigns (v + 100) := by
    simp only [splitRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false, false_or]; omega
  have e4 : ¬ (splitRound t a v SD VS LA LB MB).Assigns (v + 20) := by
    simp only [splitRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false, false_or]; omega
  have e5 : ¬ (splitRound t a v SD VS LA LB MB).Assigns (t + 4) := by
    simp only [splitRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false, false_or]; omega
  refine forLoop_wp xs.length (fun j ρ =>
      (∀ B, B ≠ LA → B ≠ LB → B ≠ MB → ρ.arr B = σ.arr B) ∧
      ρ.var (v + 20) = xs.length ∧ ρ.var (v + 21) = st ∧ ρ.var (v + 45) = 2 ∧
      ρ.var (v + 42) = ((xs.take j).filter (evenS H (σ.arr SD))).length ∧
      ρ.var (v + 43) = ((xs.take j).filter (oddS H (σ.arr SD))).length ∧
      (ρ.arr LA = tab NL fun p => ((xs.take j).filter (evenS H (σ.arr SD))).getD p 0) ∧
      (ρ.arr LB = tab NL fun p => ((xs.take j).filter (oddS H (σ.arr SD))).getD p 0) ∧
      ρ.arr MB = tab n fun y => if y ∈ (xs.take j).filter (oddS H (σ.arr SD)) then 1 else 0)
    (fun j => 8 * Incidence.deg H (xs.getD j 0) + 16)
    (by omega) (by omega) e1 (by omega) e2 e3 e4 e5
    (by simp [hN0]) (by simp [htv0, h1]) (by omega)
    (fun j ρ y h => by
      obtain ⟨hA, h20, h21, h45, h42, h43, hLA', hLB', hMB'⟩ := h
      refine ⟨hA, ?_, ?_, ?_, ?_, ?_, hLA', hLB', hMB'⟩ <;>
        simp only [HState.setVar_var, Function.update_apply] <;> split_ifs <;> omega)
    (fun j ρ y h => by
      obtain ⟨hA, h20, h21, h45, h42, h43, hLA', hLB', hMB'⟩ := h
      refine ⟨hA, ?_, ?_, ?_, ?_, ?_, hLA', hLB', hMB'⟩ <;>
        simp only [HState.setVar_var, Function.update_apply] <;> split_ifs <;> omega)
    ⟨fun _ _ _ _ => rfl, by simp [hN0], by simp [hst], by simp,
      by simp, by simp, by simp [hLA], by simp [hLB], by simp [hMB]⟩
    (fun j ρ hj hP hi hl ho => ?_) (fun c ρ hc hP _ _ _ _ => ?_)
  · obtain ⟨hA, h20, h21, h45, h42, h43, hLA', hLB', hMB'⟩ := hP
    have hdV := hd VS (by simp)
    have hdS := hd SD (by simp)
    have hd2 := hd (a + 2) (by simp)
    have hd3 := hd (a + 3) (by simp)
    have hVSρ : ρ.arr VS = σ.arr VS := hA _ hdV.1 hdV.2.1 hdV.2.2
    have hSDρ : ρ.arr SD = σ.arr SD := hA _ hdS.1 hdS.2.1 hdS.2.2
    have h2ρ : ρ.arr (a + 2) = σ.arr (a + 2) := hA _ hd2.1 hd2.2.1 hd2.2.2
    have h3ρ : ρ.arr (a + 3) = σ.arr (a + 3) := hA _ hd3.1 hd3.2.1 hd3.2.2
    clear hdV hdS hd2 hd3
    have hxn : xs[j] < n := hxs _ (List.getElem_mem hj)
    have hvs : (σ.arr VS)[st + j]? = some xs[j] := by rw [hVS j hj, List.getElem?_eq_getElem hj]
    have hvsl : st + j < (σ.arr VS).length := (List.getElem?_eq_some_iff.1 hvs).1
    have hvsv : (σ.arr VS)[st + j]?.getD 0 = xs[j] := by rw [hvs]; rfl
    rw [splitRound]
    wp_simp [h21, hi, hVSρ, hvsv, hSDρ]
    refine ⟨by omega, hvsl, by omega, ?_⟩
    refine (rowCnt_wp (X := xs[j]) (n := n) (c₀ := (σ.arr SD)[xs[j]]?.getD 0) (H := H) ht
      (by omega) (by omega) (by simp) hxn (by simp [htv0, ho]) (by simp [h3ρ, hOFF])
      (by simp only [HState.setVar_arr, h2ρ]; exact hN _ hxn)
      (by simp only [HState.setVar_arr, hSDρ, hSD]; exact hM _ hxn) (by simp) hw hwn).mono
      fun c₁ ρ₁ ⟨hc₁, h84, hf₁⟩ => ?_
    have hv₁ : ∀ x, x < v + 80 ∨ v + 90 ≤ x → ρ₁.var x =
        ((((ρ.setVar (v + 102) (st + j)).setVar (v + 103) xs[j]).setVar (v + 104)
          ((σ.arr SD)[xs[j]]?.getD 0))).var x := fun x hx => hf₁.ext.var x (by omega)
    have ha₁ : ∀ B, ρ₁.arr B = ρ.arr B := fun B => hf₁.ext.arr B id
    have e45 : ρ₁.var (v + 45) = 2 := by rw [hv₁ _ (by omega)]; simp [h45]
    have e42 : ρ₁.var (v + 42) = ((xs.take j).filter (evenS H (σ.arr SD))).length := by
      rw [hv₁ _ (by omega)]; simp [h42]
    have e43 : ρ₁.var (v + 43) = ((xs.take j).filter (oddS H (σ.arr SD))).length := by
      rw [hv₁ _ (by omega)]; simp [h43]
    have e20 : ρ₁.var (v + 20) = xs.length := by rw [hv₁ _ (by omega)]; simp [h20]
    have e21 : ρ₁.var (v + 21) = st := by rw [hv₁ _ (by omega)]; simp [h21]
    have e103 : ρ₁.var (v + 103) = xs[j] := by rw [hv₁ _ (by omega)]; simp
    have e4 : ρ₁.var (t + 4) = 1 := by rw [hv₁ _ (by omega)]; simp [htv0, ho]
    have hk : ρ₁.var (v + 84) = sideCnt H (σ.arr SD) xs[j] := by
      rw [h84]; simp [sideCnt, hSDρ]
    have hxj : xs.getD j 0 = xs[j] := List.getD_eq_getElem _ _ hj
    have hlA := hlenA j
    have hlB := hlenB j
    have hsc := filter_take_succ hj (evenS H (σ.arr SD))
    have hsc' := filter_take_succ hj (oddS H (σ.arr SD))
    by_cases hpar : sideCnt H (σ.arr SD) xs[j] % 2 = 0
    · have hev : evenS H (σ.arr SD) xs[j] = true := by simp [evenS, hpar]
      have hod : oddS H (σ.arr SD) xs[j] = false := by simp [oddS, hpar]
      have hLBA : LB ≠ LA := hdd.1.symm
      have hMBA : MB ≠ LA := hdd.2.1.symm
      wp_simp [e45, hk, hpar, e42, ha₁, hLA', e103, e4, htv, htv0, length_tab, Nat.reduceLT,
        hsc, hsc', hev, hod, List.append_nil, set_tab_getD, hLBA, hMBA, e20, e21, e43, hLB',
        hMB', hxj]
      refine ⟨by omega, by omega, by omega, fun B h₁ h₂ h₃ => ?_⟩
      simp only [h₁, ↓reduceIte]
      exact hA B h₁ h₂ h₃
    · have hev : evenS H (σ.arr SD) xs[j] = false := by simp [evenS, hpar]
      have hod : oddS H (σ.arr SD) xs[j] = true := by simp [oddS, hpar]
      have hAB : LA ≠ LB := hdd.1
      have hMB : MB ≠ LB := hdd.2.2.symm
      have hAM : LA ≠ MB := hdd.2.1
      have hBM : LB ≠ MB := hdd.2.2
      wp_simp [e45, hk, hpar, e43, ha₁, hLB', e103, e4, htv, htv0, length_tab, Nat.reduceLT,
        hsc, hsc', hev, hod, List.append_nil, set_tab_getD, hAB, hMB, hAM, hBM, e20, e21, e42,
        hLA', hMB', hxj, set_tab_mark]
      refine ⟨by omega, by omega, by omega, hxn, by omega, fun B h₁ h₂ h₃ => ?_⟩
      simp only [h₂, h₃, ↓reduceIte]
      exact hA B h₁ h₂ h₃
  · obtain ⟨-, -, -, h45, h42, h43, hLA', hLB', hMB'⟩ := hP
    have hs : ∑ k ∈ Finset.range xs.length, (8 * Incidence.deg H (xs.getD k 0) + 16 + 3) =
        8 * (xs.map (Incidence.deg H)).sum + 19 * xs.length := by
      rw [Finset.sum_congr rfl fun k _ => show 8 * Incidence.deg H (xs.getD k 0) + 16 + 3 =
        (fun y => 8 * Incidence.deg H y + 19) (xs.getD k 0) from rfl,
        sum_range_getD (fun y => 8 * Incidence.deg H y + 19) xs, sum_map_lin]
    rw [List.take_of_length_le le_rfl] at h42 h43 hLA' hLB' hMB'
    exact ⟨by omega, h42, h43, h45, hLA', hLB', hMB'⟩

/-- `splitPass` with its frame: it changes only the variables `v + 42`, `v + 43`, `v + 45`,
`v + 80, …, v + 109` and the live arrays `LA`, `LB`, `MB`. -/
theorem splitPass_wp {t a v SD VS LA LB MB n NL st : ℕ} {H : List (ℕ × ℕ)} {xs : List ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (h1 : σ.var (t + 4) = 1)
    (hN0 : σ.var (v + 20) = xs.length) (hst : σ.var (v + 21) = st)
    (hVS : ∀ j < xs.length, (σ.arr VS)[st + j]? = xs[j]?) (hxs : ∀ x ∈ xs, x < n)
    (hSD : (σ.arr SD).length = n) (hNL : xs.length ≤ NL)
    (hLA : σ.arr LA = tab NL fun _ => 0) (hLB : σ.arr LB = tab NL fun _ => 0)
    (hMB : σ.arr MB = tab n fun _ => 0)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hM : ∀ x < n, ∀ y ∈ Incidence.row H x, y < n)
    (hd : ∀ B ∈ [a + 2, a + 3, SD, VS], B ≠ LA ∧ B ≠ LB ∧ B ≠ MB)
    (hdd : LA ≠ LB ∧ LA ≠ MB ∧ LB ≠ MB)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w) (hwN : NL + st + 1 < 2 ^ w) :
    WP w (splitPass t a v SD VS LA LB MB) (fun c τ =>
      c ≤ 8 * (xs.map (Incidence.deg H)).sum + 19 * xs.length + 6 ∧
      τ.var (v + 42) = (xs.filter (evenS H (σ.arr SD))).length ∧
      τ.var (v + 43) = (xs.filter (oddS H (σ.arr SD))).length ∧
      τ.var (v + 45) = 2 ∧
      (τ.arr LA = tab NL fun p => (xs.filter (evenS H (σ.arr SD))).getD p 0) ∧
      (τ.arr LB = tab NL fun p => (xs.filter (oddS H (σ.arr SD))).getD p 0) ∧
      (τ.arr MB = tab n fun y => if y ∈ xs.filter (oddS H (σ.arr SD)) then 1 else 0) ∧
      Frm (fun z => z = v + 42 ∨ z = v + 43 ∨ z = v + 45 ∨ v + 80 ≤ z ∧ z < v + 110)
        (fun B => B = LA ∨ B = LB ∨ B = MB) σ τ) σ :=
  (wp_frm (splitPass_core ht h1 hN0 hst hVS hxs hSD hNL hLA hLB hMB hOFF hN hM hd hdd hw hwn hwN)
    (fun z h => by
      simp only [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Assigns, or_false,
        false_or] at h
      omega)
    (fun B h => by
      simp only [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Writes, or_false,
        false_or] at h
      tauto)
    (fun B h => by simp [splitPass, splitRound, rowCnt, cntInner, forLoop, scopesArr] at h)
    (fun B => by simp [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Pushes])
    (by simp [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Reads])
    (by simp [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Prints])
    (by simp [splitPass, splitRound, rowCnt, cntInner, forLoop, Stmt.Moves])).mono
    fun _ _ ⟨⟨hc, h42, h43, h45, hA, hB, hM'⟩, hf⟩ => ⟨hc, h42, h43, h45, hA, hB, hM', hf⟩

end GraphLinear.NamingMachine.SideSplit
