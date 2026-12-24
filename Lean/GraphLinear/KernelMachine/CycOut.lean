import GraphLinear.KernelMachine.CycCount
import GraphLinear.KernelMachine.CycWalkM
import GraphLinear.Routines.ListFamily

/-!
# Writing the readings in their order with the traversals

`outProg V NC T one ORD COFF PICK RD1 RD2 CH EN STK OUT` writes into `OUT`, for the readings `i`
in the order of the array `ORD`, every vertex of the selected rotation of the reading (the block
`i` of `RD1` when `PICK[i] ≠ 0`, of `RD2` otherwise; the blocks have the offsets `COFF`) followed
by its traversal (`dfsProg`). The output is `((ord.map sel).flatten).flatMap Tr` (`outProg_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines

/-- One vertex: the entry `o + j` of `RD1` or `RD2` (by the flag in `V + 7`), then its
traversal. -/
def outInner (V T one RD1 RD2 CH EN STK OUT : ℕ) : Stmt :=
  .seq (.alu .add (V + 12) (V + 3) (V + 10)) <|
  .seq (.ite (V + 7) (.load T RD1 (V + 12)) (.load T RD2 (V + 12))) <|
    dfsProg T one CH EN STK OUT

/-- One reading: the reading `i = ORD[r]` with its offsets `o = COFF[i]`, `e = COFF[i + 1]` and
its flag `PICK[i]`. -/
def outBody (V T one ORD COFF PICK RD1 RD2 CH EN STK OUT : ℕ) : Stmt :=
  .seq (.load (V + 2) ORD V) <| .seq (.load (V + 3) COFF (V + 2)) <|
  .seq (.alu .add (V + 4) (V + 2) one) <| .seq (.load (V + 5) COFF (V + 4)) <|
  .seq (.alu .sub (V + 6) (V + 5) (V + 3)) <| .seq (.load (V + 7) PICK (V + 2)) <|
    forLoop (V + 10) (V + 6) (V + 11) one (outInner V T one RD1 RD2 CH EN STK OUT)

/-- **The readings in the order `ORD` with their traversals** (variables `V, …, V + 12` and
`T, …, T + 8`; the number of readings in `NC`). -/
def outProg (V NC T one ORD COFF PICK RD1 RD2 CH EN STK OUT : ℕ) : Stmt :=
  .seq (.const (T + 1) 0) <|
    forLoop V NC (V + 1) one (outBody V T one ORD COFF PICK RD1 RD2 CH EN STK OUT)

/-- The selected reading `i`. -/
def outSel (pk : ℕ → Bool) (X1 X2 : List (List ℕ)) (i : ℕ) : List ℕ :=
  if pk i then X1.getD i [] else X2.getD i []

/-- The output after the readings `ord[0], …, ord[r - 1]`. -/
def outPref (pk : ℕ → Bool) (X1 X2 : List (List ℕ)) (Tr : ℕ → List ℕ) (ord : List ℕ)
    (r : ℕ) : List ℕ :=
  ((ord.take r).map (outSel pk X1 X2)).flatten.flatMap Tr

variable {w : ℕ}

/-- The window of the variables of `outProg`. -/
def outWin (V T : ℕ) (x : ℕ) : Prop := V ≤ x ∧ x ≤ V + 12 ∨ T ≤ x ∧ x ≤ T + 8

section Inner

variable {V T one RD1 RD2 CH EN STK OUT : ℕ} {K Tr : ℕ → List ℕ} {D : ℕ → Prop}
  {L E B s : List ℕ} {o : ℕ} {pb : Bool} {σ ρ₀ : HState}

/-- The state after `j` vertices of the selected reading `s`. -/
structure InnerAt (V T STK OUT : ℕ) (Tr : ℕ → List ℕ) (B s : List ℕ) (σ ρ₀ : HState) (j : ℕ)
    (ρ : HState) : Prop where
  pos : ρ.var (T + 1) = B.length + ((s.take j).flatMap Tr).length
  out : (ρ.arr OUT).take (B.length + ((s.take j).flatMap Tr).length) =
    B ++ (s.take j).flatMap Tr
  outl : (ρ.arr OUT).length = (σ.arr OUT).length
  stkl : (ρ.arr STK).length = (σ.arr STK).length
  keeps : Keeps (outWin V T) (fun X => X = STK ∨ X = OUT) σ ρ
  live : ρ.live = σ.live
  used : ρ.used = σ.used
  v3 : ρ.var (V + 3) = ρ₀.var (V + 3)
  v6 : ρ.var (V + 6) = ρ₀.var (V + 6)
  v7 : ρ.var (V + 7) = ρ₀.var (V + 7)

theorem InnerAt.setVar {Tr : ℕ → List ℕ} {B s : List ℕ} {σ ρ₀ ρ : HState} {j x : ℕ}
    (h : InnerAt V T STK OUT Tr B s σ ρ₀ j ρ) (hx : outWin V T x) (h1 : x ≠ T + 1)
    (h3 : x ≠ V + 3) (h6 : x ≠ V + 6) (h7 : x ≠ V + 7) (v : ℕ) :
    InnerAt V T STK OUT Tr B s σ ρ₀ j (ρ.setVar x v) :=
  ⟨by simp [Ne.symm h1, h.pos], by simpa using h.out, by simpa using h.outl,
    by simpa using h.stkl, h.keeps.setVar hx v, by simpa using h.live, by simpa using h.used,
    by simp [Ne.symm h3, h.v3], by simp [Ne.symm h6, h.v6], by simp [Ne.symm h7, h.v7]⟩

theorem CycOut.take_succ_flatMap {s : List ℕ} {j : ℕ} (hj : j < s.length) (Tr : ℕ → List ℕ) :
    (s.take (j + 1)).flatMap Tr = (s.take j).flatMap Tr ++ Tr (s.getD j 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj,
    Option.toList_some, List.flatMap_append, List.flatMap_singleton]

set_option maxHeartbeats 1000000 in
/-- The loop over the vertices of the selected reading `s` (the block from `o` of `RD1` when the
flag is set, of `RD2` otherwise). -/
theorem outInner_wp (hd : [CH, EN, STK, OUT, RD1, RD2].Nodup) (hK : ChildTab K L E D)
    (hCH : σ.arr CH = L) (hEN : σ.arr EN = E) (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr)
    (hDs : ∀ v ∈ s, D v)
    (hRD : ∀ j < s.length, o + j < (σ.arr (if pb then RD1 else RD2)).length ∧
      (σ.arr (if pb then RD1 else RD2))[o + j]?.getD 0 = s.getD j 0)
    (hcapO : B.length + (s.flatMap Tr).length ≤ (σ.arr OUT).length)
    (hcapS : ∀ v ∈ s, (Tr v).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w)
    (hRw : (σ.arr RD1).length + (σ.arr RD2).length < 2 ^ w) (hsw : s.length + 1 < 2 ^ w)
    (hSl : STK ∈ σ.live)
    (h1 : σ.var one = 1) (hone : ¬ outWin V T one) (hTV : V + 12 < T)
    (hI0 : InnerAt V T STK OUT Tr B s σ ρ₀ 0 ρ₀) (h3 : ρ₀.var (V + 3) = o)
    (h6 : ρ₀.var (V + 6) = s.length) (h7 : ρ₀.var (V + 7) = if pb then 1 else 0) :
    WP w (forLoop (V + 10) (V + 6) (V + 11) one (outInner V T one RD1 RD2 CH EN STK OUT))
      (fun c ρ => c ≤ 16 * (s.flatMap Tr).length + 10 * s.length + 3 ∧
        InnerAt V T STK OUT Tr B s σ ρ₀ s.length ρ) ρ₀ := by
  simp only [outWin, not_or, not_and_or, not_le] at hone
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hCE, hCS, hCO, hC1, hC2⟩, ⟨hES, hEO, hE1, hE2⟩, ⟨hSO, hS1, hS2⟩, ⟨hO1, hO2⟩, h12,
    -⟩ := hd
  replace hCE := eq_false hCE
  replace hCS := eq_false hCS
  replace hCO := eq_false hCO
  replace hC1 := eq_false hC1
  replace hC2 := eq_false hC2
  replace hES := eq_false hES
  replace hEO := eq_false hEO
  replace hE1 := eq_false hE1
  replace hE2 := eq_false hE2
  replace hSO := eq_false hSO
  replace hS1 := eq_false hS1
  replace hS2 := eq_false hS2
  replace hO1 := eq_false hO1
  replace hO2 := eq_false hO2
  replace h12 := eq_false h12
  have hA : ∀ x, (outInner V T one RD1 RD2 CH EN STK OUT).Assigns x →
      x = V + 12 ∨ T ≤ x ∧ x ≤ T + 8 := by
    intro x hx
    simp only [outInner, dfsProg, popRound, pushRound, Stmt.Assigns, false_or] at hx
    omega
  have h1₀ : ρ₀.var one = 1 := by rw [hI0.keeps.var one (by simp only [outWin]; omega), h1]
  refine forLoop_wp s.length (fun j ρ => InnerAt V T STK OUT Tr B s σ ρ₀ j ρ)
    (fun j => 16 * (Tr (s.getD j 0)).length + 7) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun h => by have := hA _ h; omega) (fun h => by have := hA _ h; omega)
    (fun h => by have := hA _ h; omega) h6 h1₀ (by omega)
    (fun j ρ v h => h.setVar (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      (by omega) v)
    (fun j ρ v h => h.setVar (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      (by omega) v) hI0 ?_ ?_
  · intro j ρ hj hI hjv _ hone'
    have h3' : ρ.var (V + 3) = o := hI.v3.trans h3
    have h7' : ρ.var (V + 7) = if pb then 1 else 0 := hI.v7.trans h7
    obtain ⟨hlt, hval⟩ := hRD j hj
    have eR1 : ρ.arr RD1 = σ.arr RD1 := hI.keeps.arr RD1 (by
      rintro (h | h) <;> simp_all)
    have eR2 : ρ.arr RD2 = σ.arr RD2 := hI.keeps.arr RD2 (by
      rintro (h | h) <;> simp_all)
    have hv : s.getD j 0 ∈ s := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have q1 : (V + 12 = V + 10) = False := eq_false (by omega)
    have q2 : (T = V + 12) = False := eq_false (by omega)
    suffices H : WP w (dfsProg T one CH EN STK OUT) (fun c' ρ' =>
        c' ≤ 16 * (Tr (s.getD j 0)).length + 4 ∧ InnerAt V T STK OUT Tr B s σ ρ₀ (j + 1) ρ')
        ((ρ.setVar (V + 12) (o + j)).setVar T (s.getD j 0)) by
      cases pb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlt hval h7'
        wp_simp [outInner, h3', hjv, h7', eR2, hval, q1, q2]
        refine ⟨by omega, hlt, H.mono fun c' ρ' ⟨hc, hI'⟩ => ⟨by omega, hI'⟩⟩
      · simp only [↓reduceIte] at hlt hval h7'
        wp_simp [outInner, h3', hjv, h7', eR1, hval, q1, q2]
        refine ⟨by omega, hlt, H.mono fun c' ρ' ⟨hc, hI'⟩ => ⟨by omega, hI'⟩⟩
    set ρ2 := (ρ.setVar (V + 12) (o + j)).setVar T (s.getD j 0) with hρ2
    have a2 : ∀ X, X ≠ STK → X ≠ OUT → ρ2.arr X = σ.arr X := fun X a b => by
      rw [hρ2]; simp only [HState.setVar_arr]
      exact hI.keeps.arr X (by rintro (h | h) <;> contradiction)
    have hOl : (ρ2.arr OUT).length = (σ.arr OUT).length := by simp [hρ2, hI.outl]
    have hSl2 : (ρ2.arr STK).length = (σ.arr STK).length := by simp [hρ2, hI.stkl]
    have e1 : ρ2.var one = 1 := by
      rw [hρ2]; simp only [HState.setVar_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        hI.keeps.var one (by simp only [outWin]; omega), h1]
    have hmono : ((s.take (j + 1)).flatMap Tr).length ≤ (s.flatMap Tr).length := by
      conv_rhs => rw [← List.take_append_drop (j + 1) s]
      rw [List.flatMap_append, List.length_append]
      omega
    rw [CycOut.take_succ_flatMap hj, List.length_append] at hmono
    refine (CycCount.length_keep (dfsProg_wp (T := T) (one := one) (CH := CH) (EN := EN)
      (STK := STK)
      (OUT := OUT) (σ := ρ2) (K := K) (Tr := Tr) (D := D) (L := L) (E := E)
      (A := B ++ (s.take j).flatMap Tr) (r := s.getD j 0) hK hTr (hDs _ hv)
      (Ne.symm (of_eq_false hCS)) (Ne.symm (of_eq_false hES)) (Ne.symm (of_eq_false hCO))
      (Ne.symm (of_eq_false hEO)) (of_eq_false hSO) (by omega) e1
      (by rw [a2 CH (of_eq_false hCS) (of_eq_false hCO), hCH])
      (by rw [a2 EN (of_eq_false hES) (of_eq_false hEO), hEN])
      (by simp [hρ2])
      (by simp [hρ2, hI.pos, show T ≠ V + 11 by omega])
      (by simpa [hρ2] using hI.out) (by rw [hOl, List.length_append]; omega)
      (by rw [hSl2]; exact hcapS _ hv) (by rw [hOl, hSl2]; omega)) (A := STK)
      (by simpa [hρ2, hI.live] using hSl)
      (by simp [dfsProg, popRound, pushRound, Stmt.Pushes])).mono ?_
    rintro c τ ⟨⟨hc, hp, hA', hl, hK', hlv, hu⟩, hSl'⟩
    have hv' : ∀ y, ¬ (T + 1 ≤ y ∧ y ≤ T + 8) → τ.var y = ρ2.var y := fun y hy => hK'.var y hy
    refine ⟨hc, ⟨?_, ?_, by rw [hl, hOl], by rw [hSl', hSl2], ?_, by rw [hlv]; simp [hρ2, hI.live],
      by rw [hu]; simp [hρ2, hI.used], ?_, ?_, ?_⟩⟩
    · rw [hp, CycOut.take_succ_flatMap hj]
      simp only [List.length_append]
      omega
    · rw [CycOut.take_succ_flatMap hj, ← List.append_assoc]
      simpa [List.length_append, Nat.add_assoc] using hA'
    · have K1 : Keeps (outWin V T) (fun X => X = STK ∨ X = OUT) σ ρ2 := by
        rw [hρ2]
        exact (hI.keeps.setVar (Or.inl ⟨by omega, le_rfl⟩) _).setVar (Or.inr ⟨le_rfl, by omega⟩) _
      exact K1.trans (hK'.mono (fun x hx => Or.inr ⟨by omega, hx.2⟩) fun B hB => hB)
    · rw [hv' _ (by omega)]; simp [hρ2, hI.v3, show V + 3 ≠ T by omega]
    · rw [hv' _ (by omega)]; simp [hρ2, hI.v6, show V + 6 ≠ T by omega]
    · rw [hv' _ (by omega)]; simp [hρ2, hI.v7, show V + 7 ≠ T by omega]
  · rintro c ρ hc hI - - - -
    refine ⟨?_, hI⟩
    have hs : ∑ j ∈ range s.length, (16 * (Tr (s.getD j 0)).length + 7 + 3) =
        16 * (s.flatMap Tr).length + 10 * s.length := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, List.length_flatMap,
        CycWalkM.sum_cons_range]
      simp [Nat.mul_comm]
      ring
    omega

end Inner

/-- The state after the readings `ord[0], …, ord[r - 1]`. -/
structure OutAt (V T STK OUT : ℕ) (pk : ℕ → Bool) (X1 X2 : List (List ℕ)) (Tr : ℕ → List ℕ)
    (ord : List ℕ) (σ : HState) (r : ℕ) (ρ : HState) : Prop where
  pos : ρ.var (T + 1) = (outPref pk X1 X2 Tr ord r).length
  out : (ρ.arr OUT).take (outPref pk X1 X2 Tr ord r).length = outPref pk X1 X2 Tr ord r
  outl : (ρ.arr OUT).length = (σ.arr OUT).length
  stkl : (ρ.arr STK).length = (σ.arr STK).length
  keeps : Keeps (outWin V T) (fun X => X = STK ∨ X = OUT) σ ρ
  live : ρ.live = σ.live
  used : ρ.used = σ.used

theorem OutAt.setVar {V T STK OUT : ℕ} {pk : ℕ → Bool} {X1 X2 : List (List ℕ)}
    {Tr : ℕ → List ℕ} {ord : List ℕ} {σ ρ : HState} {r x : ℕ}
    (h : OutAt V T STK OUT pk X1 X2 Tr ord σ r ρ) (hx : outWin V T x) (h1 : x ≠ T + 1) (v : ℕ) :
    OutAt V T STK OUT pk X1 X2 Tr ord σ r (ρ.setVar x v) :=
  ⟨by simp [Ne.symm h1, h.pos], by simpa using h.out, by simpa using h.outl,
    by simpa using h.stkl, h.keeps.setVar hx v, by simpa using h.live, by simpa using h.used⟩

theorem outPref_succ {pk : ℕ → Bool} {X1 X2 : List (List ℕ)} {Tr : ℕ → List ℕ} {ord : List ℕ}
    {r : ℕ} (hr : r < ord.length) :
    outPref pk X1 X2 Tr ord (r + 1) =
      outPref pk X1 X2 Tr ord r ++ (outSel pk X1 X2 ord[r]).flatMap Tr := by
  rw [outPref, outPref, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
    List.flatMap_append]

theorem outPref_mono {pk : ℕ → Bool} {X1 X2 : List (List ℕ)} {Tr : ℕ → List ℕ}
    {ord : List ℕ} {r m : ℕ} (h : r ≤ m) :
    (outPref pk X1 X2 Tr ord r).length ≤ (outPref pk X1 X2 Tr ord m).length := by
  induction m with
  | zero =>
    obtain rfl : r = 0 := by omega
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rfl
    · have := ih (by omega)
      by_cases hm : m < ord.length
      · rw [outPref_succ hm, List.length_append]; omega
      · have e1 : outPref pk X1 X2 Tr ord (m + 1) = outPref pk X1 X2 Tr ord m := by
          rw [outPref, outPref, List.take_of_length_le (show ord.length ≤ m + 1 by omega),
            List.take_of_length_le (show ord.length ≤ m by omega)]
        rw [e1]; exact this

section Outer

variable {V NC T one ORD COFF PICK RD1 RD2 CH EN STK OUT C : ℕ} {K Tr : ℕ → List ℕ}
  {D : ℕ → Prop} {L E ord : List ℕ} {pk : ℕ → Bool} {X1 X2 : List (List ℕ)} {of : ℕ → ℕ}
  {σ : HState}

set_option maxHeartbeats 1000000 in
/-- One reading of the output. -/
theorem outBody_wp (hd : [CH, EN, STK, OUT, RD1, RD2, ORD, COFF, PICK].Nodup)
    (hK : ChildTab K L E D) (hCH : σ.arr CH = L) (hEN : σ.arr EN = E)
    (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr)
    (hORD : σ.arr ORD = ord) (hordl : ord.length = C) (hord : ∀ i ∈ ord, i < C)
    (hCOFF : ∀ i ≤ C, i < (σ.arr COFF).length ∧ (σ.arr COFF)[i]?.getD 0 = of i)
    (hPICK : σ.arr PICK = tab C fun i => if pk i then 1 else 0)
    (hblk : ∀ i < C, of i + (outSel pk X1 X2 i).length = of (i + 1) ∧
      ∀ j < (outSel pk X1 X2 i).length,
        of i + j < (σ.arr (if pk i then RD1 else RD2)).length ∧
        (σ.arr (if pk i then RD1 else RD2))[of i + j]?.getD 0 = (outSel pk X1 X2 i).getD j 0)
    (hDs : ∀ i < C, ∀ v ∈ outSel pk X1 X2 i, D v)
    (hcapO : (outPref pk X1 X2 Tr ord C).length ≤ (σ.arr OUT).length)
    (hcapS : ∀ i < C, ∀ v ∈ outSel pk X1 X2 i, (Tr v).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w)
    (hRw : (σ.arr RD1).length + (σ.arr RD2).length + C + 2 < 2 ^ w)
    (hcw : ∀ i ≤ C, of i < 2 ^ w) (hSl : STK ∈ σ.live) (h1 : σ.var one = 1)
    (hone : ¬ outWin V T one) (hTV : V + 12 < T)
    {r : ℕ} {ρ : HState} (hr : r < C) (hI : OutAt V T STK OUT pk X1 X2 Tr ord σ r ρ)
    (hV : ρ.var V = r) :
    WP w (outBody V T one ORD COFF PICK RD1 RD2 CH EN STK OUT) (fun c ρ' =>
      c ≤ 16 * ((outSel pk X1 X2 (ord.getD r 0)).flatMap Tr).length +
        10 * (outSel pk X1 X2 (ord.getD r 0)).length + 10 ∧
      OutAt V T STK OUT pk X1 X2 Tr ord σ (r + 1) ρ') ρ := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨-, hCS, hCO, -, -, -, -, -⟩, ⟨hES, hEO, -, -, -, -, -⟩,
    ⟨hSO, hS1, hS2, hSR, hSC, hSP⟩, ⟨hO1, hO2, hOR, hOC, hOP⟩, -⟩ := hd'
  have hone' := hone
  simp only [outWin, not_or, not_and_or, not_le] at hone'
  have eA : ∀ X, X ≠ STK → X ≠ OUT → ρ.arr X = σ.arr X := fun X a b =>
    hI.keeps.arr X (by rintro (h | h) <;> contradiction)
  have hr' : r < ord.length := by omega
  set i := ord.getD r 0 with hi_def
  have hi : i < C := hord _ (by rw [hi_def, List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _)
  have hORD' : (ρ.arr ORD)[r]?.getD 0 = i := by
    rw [eA ORD (Ne.symm hSR) (Ne.symm hOR), hORD]; rfl
  have hO1' := hCOFF i hi.le
  have hO2' := hCOFF (i + 1) hi
  rw [← eA COFF (Ne.symm hSC) (Ne.symm hOC)] at hO1' hO2'
  have hPK : (ρ.arr PICK)[i]?.getD 0 = if pk i then 1 else 0 := by
    rw [eA PICK (Ne.symm hSP) (Ne.symm hOP), hPICK, getD_tab _ hi]
  have h1' : ρ.var one = 1 := by rw [hI.keeps.var one hone, h1]
  have hORl : r < (ρ.arr ORD).length := by rw [eA ORD (Ne.symm hSR) (Ne.symm hOR), hORD]; exact hr'
  have hPKl : i < (ρ.arr PICK).length := by
    rw [eA PICK (Ne.symm hSP) (Ne.symm hOP), hPICK, length_tab]; exact hi
  obtain ⟨hlen, hRD⟩ := hblk i hi
  have q : (one = V + 2) = False ∧ (one = V + 3) = False ∧ (one = V + 4) = False ∧
      (one = V + 5) = False ∧ (one = V + 6) = False := by
    refine ⟨eq_false ?_, eq_false ?_, eq_false ?_, eq_false ?_, eq_false ?_⟩ <;> omega
  obtain ⟨q2, q3, q4, q5, q6⟩ := q
  wp_simp [outBody, hV, hORD', hO1'.2, hO2'.2, hPK, h1', q2, q3, q4, q5, q6]
  have hsl : (outSel pk X1 X2 i).length + 1 < 2 ^ w := by
    by_cases h0 : (outSel pk X1 X2 i).length = 0
    · omega
    · have := (hRD ((outSel pk X1 X2 i).length - 1) (by omega)).1
      split_ifs at this <;> omega
  have hcw' := hcw (i + 1) hi
  refine ⟨hORl, hO1'.1, by omega, hO2'.1, by omega, hPKl, ?_⟩
  set ρ1 := (((((ρ.setVar (V + 2) i).setVar (V + 3) (of i)).setVar (V + 4) (i + 1)).setVar
    (V + 5) (of (i + 1))).setVar (V + 6) (of (i + 1) - of i)).setVar (V + 7)
    (if pk i = true then 1 else 0) with hρ1
  have hpre := outPref_succ (pk := pk) (X1 := X1) (X2 := X2) (Tr := Tr) hr'
  rw [← List.getD_eq_getElem _ 0 hr', ← hi_def] at hpre
  have hmono := outPref_mono (pk := pk) (X1 := X1) (X2 := X2) (Tr := Tr) (ord := ord)
    (show r + 1 ≤ C by omega)
  rw [hpre, List.length_append] at hmono
  have kw : ∀ x, V + 2 ≤ x → x ≤ V + 7 → outWin V T x := fun x a b => Or.inl ⟨by omega, by omega⟩
  have hI0 : InnerAt V T STK OUT Tr (outPref pk X1 X2 Tr ord r) (outSel pk X1 X2 i) σ ρ1 0 ρ1 :=
    ⟨by simp [hρ1, hI.pos, show T ≠ V + 1 by omega, show T ≠ V + 2 by omega,
        show T ≠ V + 3 by omega, show T ≠ V + 4 by omega, show T ≠ V + 5 by omega,
        show T ≠ V + 6 by omega], by simpa [hρ1] using hI.out, by simp [hρ1, hI.outl],
      by simp [hρ1, hI.stkl], by
        rw [hρ1]
        exact (((((hI.keeps.setVar (kw _ le_rfl (by omega)) _).setVar (kw _ (by omega) (by omega))
          _).setVar (kw _ (by omega) (by omega)) _).setVar (kw _ (by omega) (by omega)) _).setVar
          (kw _ (by omega) (by omega)) _).setVar (kw _ (by omega) le_rfl) _,
      by simp [hρ1, hI.live], by simp [hρ1, hI.used], rfl, rfl, rfl⟩
  refine (outInner_wp (V := V) (T := T) (one := one) (RD1 := RD1) (RD2 := RD2) (CH := CH)
    (EN := EN) (STK := STK) (OUT := OUT) (Tr := Tr) (B := outPref pk X1 X2 Tr ord r)
    (s := outSel pk X1 X2 i) (ρ₀ := ρ1) (σ := σ) (o := of i) (pb := pk i) (K := K) (D := D)
    (L := L) (E := E) (List.Nodup.sublist (List.sublist_append_left _ [ORD, COFF, PICK]) hd)
    hK hCH hEN hTr (hDs i hi) hRD (by omega) (hcapS i hi) hw
    (by omega) hsl hSl h1 hone hTV hI0 (by simp [hρ1]) (by simp [hρ1]; omega)
    (by simp [hρ1])).mono ?_
  rintro c τ ⟨hc, hJ⟩
  have hpos := hJ.pos
  have hout := hJ.out
  rw [List.take_of_length_le le_rfl] at hpos hout
  refine ⟨by omega, ⟨?_, ?_, hJ.outl, hJ.stkl, hJ.keeps, hJ.live, hJ.used⟩⟩
  · rw [hpos, hpre, List.length_append]
  · rw [hpre, List.length_append]; exact hout

theorem CycOut.length_outAll (sel : ℕ → List ℕ) (Tr : ℕ → List ℕ) : ∀ ord : List ℕ,
    ((ord.map sel).flatten.flatMap Tr).length = (ord.map fun i => ((sel i).flatMap Tr).length).sum
  | [] => by simp
  | a :: ord => by
    simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.length_append,
      List.sum_cons, CycOut.length_outAll sel Tr ord]

set_option maxHeartbeats 1000000 in
/-- **The contract of the output of the readings.** -/
theorem outProg_wp (hd : [CH, EN, STK, OUT, RD1, RD2, ORD, COFF, PICK].Nodup)
    (hK : ChildTab K L E D) (hCH : σ.arr CH = L) (hEN : σ.arr EN = E)
    (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr)
    (hORD : σ.arr ORD = ord) (hordl : ord.length = C) (hord : ∀ i ∈ ord, i < C)
    (hCOFF : ∀ i ≤ C, i < (σ.arr COFF).length ∧ (σ.arr COFF)[i]?.getD 0 = of i)
    (hPICK : σ.arr PICK = tab C fun i => if pk i then 1 else 0)
    (hblk : ∀ i < C, of i + (outSel pk X1 X2 i).length = of (i + 1) ∧
      ∀ j < (outSel pk X1 X2 i).length,
        of i + j < (σ.arr (if pk i then RD1 else RD2)).length ∧
        (σ.arr (if pk i then RD1 else RD2))[of i + j]?.getD 0 = (outSel pk X1 X2 i).getD j 0)
    (hDs : ∀ i < C, ∀ v ∈ outSel pk X1 X2 i, D v)
    (hcapO : (outPref pk X1 X2 Tr ord C).length ≤ (σ.arr OUT).length)
    (hcapS : ∀ i < C, ∀ v ∈ outSel pk X1 X2 i, (Tr v).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w)
    (hRw : (σ.arr RD1).length + (σ.arr RD2).length + C + 2 < 2 ^ w)
    (hcw : ∀ i ≤ C, of i < 2 ^ w) (hSl : STK ∈ σ.live) (h1 : σ.var one = 1)
    (hNC : σ.var NC = C) (hone : ¬ outWin V T one) (hNCw : ¬ outWin V T NC) (hTV : V + 12 < T) :
    WP w (outProg V NC T one ORD COFF PICK RD1 RD2 CH EN STK OUT) (fun c τ =>
      c ≤ 16 * (outPref pk X1 X2 Tr ord C).length +
        10 * (ord.map (outSel pk X1 X2)).flatten.length + 13 * C + 4 ∧
      OutAt V T STK OUT pk X1 X2 Tr ord σ C τ) σ := by
  have hone' := hone
  have hNC' := hNCw
  simp only [outWin, not_or, not_and_or, not_le] at hone' hNC'
  have hA : ∀ x, (outBody V T one ORD COFF PICK RD1 RD2 CH EN STK OUT).Assigns x →
      V + 2 ≤ x ∧ x ≤ V + 12 ∨ T ≤ x ∧ x ≤ T + 8 := by
    intro x hx
    simp only [outBody, outInner, forLoop, dfsProg, popRound, pushRound, Stmt.Assigns,
      false_or] at hx
    omega
  have eNC : (σ.setVar (T + 1) 0).var NC = C := by
    simp only [HState.setVar_apply]; split_ifs <;> omega
  have e1 : (σ.setVar (T + 1) 0).var one = 1 := by
    simp only [HState.setVar_apply]; split_ifs <;> omega
  rw [outProg, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp C (fun r ρ => OutAt V T STK OUT pk X1 X2 Tr ord σ r ρ)
    (fun r => 16 * ((outSel pk X1 X2 (ord.getD r 0)).flatMap Tr).length +
      10 * (outSel pk X1 X2 (ord.getD r 0)).length + 10) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun h => by have := hA V h; omega)
    (fun h => by have := hA NC h; omega) (fun h => by have := hA one h; omega) eNC e1 (by omega)
    (fun r ρ v h => h.setVar (Or.inl ⟨le_rfl, by omega⟩) (by omega) v)
    (fun r ρ v h => h.setVar (Or.inl ⟨by omega, by omega⟩) (by omega) v)
    ⟨by simp [outPref], by simp [outPref], by simp, by simp,
      (Keeps.refl σ).setVar (Or.inr ⟨by omega, by omega⟩) 0, by simp, by simp⟩
    (fun r ρ hr hI hV _ _ => outBody_wp hd hK hCH hEN hTr hORD hordl hord hCOFF hPICK hblk hDs
      hcapO hcapS hw hRw hcw hSl h1 hone hTV hr hI hV) ?_
  rintro c ρ hc hI - - - -
  refine ⟨?_, hI⟩
  have e1 := CycWalkM.sum_cons_range (f := fun i => ((outSel pk X1 X2 i).flatMap Tr).length) ord
  have e2 := CycWalkM.sum_cons_range (f := fun i => (outSel pk X1 X2 i).length) ord
  have e3 := CycOut.length_outAll (outSel pk X1 X2) Tr ord
  have e4 : (ord.map (outSel pk X1 X2)).flatten.length =
      (ord.map fun i => (outSel pk X1 X2 i).length).sum := by
    rw [List.length_flatten, List.map_map]; rfl
  have hs : ∑ r ∈ range C, (16 * ((outSel pk X1 X2 (ord.getD r 0)).flatMap Tr).length +
      10 * (outSel pk X1 X2 (ord.getD r 0)).length + 10 + 3) =
      16 * (outPref pk X1 X2 Tr ord C).length +
        10 * (ord.map (outSel pk X1 X2)).flatten.length + 13 * C := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hordl, ← e1, ← e2, outPref, List.take_of_length_le le_rfl, e3, e4]
    simp [Nat.mul_comm]
    ring
  omega

end Outer

end GraphLinear.KernelMachine
