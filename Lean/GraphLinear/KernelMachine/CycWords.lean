import GraphLinear.KernelMachine.CycRot
import GraphLinear.KernelMachine.CycScanM
import GraphLinear.KernelMachine.CycSpec

/-!
# The rotated readings and their words on the machine

For every reading `c` of the scan (the family `cs`, stored as `CYC` with the offsets `COFF`) the
machine computes the least rotation of its word of ranks and of the word of its reversal
(`rotProg` twice), and stores the two rotated readings in `RD1` and `RD2` (at the offset of `c`)
and the two rotated words, one after the other, in `WW`, with the offsets of this family of
`2 |cs|` words in `WOFF` (`wordsProg_wp`). The family of the words is `wfam rk cs`; its offsets
are twice the offsets of `cs`, and the offsets of the reversed words lie in between
(`offs_wfam_even`, `offs_wfam_odd`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines CycDfs

/-- The rotation of a reading to the least rotation of its word of ranks. -/
noncomputable def rotR (rk : ℕ → ℕ) (c : List ℕ) : List ℕ := c.rotate (lrot (c.map rk))

/-- The two candidate words of a reading: the least rotations of its word and of the word of its
reversal. -/
noncomputable def wpair (rk : ℕ → ℕ) (c : List ℕ) : List (List ℕ) :=
  [(rotR rk c).map rk, (rotR rk c.reverse).map rk]

/-- The family of the candidate words of the readings, two per reading. -/
noncomputable def wfam (rk : ℕ → ℕ) (cs : List (List ℕ)) : List (List ℕ) :=
  cs.flatMap (wpair rk)

namespace CycWords

theorem take_flatMap_pair {f : List ℕ → ℕ} :
    ∀ (cs : List (List ℕ)) (i : ℕ), i ≤ cs.length →
      ((cs.flatMap fun c => [f c, f c]).take (2 * i)).sum = 2 * ((cs.map f).take i).sum
  | [], i, h => by simp at h; simp [h]
  | c :: cs, 0, _ => by simp
  | c :: cs, i + 1, h => by
    have ih := take_flatMap_pair (f := f) cs i (by simp at h; omega)
    simp only [List.flatMap_cons, List.map_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
      List.cons_append, List.nil_append, List.take_succ_cons, List.sum_cons, ih]
    ring

theorem getD_flatMap_pair {f : List ℕ → ℕ} :
    ∀ (cs : List (List ℕ)) (i : ℕ),
      (cs.flatMap fun c => [f c, f c]).getD (2 * i) (f []) = (cs.map f).getD i (f [])
  | [], i => by simp
  | c :: cs, 0 => by simp
  | c :: cs, i + 1 => by
    simp only [List.flatMap_cons, List.map_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
      List.cons_append, List.nil_append, List.getD_cons_succ, getD_flatMap_pair cs i]

theorem length_wpair (rk : ℕ → ℕ) (c : List ℕ) : (wpair rk c).map List.length =
    [c.length, c.length] := by
  simp [wpair, rotR]

theorem wfam_lengths (rk : ℕ → ℕ) (cs : List (List ℕ)) :
    (wfam rk cs).map List.length = cs.flatMap fun c => [c.length, c.length] := by
  rw [wfam, List.map_flatMap]
  exact congrArg (fun g => List.flatMap g cs) (funext fun c => length_wpair rk c)

theorem offs_wfam_even (rk : ℕ → ℕ) {cs : List (List ℕ)} {i : ℕ} (hi : i ≤ cs.length) :
    offs (wfam rk cs) (2 * i) = 2 * offs cs i := by
  rw [offs, wfam_lengths, take_flatMap_pair cs i hi, offs]

theorem offs_wfam_odd (rk : ℕ → ℕ) {cs : List (List ℕ)} {i : ℕ} (hi : i < cs.length) :
    offs (wfam rk cs) (2 * i + 1) = 2 * offs cs i + len cs i := by
  have h2 := offs_succ (ls := wfam rk cs) (i := 2 * i) (by
    have : (wfam rk cs).length = 2 * cs.length := by
      rw [← List.length_map (f := List.length), wfam_lengths]
      simp [List.length_flatMap]
      ring
    omega)
  rw [h2, offs_wfam_even rk hi.le]
  congr 1
  rw [len, len, ← List.getD_map (f := List.length) (d := []), wfam_lengths,
    getD_flatMap_pair cs i, List.getD_map]


theorem take_flatMap_pair' {a b : List ℕ → List ℕ} :
    ∀ (cs : List (List ℕ)) (i : ℕ),
      (cs.flatMap fun c => [a c, b c]).take (2 * i) = (cs.take i).flatMap fun c => [a c, b c]
  | [], i => by simp
  | c :: cs, 0 => by simp
  | c :: cs, i + 1 => by
    simp only [List.flatMap_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
      List.cons_append, List.nil_append, List.take_succ_cons, take_flatMap_pair' cs i]

theorem take_wfam (rk : ℕ → ℕ) (cs : List (List ℕ)) (i : ℕ) :
    (wfam rk cs).take (2 * i) = wfam rk (cs.take i) :=
  take_flatMap_pair' cs i

theorem take_succ_of_lt {cs : List (List ℕ)} {i : ℕ} (hi : i < cs.length) :
    cs.take (i + 1) = cs.take i ++ [cs[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

end CycWords

/-- The beginning of the round of a reading `i` (in `V`): `o = COFF[i]` in `V + 2`,
`e = COFF[i + 1]` in `V + 4`, the length `e - o` in `V + 5`, `e - 1` in `V + 6`, `2 o` in
`V + 7` and `o + e` in `V + 8`. -/
def wordsPre (V one COFF : ℕ) : Stmt :=
  .seq (.load (V + 2) COFF V) <| .seq (.alu .add (V + 3) V one) <|
  .seq (.load (V + 4) COFF (V + 3)) <| .seq (.alu .sub (V + 5) (V + 4) (V + 2)) <|
  .seq (.alu .sub (V + 6) (V + 4) one) <| .seq (.alu .add (V + 7) (V + 2) (V + 2))
    (.alu .add (V + 8) (V + 2) (V + 4))

/-- The end of the round: `WOFF[2 i + 1] := o + e` and `WOFF[2 i + 2] := 2 e`. -/
def wordsPost (V one WOFF : ℕ) : Stmt :=
  .seq (.alu .add (V + 9) V V) <| .seq (.alu .add (V + 9) (V + 9) one) <|
  .seq (.store WOFF (V + 9) (V + 8)) <| .seq (.alu .add (V + 9) (V + 9) one) <|
  .seq (.alu .add (V + 7) (V + 4) (V + 4)) (.store WOFF (V + 9) (V + 7))

/-- The round of a reading: the two least rotations (`rotProg` with the variables
`V + 10, …, V + 17`). -/
def cycWordsBody (cS : ℕ) (S : Machine.Program) (V one COFF CYC RK W RD1 RD2 WW WOFF : ℕ) : Stmt :=
  .seq (wordsPre V one COFF) <|
  .seq (rotProg cS S (V + 10) one (V + 5) (V + 2) (V + 2) (V + 7) CYC RK W RD1 WW .add) <|
  .seq (rotProg cS S (V + 10) one (V + 5) (V + 6) (V + 2) (V + 8) CYC RK W RD2 WW .sub)
    (wordsPost V one WOFF)

/-- **The rotated readings and their words** (variables `V, …, V + 17`; the number of readings
in `NC`). -/
def wordsProg (cS : ℕ) (S : Machine.Program) (V NC one COFF CYC RK W RD1 RD2 WW WOFF : ℕ) :
    Stmt :=
  forLoop V NC (V + 1) one (cycWordsBody cS S V one COFF CYC RK W RD1 RD2 WW WOFF)

/-- The state after the readings below `i`. -/
structure WordsAt (V RD1 RD2 WW WOFF W : ℕ) (rk : ℕ → ℕ) (cs : List (List ℕ)) (σ : HState)
    (i : ℕ) (ρ : HState) : Prop where
  rd1 : (ρ.arr RD1).take (offs cs i) = ((cs.take i).map (rotR rk)).flatten
  rd2 : (ρ.arr RD2).take (offs cs i) = ((cs.take i).map fun c => rotR rk c.reverse).flatten
  ww : (ρ.arr WW).take (2 * offs cs i) = (wfam rk (cs.take i)).flatten
  woff : (ρ.arr WOFF).take (2 * i + 1) = tab (2 * i + 1) (offs (wfam rk cs))
  rd1l : (ρ.arr RD1).length = (σ.arr RD1).length
  rd2l : (ρ.arr RD2).length = (σ.arr RD2).length
  wwl : (ρ.arr WW).length = (σ.arr WW).length
  woffl : (ρ.arr WOFF).length = (σ.arr WOFF).length
  keeps : Keeps (fun y => V ≤ y ∧ y ≤ V + 17)
    (fun X => X = RD1 ∨ X = RD2 ∨ X = WW ∨ X = WOFF ∨ X = W) σ ρ
  live : ρ.live = σ.live
  used : ρ.used = σ.used

section Body

variable {cS : ℕ} {S : Machine.Program} {V one COFF CYC RK W RD1 RD2 WW WOFF n : ℕ}
  {rk : ℕ → ℕ} {cs : List (List ℕ)} {σ : HState} {w : ℕ}

set_option maxHeartbeats 2000000 in
/-- One round of the loop of the words. -/
theorem cycWordsBody_wp (hS : External.ShiloachSpec cS S)
    (hd : [CYC, RK, W, RD1, RD2, WW, WOFF, COFF].Nodup)
    (hCYC : (σ.arr CYC).take cs.flatten.length = cs.flatten) (hCYCl : (σ.arr CYC).length = n)
    (hCOFF : (σ.arr COFF).take (cs.length + 1) = tab (cs.length + 1) (offs cs))
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ ∀ v ∈ c, v < n) (hP : cs.flatten.length ≤ n)
    (hRK : σ.arr RK = tab n rk) (hWl : W ∉ σ.live)
    (hRD1 : (σ.arr RD1).length = cs.flatten.length)
    (hRD2 : (σ.arr RD2).length = cs.flatten.length)
    (hWW : (σ.arr WW).length = 2 * cs.flatten.length)
    (hWOFF : (σ.arr WOFF).length = 2 * cs.length + 1)
    (h1 : σ.var one = 1) (hone : one < V ∨ V + 17 < one) (hw : 4 * n + 4 < 2 ^ w)
    (hcap : σ.used + n + cS * (n + 1) < 2 ^ w)
    {i : ℕ} {ρ : HState} (hi : i < cs.length) (hI : WordsAt V RD1 RD2 WW WOFF W rk cs σ i ρ)
    (hV : ρ.var V = i) :
    WP w (cycWordsBody cS S V one COFF CYC RK W RD1 RD2 WW WOFF) (fun k ρ' =>
      k ≤ 2 * cS * (len cs i + 1) + 2 * Machine.Program.regBound S + 40 * len cs i + 40 ∧
      WordsAt V RD1 RD2 WW WOFF W rk cs σ (i + 1) ρ') ρ := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hCR, hCW, hC1, hC2, hCWW, hCWO, hCCO⟩, ⟨hRW, hR1, hR2, hRWW, hRWO, hRCO⟩,
    ⟨hW1, hW2, hWWW, hWWO, hWCO⟩, ⟨h12, h1WW, h1WO, h1CO⟩, ⟨h2WW, h2WO, h2CO⟩,
    ⟨hWWWO, hWWCO⟩, hWOCO, -⟩ := hd'
  replace hCR := eq_false hCR
  replace hCW := eq_false hCW
  replace hC1 := eq_false hC1
  replace hC2 := eq_false hC2
  replace hCWW := eq_false hCWW
  replace hCWO := eq_false hCWO
  replace hCCO := eq_false hCCO
  replace hRW := eq_false hRW
  replace hR1 := eq_false hR1
  replace hR2 := eq_false hR2
  replace hRWW := eq_false hRWW
  replace hRWO := eq_false hRWO
  replace hRCO := eq_false hRCO
  replace hW1 := eq_false hW1
  replace hW2 := eq_false hW2
  replace hWWW := eq_false hWWW
  replace hWWO := eq_false hWWO
  replace hWCO := eq_false hWCO
  replace h12 := eq_false h12
  replace h1WW := eq_false h1WW
  replace h1WO := eq_false h1WO
  replace h1CO := eq_false h1CO
  replace h2WW := eq_false h2WW
  replace h2WO := eq_false h2WO
  replace h2CO := eq_false h2CO
  replace hWWWO := eq_false hWWWO
  replace hWWCO := eq_false hWWCO
  replace hWOCO := eq_false hWOCO
  -- the reading `i`
  set c := cs[i] with hc
  set o := offs cs i with ho
  have hlen : len cs i = c.length := by rw [len, List.getD_eq_getElem _ _ hi]
  have he : offs cs (i + 1) = o + c.length := by rw [offs_succ hi, hlen]
  have hcne := (hcs c (List.getElem_mem hi)).1
  have hcn := (hcs c (List.getElem_mem hi)).2
  have hL0 : 0 < c.length := List.length_pos_iff.2 hcne
  have hCn : cs.length ≤ n :=
    le_trans (CycScanM.length_le_flatten fun c hc => (hcs c hc).1) hP
  have hoP : o + c.length ≤ cs.flatten.length := by
    rw [← he]
    have := List.sum_take_add_sum_drop (cs.map List.length) (i + 1)
    rw [offs, List.length_flatten]
    omega
  have hKA : ∀ X, X ≠ RD1 → X ≠ RD2 → X ≠ WW → X ≠ WOFF → X ≠ W → ρ.arr X = σ.arr X :=
    fun X a b c' d e' => hI.keeps.arr X (by rintro (h | h | h | h | h) <;> contradiction)
  have hCO : ∀ k ≤ cs.length, (ρ.arr COFF)[k]?.getD 0 = offs cs k := by
    intro k hk
    rw [hKA COFF (Ne.symm (of_eq_false h1CO)) (Ne.symm (of_eq_false h2CO))
      (Ne.symm (of_eq_false hWWCO)) (Ne.symm (of_eq_false hWOCO)) (Ne.symm (of_eq_false hWCO)),
      ← List.getElem?_take_of_lt (show k < cs.length + 1 by omega), hCOFF, getD_tab _ (by omega)]
  have hCY : ∀ j < c.length, (ρ.arr CYC)[o + j]?.getD 0 = c.getD j 0 := by
    intro j hj
    rw [hKA CYC (of_eq_false hC1) (of_eq_false hC2) (of_eq_false hCWW) (of_eq_false hCWO)
      (of_eq_false hCW), ← List.getElem?_take_of_lt (show o + j < cs.flatten.length by omega),
      hCYC, getElem?_flatten (ls := cs) hi (by rw [hlen]; exact hj), Option.getD_some,
      List.getD_eq_getElem _ _ hi]
  have hv : ∀ y, ¬ (V ≤ y ∧ y ≤ V + 17) → ρ.var y = σ.var y := fun y hy => hI.keeps.var y hy
  have h1' : ρ.var one = 1 := by rw [hv one (by omega), h1]
  have hCOl : i + 1 < (ρ.arr COFF).length := by
    rw [hKA COFF (Ne.symm (of_eq_false h1CO)) (Ne.symm (of_eq_false h2CO))
      (Ne.symm (of_eq_false hWWCO)) (Ne.symm (of_eq_false hWOCO)) (Ne.symm (of_eq_false hWCO))]
    have := congrArg List.length hCOFF
    simp only [List.length_take, length_tab] at this
    omega
  have o2 : (one = V + 2) = False := eq_false (by omega)
  have o3 : (one = V + 3) = False := eq_false (by omega)
  have o4 : (one = V + 4) = False := eq_false (by omega)
  have o5 : (one = V + 5) = False := eq_false (by omega)
  have o6 : (one = V + 6) = False := eq_false (by omega)
  have o7 : (one = V + 7) = False := eq_false (by omega)
  have o8 : (one = V + 8) = False := eq_false (by omega)
  have o9 : (one = V + 9) = False := eq_false (by omega)
  rw [cycWordsBody, wp_seq]
  wp_simp [wordsPre, hV, h1', hCO i hi.le, hCO (i + 1) hi, he, o2, o3, o4, o5, o6, o7, o8, o9]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  set ρ1 := ((((((ρ.setVar (V + 2) (offs cs i)).setVar (V + 3) (i + 1)).setVar (V + 4)
    (o + c.length)).setVar (V + 5) (o + c.length - offs cs i)).setVar (V + 6)
    (o + c.length - 1)).setVar (V + 7) (offs cs i + offs cs i)).setVar (V + 8)
    (offs cs i + (o + c.length)) with hρ1
  have a1 : ∀ X, ρ1.arr X = ρ.arr X := fun X => by simp [hρ1]
  have hCYl : (ρ.arr CYC).length = n := by
    rw [hKA CYC (of_eq_false hC1) (of_eq_false hC2) (of_eq_false hCWW) (of_eq_false hCWO)
      (of_eq_false hCW), hCYCl]
  have hRKρ : ρ.arr RK = tab n rk := by
    rw [hKA RK (of_eq_false hR1) (of_eq_false hR2) (of_eq_false hRWW) (of_eq_false hRWO)
      (of_eq_false hRW), hRK]
  have hcapL := Nat.mul_le_mul_left cS (show c.length + 1 ≤ n + 1 by omega)
  have hP' : offs cs i + c.length ≤ cs.flatten.length := hoP
  refine (rotProg_wp (σ := ρ1) (c := c) (n := n) (rk := rk) (s0 := o) (o := o)
    (dst := offs cs i + offs cs i) (A := ((cs.take i).map (rotR rk)).flatten)
    (B := (wfam rk (cs.take i)).flatten) hS
    (by simp [List.nodup_cons, hCR, hCW, hC1, hCWW, hRW, hR1, hRWW, hW1, hWWW, h1WW])
    (fun j hj => ⟨by simp [a1, hCYl, Machine.AluOp.eval]; omega,
      by simpa [a1, Machine.AluOp.eval] using hCY j hj⟩) hcn
    (by rw [a1, hRKρ]) hcne (by rw [a1, hCYl]; omega) (by simpa [hρ1, hI.live] using hWl)
    (by rw [a1]; exact hI.rd1) (by rw [a1, hI.rd1l, hRD1]; omega)
    (by rw [a1, ← two_mul]; exact hI.ww) (by rw [a1, hI.wwl, hWW]; omega)
    (by simp [hρ1]; omega) (by simp [hρ1, o2, o3, o4, o5, o6, o7, o8, h1'])
    (by simp [hρ1, ← ho]) (by simp [hρ1, ← ho]) (by simp [hρ1])
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by omega) (by rw [a1, hI.rd1l, hRD1]; omega) (by rw [a1, hI.wwl, hWW]; omega)
    (by simp [hρ1, hI.used]; omega)).mono ?_
  rintro k1 τ1 ⟨x1, hx1, hk1, hR1', hR1l, hW1', hW1l, hK1, hl1, hu1⟩
  have b1 : ∀ X, X ≠ RD1 → X ≠ WW → X ≠ W → τ1.arr X = ρ.arr X := fun X a b c' => by
    rw [hK1.arr X (by rintro (h | h | h) <;> contradiction), a1]
  have v1 : ∀ y, ¬ (V + 10 ≤ y ∧ y ≤ V + 10 + 7) → τ1.var y = ρ1.var y :=
    fun y hy => hK1.var y hy
  have hrev : ∀ j < c.length, c.reverse.getD j 0 = c.getD (c.length - 1 - j) 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_reverse,
      List.getD_eq_getElem _ _ (by omega)]
  have hCY1 : τ1.arr CYC = ρ.arr CYC :=
    b1 CYC (of_eq_false hC1) (of_eq_false hCWW) (of_eq_false hCW)
  refine (rotProg_wp (σ := τ1) (c := c.reverse) (n := n) (rk := rk) (s0 := o + c.length - 1)
    (o := o) (dst := offs cs i + (o + c.length))
    (A := ((cs.take i).map fun c => rotR rk c.reverse).flatten)
    (B := (wfam rk (cs.take i)).flatten ++ (c.map rk).rotate x1) hS
    (by simp [List.nodup_cons, hCR, hCW, hC2, hCWW, hRW, hR2, hRWW, hW2, hWWW, h2WW])
    (fun j hj => by
      rw [List.length_reverse] at hj
      refine ⟨by simp [hCY1, hCYl, Machine.AluOp.eval]; omega, ?_⟩
      have e : Machine.AluOp.sub.eval (o + c.length - 1) j = o + (c.length - 1 - j) := by
        simp only [Machine.AluOp.eval]; omega
      rw [e, hCY1, hCY _ (by omega), hrev j hj])
    (fun v hv => hcn v (List.mem_reverse.1 hv))
    (by rw [b1 RK (of_eq_false hR1) (of_eq_false hRWW) (of_eq_false hRW), hRKρ])
    (by simpa using hcne) (by rw [hCY1, hCYl]; omega) (by simpa [hl1, hρ1, hI.live] using hWl)
    (by rw [b1 RD2 (Ne.symm (of_eq_false h12)) (of_eq_false h2WW) (Ne.symm (of_eq_false hW2))]
        exact hI.rd2)
    (by rw [b1 RD2 (Ne.symm (of_eq_false h12)) (of_eq_false h2WW) (Ne.symm (of_eq_false hW2)),
      hI.rd2l, hRD2]; simp only [List.length_reverse]; omega)
    (by rw [show offs cs i + (o + c.length) = offs cs i + offs cs i + c.length by omega]
        exact hW1')
    (by rw [hW1l, a1, hI.wwl, hWW]; simp only [List.length_reverse]; omega)
    (by rw [v1 _ (by omega)]; simp [hρ1]; omega)
    (by rw [v1 _ (by omega)]; simp [hρ1, o2, o3, o4, o5, o6, o7, o8, h1'])
    (by rw [v1 _ (by omega)]; simp [hρ1]) (by rw [v1 _ (by omega)]; simp [hρ1, ← ho])
    (by rw [v1 _ (by omega)]; simp [hρ1])
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by simp; omega)
    (by rw [b1 RD2 (Ne.symm (of_eq_false h12)) (of_eq_false h2WW) (Ne.symm (of_eq_false hW2)),
      hI.rd2l, hRD2]; omega)
    (by rw [hW1l, a1, hI.wwl, hWW]; omega)
    (by simp [hu1, hρ1, hI.used]; omega)).mono ?_
  rintro k2 τ2 ⟨x2, hx2, hk2, hR2', hR2l, hW2', hW2l, hK2, hl2, hu2⟩
  rw [List.length_reverse] at hk2 hR2' hW2'
  have b2 : ∀ X, X ≠ RD2 → X ≠ WW → X ≠ W → τ2.arr X = τ1.arr X := fun X a b c' =>
    hK2.arr X (by rintro (h | h | h) <;> contradiction)
  have v2 : ∀ y, ¬ (V + 10 ≤ y ∧ y ≤ V + 10 + 7) → τ2.var y = ρ1.var y :=
    fun y hy => (hK2.var y hy).trans (v1 y hy)
  have hWO2 : τ2.arr WOFF = ρ.arr WOFF := by
    rw [b2 WOFF (Ne.symm (of_eq_false h2WO)) (Ne.symm (of_eq_false hWWWO))
      (Ne.symm (of_eq_false hWWO)), b1 WOFF (Ne.symm (of_eq_false h1WO))
      (Ne.symm (of_eq_false hWWWO)) (Ne.symm (of_eq_false hWWO))]
  have eV2 : τ2.var V = i := by rw [v2 V (by omega)]; simp [hρ1, hV]
  have e12 : τ2.var one = 1 := by
    rw [v2 one (by omega)]; simp [hρ1, o2, o3, o4, o5, o6, o7, o8, h1']
  have e82 : τ2.var (V + 8) = offs cs i + (o + c.length) := by rw [v2 _ (by omega)]; simp [hρ1]
  have e42 : τ2.var (V + 4) = o + c.length := by rw [v2 _ (by omega)]; simp [hρ1]
  have hWOl : (ρ.arr WOFF).length = 2 * cs.length + 1 := by rw [hI.woffl, hWOFF]
  have q9 : (V = V + 9) = False := eq_false (by omega)
  have q7 : (V + 4 = V + 7) = False := eq_false (by omega)
  have q97 : (V + 9 = V + 7) = False := eq_false (by omega)
  have q79 : (V + 7 = V + 9) = False := eq_false (by omega)
  have q49 : (V + 4 = V + 9) = False := eq_false (by omega)
  have q89 : (V + 8 = V + 9) = False := eq_false (by omega)
  wp_simp [wordsPost, eV2, e12, e82, e42, hWO2, q9, q7, q97, q79, q49, q89, hWOl,
    (show (one = V + 9) = False from eq_false (by omega)),
    (show (one = V + 7) = False from eq_false (by omega))]
  have ecost : 2 * cS * (len cs i + 1) = cS * (c.length + 1) + cS * (c.length + 1) := by
    rw [hlen]; ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have r1 : τ2.arr RD1 = τ1.arr RD1 :=
    b2 RD1 (of_eq_false h12) (of_eq_false h1WW) (Ne.symm (of_eq_false hW1))
  have hc1 : rotR rk c = c.rotate x1 := by rw [rotR, lrot_eq hx1]
  have hc2 : rotR rk c.reverse = c.reverse.rotate x2 := by rw [rotR, lrot_eq hx2]
  have htk := CycWords.take_succ_of_lt hi
  have hwf : wfam rk (cs.take (i + 1)) = wfam rk (cs.take i) ++ wpair rk c := by
    rw [htk, wfam, List.flatMap_append, List.flatMap_singleton]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false h1WO, ↓reduceIte, r1, he]
    rw [hR1', htk, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← hc, hc1]
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false h2WO, ↓reduceIte, he]
    rw [hR2', htk, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← hc, hc2]
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false hWWWO, ↓reduceIte, he]
    rw [show 2 * (o + c.length) = offs cs i + (o + c.length) + c.length by omega, hW2', hwf,
      List.flatten_append]
    simp [wpair, hc1, hc2, List.map_rotate]
  · simp only [HState.setArr_arr, ↓reduceIte]
    rw [show 2 * (i + 1) + 1 = i + i + 1 + 1 + 1 by ring, take_set_succ (by simp; omega),
      take_set_succ (by omega), show i + i + 1 = 2 * i + 1 by ring, hI.woff,
      tab_succ (2 * i + 1 + 1), tab_succ (2 * i + 1), CycWords.offs_wfam_odd rk hi,
      show 2 * i + 1 + 1 = 2 * (i + 1) by ring, CycWords.offs_wfam_even rk (by omega), he, hlen,
      show offs cs i + (o + c.length) = 2 * offs cs i + c.length by omega,
      show o + c.length + (o + c.length) = 2 * (o + c.length) by omega]
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false h1WO, ↓reduceIte, r1, hR1l,
      a1, hI.rd1l]
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false h2WO, ↓reduceIte, hR2l,
      b1 RD2 (Ne.symm (of_eq_false h12)) (of_eq_false h2WW) (Ne.symm (of_eq_false hW2)),
      hI.rd2l]
  · simp only [HState.setArr_arr, HState.setVar_arr, of_eq_false hWWWO, ↓reduceIte, hW2l,
      hW1l, a1, hI.wwl]
  · simp only [HState.setArr_arr, ↓reduceIte, List.length_set, hI.woffl]
  · have kw : ∀ y, V + 2 ≤ y → y ≤ V + 17 → V ≤ y ∧ y ≤ V + 17 := fun y h h' => ⟨by omega, h'⟩
    have K1 : Keeps (fun y => V ≤ y ∧ y ≤ V + 17)
        (fun X => X = RD1 ∨ X = RD2 ∨ X = WW ∨ X = WOFF ∨ X = W) σ ρ1 := by
      rw [hρ1]
      exact ((((((hI.keeps.setVar (kw (V + 2) le_rfl (by omega)) _).setVar
        (kw (V + 3) (by omega) (by omega)) _).setVar (kw (V + 4) (by omega) (by omega)) _).setVar
        (kw (V + 5) (by omega) (by omega)) _).setVar (kw (V + 6) (by omega) (by omega)) _).setVar
        (kw (V + 7) (by omega) (by omega)) _).setVar (kw (V + 8) (by omega) (by omega)) _
    have K2 := K1.trans (hK1.mono (fun y h => ⟨by omega, by omega⟩) fun X h => by
      rcases h with h | h | h <;> simp [h])
    have K3 := K2.trans (hK2.mono (fun y h => ⟨by omega, by omega⟩) fun X h => by
      rcases h with h | h | h <;> simp [h])
    exact (((((K3.setVar (kw (V + 9) (by omega) (by omega)) _).setVar
      (kw (V + 9) (by omega) (by omega)) _).setArr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _).setVar
      (kw (V + 9) (by omega) (by omega)) _).setVar (kw (V + 7) (by omega) (by omega)) _).setArr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _
  · simp [hl2, hl1, hρ1, hI.live]
  · rw [HState.used_setArr _ (by simp), HState.used_setVar, HState.used_setVar,
      HState.used_setArr _ (by simp [hWO2]), HState.used_setVar, HState.used_setVar, hu2, hu1]
    simp [hρ1, hI.used]

theorem WordsAt.setVar {V RD1 RD2 WW WOFF W : ℕ} {rk : ℕ → ℕ} {cs : List (List ℕ)}
    {σ ρ : HState} {i x : ℕ} (h : WordsAt V RD1 RD2 WW WOFF W rk cs σ i ρ)
    (hx : V ≤ x ∧ x ≤ V + 17) (v : ℕ) : WordsAt V RD1 RD2 WW WOFF W rk cs σ i (ρ.setVar x v) :=
  ⟨by simpa using h.rd1, by simpa using h.rd2, by simpa using h.ww, by simpa using h.woff,
    by simpa using h.rd1l, by simpa using h.rd2l, by simpa using h.wwl, by simpa using h.woffl,
    h.keeps.setVar hx v, by simpa using h.live, by simpa using h.used⟩

theorem CycWords.sum_len : ∀ cs : List (List ℕ),
    ∑ i ∈ range cs.length, len cs i = cs.flatten.length
  | [] => by simp
  | c :: cs => by
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, List.length_append,
      ← CycWords.sum_len cs]
    simp [len, add_comm]

set_option maxHeartbeats 1000000 in
/-- **The contract of the loop of the words**: the rotated readings, the candidate words and
their offsets. -/
theorem wordsProg_wp {NC : ℕ} (hS : External.ShiloachSpec cS S)
    (hd : [CYC, RK, W, RD1, RD2, WW, WOFF, COFF].Nodup)
    (hCYC : (σ.arr CYC).take cs.flatten.length = cs.flatten) (hCYCl : (σ.arr CYC).length = n)
    (hCOFF : (σ.arr COFF).take (cs.length + 1) = tab (cs.length + 1) (offs cs))
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ ∀ v ∈ c, v < n) (hP : cs.flatten.length ≤ n)
    (hRK : σ.arr RK = tab n rk) (hWl : W ∉ σ.live)
    (hRD1 : (σ.arr RD1).length = cs.flatten.length)
    (hRD2 : (σ.arr RD2).length = cs.flatten.length)
    (hWW : (σ.arr WW).length = 2 * cs.flatten.length)
    (hWOFF : (σ.arr WOFF).length = 2 * cs.length + 1) (hWO0 : (σ.arr WOFF).take 1 = [0])
    (hNC : σ.var NC = cs.length) (h1 : σ.var one = 1)
    (hvars : ∀ y ∈ [NC, one], y < V ∨ V + 17 < y) (hw : 4 * n + 4 < 2 ^ w)
    (hcap : σ.used + n + cS * (n + 1) < 2 ^ w) :
    WP w (wordsProg cS S V NC one COFF CYC RK W RD1 RD2 WW WOFF) (fun k τ =>
      k ≤ 2 * cS * (cs.flatten.length + cs.length) +
        cs.length * (2 * Machine.Program.regBound S + 43) + 40 * cs.flatten.length + 3 ∧
      τ.arr RD1 = (cs.map (rotR rk)).flatten ∧
      τ.arr RD2 = (cs.map fun c => rotR rk c.reverse).flatten ∧
      τ.arr WW = (wfam rk cs).flatten ∧
      τ.arr WOFF = tab (2 * cs.length + 1) (offs (wfam rk cs)) ∧
      Keeps (fun y => V ≤ y ∧ y ≤ V + 17)
        (fun X => X = RD1 ∨ X = RD2 ∨ X = WW ∨ X = WOFF ∨ X = W) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have hCn : cs.length ≤ n :=
    le_trans (CycScanM.length_le_flatten fun c hc => (hcs c hc).1) hP
  have hA : ∀ y, (cycWordsBody cS S V one COFF CYC RK W RD1 RD2 WW WOFF).Assigns y →
      V + 2 ≤ y ∧ y ≤ V + 17 := by
    intro y hy
    simp only [cycWordsBody, wordsPre, wordsPost, rotProg, rotFill, rotCopy, forLoop, Stmt.Assigns,
      or_false, false_or] at hy
    omega
  refine forLoop_wp cs.length (fun i ρ => WordsAt V RD1 RD2 WW WOFF W rk cs σ i ρ)
    (fun i => 2 * cS * (len cs i + 1) + 2 * Machine.Program.regBound S + 40 * len cs i + 40)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by have := hA V h; omega) (fun h => by have := hA NC h; omega)
    (fun h => by have := hA one h; omega) hNC h1 (by omega)
    (fun i ρ v h => h.setVar ⟨le_rfl, by omega⟩ v) (fun i ρ v h => h.setVar ⟨by omega, by omega⟩ v)
    ⟨by simp [offs], by simp [offs], by simp [offs, wfam], by simpa [offs, tab] using hWO0, rfl,
      rfl, rfl, rfl, Keeps.refl σ, rfl, rfl⟩
    (fun i ρ hi hI hV _ _ => cycWordsBody_wp hS hd hCYC hCYCl hCOFF hcs hP hRK hWl hRD1 hRD2 hWW
      hWOFF h1 (by omega) hw hcap hi hI hV) ?_
  rintro k τ hk hI - - - -
  have hsum : ∑ i ∈ range cs.length,
      (2 * cS * (len cs i + 1) + 2 * Machine.Program.regBound S + 40 * len cs i + 40 + 3) =
      2 * cS * (cs.flatten.length + cs.length) +
        cs.length * (2 * Machine.Program.regBound S + 43) + 40 * cs.flatten.length := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, CycWords.sum_len]
    ring
  have hoffs := offs_length (ls := cs)
  refine ⟨by omega, ?_, ?_, ?_, ?_, hI.keeps, hI.live, hI.used⟩
  · rw [← List.take_of_length_le (le_of_eq (hI.rd1l.trans hRD1)), ← hoffs, hI.rd1,
      List.take_of_length_le le_rfl]
  · rw [← List.take_of_length_le (le_of_eq (hI.rd2l.trans hRD2)), ← hoffs, hI.rd2,
      List.take_of_length_le le_rfl]
  · rw [← List.take_of_length_le (le_of_eq (hI.wwl.trans hWW)), ← hoffs, hI.ww,
      List.take_of_length_le le_rfl]
  · rw [← List.take_of_length_le (le_of_eq (hI.woffl.trans hWOFF)), hI.woff]

end Body

end GraphLinear.KernelMachine
