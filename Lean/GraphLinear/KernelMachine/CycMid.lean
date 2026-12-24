import GraphLinear.KernelMachine.CycTail
import GraphLinear.Structured.IncidenceSpec

/-!
# The readings, their rotations and the output of the block

`cycMid cS S t a` runs once the children lists of the decoration forest are in the scratch
arrays `a + 1103` (block ends) and `a + 1104` (children): it allocates the stack and the arrays of
the scan, reads the pure cycles (`scanProg`), allocates the arrays of the rotated readings and of
their words, computes them (`wordsProg`, two calls of Shiloach's routine per reading) and ends with
`cycTail`. The output array `a + 1035` then holds `cycOut` (`cycMid_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Routines Decomp Kernel

/-- The rotations of the readings and the end of the block. -/
def cycMidC (cS : ℕ) (S : Machine.Program) (t a : ℕ) : Stmt :=
  .seq (wordsProg cS S (t + 2980) (t + 2949) (t + 4) (a + 1109) (a + 1107) (a + 1022) (a + 1117)
    (a + 1110) (a + 1111) (a + 1112) (a + 1113)) <|
  cycTail t a

/-- The scan, the sizes and the arrays of the rotations, then `cycMidC`. -/
def cycMidB (cS : ℕ) (S : Machine.Program) (t a : ℕ) : Stmt :=
  .seq (scanProg (t + 2940) t (t + 4) (t + 2901) (a + 1003) (a + 1107) (a + 1108) (a + 1109)
    (a + 2) (a + 3) (a + 1000)) <|
  .seq (.alu .add (t + 2970) (t + 2948) (t + 2948)) <|
  .seq (.alu .add (t + 2971) (t + 2949) (t + 2949)) <|
  .seq (.alu .add (t + 2972) (t + 2971) (t + 4)) <|
  .scope (a + 1110) (t + 2948) <| .scope (a + 1111) (t + 2948) <|
  .scope (a + 1112) (t + 2970) <| .scope (a + 1113) (t + 2972) <|
  cycMidC cS S t a

/-- **The readings, their rotations and the output of the block.** -/
def cycMid (cS : ℕ) (S : Machine.Program) (t a : ℕ) : Stmt :=
  .scope (a + 1105) t <| .scope (a + 1107) t <| .scope (a + 1108) t <|
  .seq (.alu .add (t + 2973) t (t + 4)) <| .scope (a + 1109) (t + 2973) <|
  cycMidB cS S t a

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {w : ℕ}

set_option maxHeartbeats 4000000 in
/-- The rotations of the readings and the end of the block, from the state in which the arrays
of the rotated readings and of their words are allocated. -/
theorem cycMidC_wp {cS : ℕ} {S : Machine.Program} (hS : External.ShiloachSpec cS S)
    {t a n : ℕ} {cs : List (List ℕ)} {rk : ℕ → ℕ} {K Tr : ℕ → List ℕ} {D : ℕ → Prop}
    {L E : List ℕ} {ρ : HState}
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ ∀ v ∈ c, v < n ∧ rk v < n ∧ D v)
    (hP : cs.flatten.length ≤ n) (hC : cs.length ≤ n)
    (hK : ChildTab K L E D) (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr)
    (hTrl : ∀ c ∈ cs, ∀ v ∈ c, (Tr v).length ≤ n)
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (hNC : ρ.var (t + 2949) = cs.length)
    (h70 : ρ.var (t + 2970) = 2 * cs.flatten.length) (h71 : ρ.var (t + 2971) = 2 * cs.length)
    (aCY : (ρ.arr (a + 1107)).take cs.flatten.length = cs.flatten)
    (aCYl : (ρ.arr (a + 1107)).length = n)
    (aCO : (ρ.arr (a + 1109)).take (cs.length + 1) = tab (cs.length + 1) (offs cs))
    (aCOl : (ρ.arr (a + 1109)).length = n + 1)
    (aRK : ρ.arr (a + 1022) = tab n rk)
    (aR1 : (ρ.arr (a + 1110)).length = cs.flatten.length)
    (aR2 : (ρ.arr (a + 1111)).length = cs.flatten.length)
    (aWW : (ρ.arr (a + 1112)).length = 2 * cs.flatten.length)
    (aWO : (ρ.arr (a + 1113)).length = 2 * cs.length + 1)
    (aWO0 : (ρ.arr (a + 1113)).take 1 = [0])
    (aCH : ρ.arr (a + 1104) = L) (aEN : ρ.arr (a + 1103) = E)
    (aSTK : (ρ.arr (a + 1105)).length = n) (hSl : a + 1105 ∈ ρ.live)
    (aOUTn : (ρ.arr (a + 1035)).length ≤ n)
    (aOUT : (ρ.arr (a + 1035)).length =
      (outPref (pickOf rk cs) (cs.map (rotR rk)) (cs.map fun c => rotR rk c.reverse) Tr
        (cycOrder (chosenWords rk cs)) cs.length).length)
    (hLE : L.length + E.length ≤ 2 * n + 1)
    (hl : ∀ i, 1114 ≤ i → i ≤ 1219 → a + i ∉ ρ.live)
    (hcap : ρ.used + 200 * n + 200 + cS * (n + 1) < 2 ^ w) (hw : 8 * n + 10 < 2 ^ w) :
    WP w (cycMidC cS S t a) (fun c τ =>
      c ≤ 2 * cS * (cs.flatten.length + cs.length) +
        cs.length * (2 * Machine.Program.regBound S) + 1100 * n + 1100 ∧
      τ.arr (a + 1035) = outPref (pickOf rk cs) (cs.map (rotR rk))
        (cs.map fun c => rotR rk c.reverse) Tr (cycOrder (chosenWords rk cs)) cs.length) ρ := by
  have hcs' : ∀ c ∈ cs, c ≠ [] ∧ ∀ v ∈ c, v < n := fun c hc =>
    ⟨(hcs c hc).1, fun v hv => ((hcs c hc).2 v hv).1⟩
  rw [cycMidC, wp_seq]
  refine (wordsProg_wp (V := t + 2980) (NC := t + 2949) (one := t + 4) (COFF := a + 1109)
    (CYC := a + 1107) (RK := a + 1022) (W := a + 1117) (RD1 := a + 1110) (RD2 := a + 1111)
    (WW := a + 1112) (WOFF := a + 1113) (n := n) (rk := rk) (cs := cs) (σ := ρ) hS (by simp)
    aCY aCYl aCO hcs' hP aRK (hl 1117 (by omega) (by omega)) aR1 aR2 aWW aWO aWO0 hNC h1
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> omega) (by omega) (by omega)).mono ?_
  rintro c1 τ1 ⟨hc1, hR1, hR2, hWW, hWO, hK1, hl1, hu1⟩
  have v1 : ∀ x, ¬ (t + 2980 ≤ x ∧ x ≤ t + 2980 + 17) → τ1.var x = ρ.var x :=
    fun x hx => hK1.var x hx
  have r1 : ∀ i, i < 1110 ∨ 1113 < i ∧ i ≠ 1117 → τ1.arr (a + i) = ρ.arr (a + i) := fun i hi =>
    hK1.arr _ (by rintro (h | h | h | h | h) <;> omega)
  refine (cycTail_wp (K := K) (D := D) (L := L) (E := E) (ρ := τ1) hcs hP hC hK hTr hTrl
    (by rw [v1 _ (by omega), hn]) (by rw [v1 _ (by omega), h1]) (by rw [v1 _ (by omega), hNC])
    (by rw [v1 _ (by omega), h70]) (by rw [v1 _ (by omega), h71]) hWW hWO
    (by rw [r1 1109 (by omega)]; exact aCO) (by rw [r1 1109 (by omega)]; exact aCOl) hR1 hR2
    (by rw [r1 1104 (by omega)]; exact aCH) (by rw [r1 1103 (by omega)]; exact aEN)
    (by rw [r1 1105 (by omega)]; exact aSTK) (by rw [hl1]; exact hSl)
    (by rw [r1 1035 (by omega)]; exact aOUTn) (by rw [r1 1035 (by omega)]; exact aOUT) hLE
    (fun i h h' => by rw [hl1]; exact hl i h h') (by rw [hu1]; omega) hw).mono ?_
  rintro c2 τ2 ⟨hc2, hO⟩
  refine ⟨?_, hO⟩
  have e : cs.length * (2 * Machine.Program.regBound S + 43) =
      cs.length * (2 * Machine.Program.regBound S) + 43 * cs.length := by ring
  omega

end GraphLinear.KernelMachine
