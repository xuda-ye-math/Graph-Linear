import GraphLinear.External.Hypotheses
import GraphLinear.KernelMachine.CycDfs
import GraphLinear.Structured.ForLoop

/-!
# The least rotation of the word of a reading

`rotProg cS S U one LEN S0 OD DST CYC RK W RD WW op` handles one reading `c` of length `len`
(the variable `LEN`) stored in `CYC` at the indices `s0 op j` (`op` is `add` for a reading in the
order of `CYC` from `s0 = o`, `sub` for the reversed reading from `s0 = e - 1`). It allocates the
word `W` of the ranks `RK` of the reading, calls Shiloach's routine `S` on it (the most recent
array) for the least start `x` of a least rotation, and writes the rotated reading `c.rotate x`
into `RD` from the position `o` (the variable `OD`) and the rotated word into `WW` from the
position `dst` (the variable `DST`). The cost is at most
`cS (len + 1) + regBound S + 20 len + 10` (`rotProg_wp`).
-/

namespace GraphLinear.KernelMachine

open Structured Routines CycDfs

/-- One round of the filling of the word: `W[j] := RK[CYC[s0 op j]]`. -/
def rotFill (U S0 CYC RK W : ℕ) (op : Machine.AluOp) : Stmt :=
  .seq (.alu op (U + 2) S0 U) <| .seq (.load (U + 3) CYC (U + 2)) <|
  .seq (.load (U + 4) RK (U + 3)) (.store W U (U + 4))

/-- One round of the copy of the rotation: with `m = (x + j) mod len`,
`RD[o + j] := CYC[s0 op m]` and `WW[dst + j] := W[m]`. -/
def rotCopy (U LEN S0 OD DST CYC W RD WW : ℕ) (op : Machine.AluOp) : Stmt :=
  .seq (.alu .add (U + 6) (U + 5) U) <| .seq (.alu .mod (U + 6) (U + 6) LEN) <|
  .seq (.alu op (U + 2) S0 (U + 6)) <| .seq (.load (U + 3) CYC (U + 2)) <|
  .seq (.alu .add (U + 7) OD U) <| .seq (.store RD (U + 7) (U + 3)) <|
  .seq (.load (U + 4) W (U + 6)) <| .seq (.alu .add (U + 7) DST U) (.store WW (U + 7) (U + 4))

/-- **The least rotation of a reading** (variables `U, …, U + 7`). -/
def rotProg (cS : ℕ) (S : Machine.Program) (U one LEN S0 OD DST CYC RK W RD WW : ℕ)
    (op : Machine.AluOp) : Stmt :=
  .scope W LEN <| .seq (forLoop U LEN (U + 1) one (rotFill U S0 CYC RK W op)) <|
    .seq (.rotCall cS S (U + 5) W) <|
      forLoop U LEN (U + 1) one (rotCopy U LEN S0 OD DST CYC W RD WW op)

variable {w : ℕ}

section Fill

variable {U one LEN S0 CYC RK W : ℕ} {op : Machine.AluOp} {n s0 : ℕ} {rk : ℕ → ℕ}
  {c : List ℕ} {ρ₀ : HState}

/-- The filling of the word of the ranks of the reading. -/
theorem rotFill_wp (hWC : W ≠ CYC) (hWR : W ≠ RK)
    (hc : ∀ j < c.length, op.eval s0 j < (ρ₀.arr CYC).length ∧
      (ρ₀.arr CYC)[op.eval s0 j]?.getD 0 = c.getD j 0)
    (hcn : ∀ v ∈ c, v < n) (hRK : ρ₀.arr RK = tab n rk)
    (hCw : (ρ₀.arr CYC).length < 2 ^ w) (hW : ρ₀.arr W = List.replicate c.length 0)
    (hL : ρ₀.var LEN = c.length) (h1 : ρ₀.var one = 1) (hS0 : ρ₀.var S0 = s0)
    (hvars : ∀ x ∈ [one, LEN, S0], x < U ∨ U + 7 < x) (hlw : c.length + 1 < 2 ^ w) :
    WP w (forLoop U LEN (U + 1) one (rotFill U S0 CYC RK W op)) (fun k τ =>
      k ≤ 7 * c.length + 3 ∧ τ.arr W = c.map rk ∧
      Keeps (fun x => U ≤ x ∧ x ≤ U + 7) (· = W) ρ₀ τ ∧ τ.live = ρ₀.live ∧
      τ.used = ρ₀.used) ρ₀ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have hA : ∀ x, (rotFill U S0 CYC RK W op).Assigns x → U + 2 ≤ x ∧ x ≤ U + 4 := by
    intro x hx
    simp only [rotFill, Stmt.Assigns, or_false] at hx
    omega
  refine forLoop_wp_const c.length (fun j ρ => (ρ.arr W).take j = (c.map rk).take j ∧
      (ρ.arr W).length = c.length ∧ Keeps (fun x => U ≤ x ∧ x ≤ U + 7) (· = W) ρ₀ ρ ∧
      ρ.live = ρ₀.live ∧ ρ.used = ρ₀.used) 4 (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun h => by have := hA U h; omega) (fun h => by have := hA LEN h; omega)
    (fun h => by have := hA one h; omega) hL h1 hlw
    (fun j ρ v ⟨h1, h2, h3, h4, h5⟩ => ⟨by simpa using h1, by simpa using h2,
      h3.setVar (by omega) v, by simpa using h4, by simpa using h5⟩)
    (fun j ρ v ⟨h1, h2, h3, h4, h5⟩ => ⟨by simpa using h1, by simpa using h2,
      h3.setVar (by omega) v, by simpa using h4, by simpa using h5⟩)
    ⟨by simp, by simp [hW], Keeps.refl _, rfl, rfl⟩ ?_ ?_
  · rintro j ρ hj ⟨hWj, hWl, hK, hlv, hu⟩ hi _ _
    have hS0' : ρ.var S0 = s0 := by rw [hK.var S0 (by omega), hS0]
    have hC' : ρ.arr CYC = ρ₀.arr CYC := hK.arr CYC (Ne.symm hWC)
    have hR' : ρ.arr RK = tab n rk := by rw [hK.arr RK (Ne.symm hWR), hRK]
    obtain ⟨hlt, hval⟩ := hc j hj
    simp only [Machine.AluOp.eval] at hlt hval
    have hcj : c.getD j 0 = c[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hcjn : c[j] < n := hcn _ (List.getElem_mem hj)
    have d : U ≠ U + 2 ∧ U ≠ U + 3 ∧ U ≠ U + 4 ∧ S0 ≠ U + 2 ∧ U + 2 ≠ U + 3 ∧
        U + 3 ≠ U + 4 ∧ U + 2 ≠ U + 4 := by omega
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := d
    wp_simp [rotFill, hi, hS0', hC', hval, hcj, hR', getD_tab rk hcjn, d1, d2, d3, d4, d5,
      d6, d7, hWl]
    refine ⟨by omega, hlt, by simpa using hcjn, hj, le_rfl, ?_, ?_⟩
    · rw [take_set_succ (by omega), hWj, List.take_add_one, List.getElem?_map,
        List.getElem?_eq_getElem hj]
      rfl
    · refine ⟨(((hK.setVar (x := U + 2) ⟨by omega, by omega⟩ _).setVar (x := U + 3)
        ⟨by omega, by omega⟩ _).setVar (x := U + 4) ⟨by omega, by omega⟩ _).setArr rfl _,
        hlv, ?_⟩
      rw [HState.used_setArr _ (by simp)]
      simpa using hu
  · rintro k ρ hk ⟨hWj, hWl, hK, hlv, hu⟩ - - - -
    refine ⟨by omega, ?_, hK, hlv, hu⟩
    rw [← List.take_of_length_le (le_of_eq hWl), hWj, List.take_of_length_le (by simp)]

end Fill

section Copy

variable {U one LEN S0 OD DST CYC W RD WW : ℕ} {op : Machine.AluOp} {s0 x o dst : ℕ}
  {rk : ℕ → ℕ} {c A B : List ℕ} {ρ₀ : HState}

set_option maxHeartbeats 1000000 in
/-- The copy of the rotated reading and of the rotated word. -/
theorem rotCopy_wp (hd : [CYC, W, RD, WW].Nodup)
    (hc : ∀ j < c.length, op.eval s0 j < (ρ₀.arr CYC).length ∧
      (ρ₀.arr CYC)[op.eval s0 j]?.getD 0 = c.getD j 0)
    (hCw : (ρ₀.arr CYC).length < 2 ^ w) (hW : ρ₀.arr W = c.map rk) (hx : x < c.length)
    (hRD : (ρ₀.arr RD).take o = A) (hRDl : o + c.length ≤ (ρ₀.arr RD).length)
    (hWW : (ρ₀.arr WW).take dst = B) (hWWl : dst + c.length ≤ (ρ₀.arr WW).length)
    (hL : ρ₀.var LEN = c.length) (h1 : ρ₀.var one = 1) (hS0 : ρ₀.var S0 = s0)
    (hOD : ρ₀.var OD = o) (hDST : ρ₀.var DST = dst) (hX : ρ₀.var (U + 5) = x)
    (hvars : ∀ y ∈ [one, LEN, S0, OD, DST], y < U ∨ U + 7 < y)
    (hlw : 2 * c.length + 1 < 2 ^ w) (hRw : (ρ₀.arr RD).length < 2 ^ w)
    (hWw : (ρ₀.arr WW).length < 2 ^ w) :
    WP w (forLoop U LEN (U + 1) one (rotCopy U LEN S0 OD DST CYC W RD WW op)) (fun k τ =>
      k ≤ 12 * c.length + 3 ∧ (τ.arr RD).take (o + c.length) = A ++ c.rotate x ∧
      (τ.arr RD).length = (ρ₀.arr RD).length ∧
      (τ.arr WW).take (dst + c.length) = B ++ (c.map rk).rotate x ∧
      (τ.arr WW).length = (ρ₀.arr WW).length ∧
      Keeps (fun y => U ≤ y ∧ y ≤ U + 7) (fun X => X = RD ∨ X = WW) ρ₀ τ ∧
      τ.live = ρ₀.live ∧ τ.used = ρ₀.used) ρ₀ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hCW, hCR, hCWW⟩, ⟨hWR, hWWW⟩, hRW, -⟩ := hd
  have hA : ∀ y, (rotCopy U LEN S0 OD DST CYC W RD WW op).Assigns y →
      U + 2 ≤ y ∧ y ≤ U + 7 := by
    intro y hy
    simp only [rotCopy, Stmt.Assigns, or_false, false_or] at hy
    omega
  set L := c.length with hLdef
  have hL0 : 0 < L := by omega
  refine forLoop_wp_const L (fun j ρ => (ρ.arr RD).take (o + j) = A ++ (c.rotate x).take j ∧
      (ρ.arr RD).length = (ρ₀.arr RD).length ∧
      (ρ.arr WW).take (dst + j) = B ++ ((c.map rk).rotate x).take j ∧
      (ρ.arr WW).length = (ρ₀.arr WW).length ∧
      Keeps (fun y => U ≤ y ∧ y ≤ U + 7) (fun X => X = RD ∨ X = WW) ρ₀ ρ ∧
      ρ.live = ρ₀.live ∧ ρ.used = ρ₀.used ∧ ρ.var (U + 5) = x) 9 (by omega) (by omega)
    (by omega) (by omega)
    (by omega) (fun h => by have := hA U h; omega) (fun h => by have := hA LEN h; omega)
    (fun h => by have := hA one h; omega) hL h1 (by omega)
    (fun j ρ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4, h5.setVar (x := U) ⟨le_rfl, by omega⟩ v,
      by simpa using h6, by simpa using h7, by simpa using h8⟩)
    (fun j ρ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4, h5.setVar (x := U + 1) ⟨by omega, by omega⟩ v,
      by simpa using h6, by simpa using h7, by simpa using h8⟩)
    ⟨by simp [hRD], rfl, by simp [hWW], rfl, Keeps.refl _, rfl, rfl, hX⟩ ?_ ?_
  · rintro j ρ hj ⟨hRj, hRl, hWj, hWl, hK, hlv, hu, hX'⟩ hi _ _
    have hS0' : ρ.var S0 = s0 := by rw [hK.var S0 (by omega), hS0]
    have hL' : ρ.var LEN = L := by rw [hK.var LEN (by omega), hL]
    have hOD' : ρ.var OD = o := by rw [hK.var OD (by omega), hOD]
    have hDST' : ρ.var DST = dst := by rw [hK.var DST (by omega), hDST]
    have h1' : ρ.var one = 1 := by rw [hK.var one (by omega), h1]
    have hC' : ρ.arr CYC = ρ₀.arr CYC := hK.arr CYC (by tauto)
    have hW' : ρ.arr W = c.map rk := by rw [hK.arr W (by tauto), hW]
    set m := (x + j) % L with hm
    have hmL : m < L := Nat.mod_lt _ hL0
    obtain ⟨hlt, hval⟩ := hc m hmL
    simp only [Machine.AluOp.eval] at hlt hval
    have hcm : c.getD m 0 = c[m] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmL]; rfl
    have hWm : (c.map rk)[m]?.getD 0 = rk c[m] := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hmL]; rfl
    have d : U ≠ U + 2 ∧ U ≠ U + 3 ∧ U ≠ U + 4 ∧ U ≠ U + 6 ∧ U ≠ U + 7 ∧ U + 5 ≠ U + 6 ∧
        U + 5 ≠ U + 2 ∧ U + 5 ≠ U + 3 ∧ U + 5 ≠ U + 4 ∧ U + 5 ≠ U + 7 ∧ U + 6 ≠ U + 2 ∧
        U + 6 ≠ U + 3 ∧ U + 6 ≠ U + 4 ∧ U + 6 ≠ U + 7 ∧ U + 2 ≠ U + 3 ∧ U + 3 ≠ U + 4 ∧
        U + 3 ≠ U + 7 ∧ U + 4 ≠ U + 7 ∧ S0 ≠ U + 6 ∧ OD ≠ U + 6 ∧ OD ≠ U + 2 ∧
        OD ≠ U + 3 ∧ DST ≠ U + 6 ∧ DST ≠ U + 2 ∧ DST ≠ U + 3 ∧ DST ≠ U + 4 ∧
        DST ≠ U + 7 ∧ LEN ≠ U + 6 := by omega
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
      d19, d20, d21, d22, d23, d24, d25, d26, d27, d28⟩ := d
    wp_simp [rotCopy, hi, hS0', hL', hOD', hDST', hX', hC', hW', ← hm, hval, hcm, hWm, hRW,
      Ne.symm hRW, hWR, hWWW, Ne.symm hWR, Ne.symm hWWW, d1, d2, d3, d4, d5, d6, d7, d8, d9,
      d10, d11, d12, d13,
      d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, hRl, hWl]
    refine ⟨by omega, by omega, by omega, hlt, by omega, by omega, by simpa using hmL, by omega,
      by omega, le_rfl, ?_, ?_, ?_⟩
    · rw [show o + (j + 1) = o + j + 1 by omega, take_set_succ (by omega), hRj,
        List.take_add_one, List.getElem?_rotate (by omega),
        Nat.add_comm j x, ← hm, List.getElem?_eq_getElem hmL, List.append_assoc]
      rfl
    · rw [show dst + (j + 1) = dst + j + 1 by omega, take_set_succ (by omega), hWj,
        List.take_add_one, List.getElem?_rotate (by simp; omega),
        List.length_map, Nat.add_comm j x, ← hm, List.getElem?_map, List.getElem?_eq_getElem hmL,
        List.append_assoc]
      rfl
    · have kv : ∀ y, U + 2 ≤ y → y ≤ U + 7 → U ≤ y ∧ y ≤ U + 7 := fun y h1 h2 => ⟨by omega, h2⟩
      refine ⟨((((((((hK.setVar (kv (U + 6) (by omega) (by omega)) _).setVar
        (kv (U + 6) (by omega) (by omega)) _).setVar (kv (U + 2) le_rfl (by omega)) _).setVar
        (kv (U + 3) (by omega) (by omega)) _).setVar (kv (U + 7) (by omega) le_rfl) _).setArr
        (Or.inl rfl) _).setVar (kv (U + 4) (by omega) (by omega)) _).setVar
        (kv (U + 7) (by omega) le_rfl) _).setArr (Or.inr rfl) _, by simpa using hlv, ?_⟩
      rw [HState.used_setArr _ (by simp [Ne.symm hRW])]
      simp only [HState.used_setVar]
      rw [HState.used_setArr _ (by simp)]
      simpa using hu
  · rintro k ρ hk ⟨hRj, hRl, hWj, hWl, hK, hlv, hu, -⟩ - - - -
    refine ⟨by omega, ?_, hRl, ?_, hWl, hK, hlv, hu⟩
    · rw [hRj, List.take_of_length_le (by simp [hLdef])]
    · rw [hWj, List.take_of_length_le (by simp [hLdef])]

end Copy

section Main

variable {cS : ℕ} {S : Machine.Program} {U one LEN S0 OD DST CYC RK W RD WW : ℕ}
  {op : Machine.AluOp} {n s0 o dst : ℕ} {rk : ℕ → ℕ} {c A B : List ℕ} {σ : HState}

set_option maxHeartbeats 1000000 in
/-- **The contract of the least rotation of a reading.** -/
theorem rotProg_wp (hS : External.ShiloachSpec cS S) (hd : [CYC, RK, W, RD, WW].Nodup)
    (hc : ∀ j < c.length, op.eval s0 j < (σ.arr CYC).length ∧
      (σ.arr CYC)[op.eval s0 j]?.getD 0 = c.getD j 0)
    (hcn : ∀ v ∈ c, v < n) (hRK : σ.arr RK = tab n rk) (hc0 : c ≠ [])
    (hCw : (σ.arr CYC).length < 2 ^ w) (hWl : W ∉ σ.live)
    (hRD : (σ.arr RD).take o = A) (hRDl : o + c.length ≤ (σ.arr RD).length)
    (hWW : (σ.arr WW).take dst = B) (hWWl : dst + c.length ≤ (σ.arr WW).length)
    (hL : σ.var LEN = c.length) (h1 : σ.var one = 1) (hS0 : σ.var S0 = s0)
    (hOD : σ.var OD = o) (hDST : σ.var DST = dst)
    (hvars : ∀ y ∈ [one, LEN, S0, OD, DST], y < U ∨ U + 7 < y)
    (hlw : 2 * c.length + 1 < 2 ^ w) (hRw : (σ.arr RD).length < 2 ^ w)
    (hWw : (σ.arr WW).length < 2 ^ w)
    (hcap : σ.used + c.length + cS * (c.length + 1) < 2 ^ w) :
    WP w (rotProg cS S U one LEN S0 OD DST CYC RK W RD WW op) (fun k τ =>
      ∃ x, External.IsLeastRotation (c.map rk) x ∧
      k ≤ cS * (c.length + 1) + Machine.Program.regBound S + 20 * c.length + 10 ∧
      (τ.arr RD).take (o + c.length) = A ++ c.rotate x ∧
      (τ.arr RD).length = (σ.arr RD).length ∧
      (τ.arr WW).take (dst + c.length) = B ++ (c.map rk).rotate x ∧
      (τ.arr WW).length = (σ.arr WW).length ∧
      Keeps (fun y => U ≤ y ∧ y ≤ U + 7) (fun X => X = RD ∨ X = WW ∨ X = W) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hCR, hCW, hCD, hCWW⟩, ⟨hRW, hRD', hRWW⟩, ⟨hWD, hWWW⟩, hDW, -⟩ := hd'
  have hvars' := hvars
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars'
  rw [rotProg, wp_scope]
  refine ⟨hWl, by omega, ?_⟩
  set ρ₀ := σ.alloc W (σ.var LEN) with hρ₀
  have e1 : ρ₀.arr CYC = σ.arr CYC := by simp [hρ₀, hCW]
  rw [wp_seq]
  refine (rotFill_wp (ρ₀ := ρ₀) (op := op) (s0 := s0) (n := n) (rk := rk) (c := c)
    (Ne.symm hCW) (Ne.symm hRW) (by rw [e1]; exact hc) hcn (by simp [hρ₀, hRW, hRK])
    (by rw [e1]; exact hCw) (by simp [hρ₀, hL]) (by simp [hρ₀, hL]) (by simp [hρ₀, h1])
    (by simp [hρ₀, hS0]) (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega) (by omega)).mono ?_
  rintro k1 ρ1 ⟨hk1, hW1, hK1, hl1, hu1⟩
  have hu0 : ρ₀.used = σ.used + c.length := by
    rw [hρ₀, HState.used_alloc _ hWl, hL]
  rw [wp_seq]
  refine wp_rotCall_of hS (by rw [hl1]; simp [hρ₀]) (by rw [hW1]; simpa using hc0)
    (by rw [hu1, hu0, hW1, List.length_map]; omega) fun x hx => ?_
  rw [hW1] at hx
  have hxl : x < c.length := by simpa using hx.1
  have eA : ∀ X, X ≠ W → (ρ1.setVar (U + 5) x).arr X = σ.arr X := fun X hX => by
    rw [HState.setVar_arr, hK1.arr X hX]
    simp [hρ₀, hX]
  have eV : ∀ y, ¬ (U ≤ y ∧ y ≤ U + 7) → (ρ1.setVar (U + 5) x).var y = σ.var y := fun y hy => by
    rw [HState.setVar_apply, ite_eq_right (by omega), hK1.var y hy]
    simp [hρ₀]
  refine (rotCopy_wp (ρ₀ := ρ1.setVar (U + 5) x) (op := op) (s0 := s0) (x := x) (o := o)
    (dst := dst) (rk := rk) (c := c) (A := A) (B := B)
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto)
    (by rw [eA CYC hCW]; exact hc) (by rw [eA CYC hCW]; exact hCw) (by simp [hW1]) hxl
    (by rw [eA RD (Ne.symm hWD)]; exact hRD) (by rw [eA RD (Ne.symm hWD)]; exact hRDl)
    (by rw [eA WW (Ne.symm hWWW)]; exact hWW) (by rw [eA WW (Ne.symm hWWW)]; exact hWWl)
    (by rw [eV LEN (by omega), hL]) (by rw [eV one (by omega), h1])
    (by rw [eV S0 (by omega), hS0]) (by rw [eV OD (by omega), hOD])
    (by rw [eV DST (by omega), hDST]) (by simp) hvars hlw
    (by rw [eA RD (Ne.symm hWD)]; exact hRw) (by rw [eA WW (Ne.symm hWWW)]; exact hWw)).mono ?_
  rintro k2 τ ⟨hk2, hRt, hRl, hWt, hWl', hK2, hl2, hu2⟩
  have K0 : Keeps (fun y => U ≤ y ∧ y ≤ U + 7) (fun X => X = RD ∨ X = WW ∨ X = W) σ ρ₀ :=
    (Keeps.refl σ).alloc (Or.inr (Or.inr rfl)) _
  have K1 := (K0.trans (hK1.mono (fun _ h => h) fun X h => Or.inr (Or.inr h))).setVar
    (x := U + 5) ⟨by omega, by omega⟩ x
  have K2 := K1.trans (hK2.mono (fun _ h => h) fun X h => h.elim Or.inl fun h => Or.inr (Or.inl h))
  have hτW : τ.arr W = c.map rk := by
    rw [hK2.arr W (by rintro (h | h) <;> [exact hWD h; exact hWWW h])]
    simp [hW1]
  have hτl : τ.live = W :: σ.live := by rw [hl2]; simp [hl1, hρ₀]
  have hτu : τ.used = σ.used + c.length := by rw [hu2]; simp [hu1, hu0]
  have hfu := HState.used_free τ hτl hWl
  rw [hτW, List.length_map] at hfu
  refine ⟨x, hx, ?_, ?_, ?_, ?_, ?_, K2.free (Or.inr (Or.inr rfl)), ?_, by omega⟩
  · rw [hW1, List.length_map, hL]
    omega
  · simpa [Ne.symm hWD] using hRt
  · have := eA RD (Ne.symm hWD)
    simp only [HState.setVar_arr] at this
    simp [Ne.symm hWD, hRl, this]
  · simpa [Ne.symm hWWW] using hWt
  · have := eA WW (Ne.symm hWWW)
    simp only [HState.setVar_arr] at this
    simp [Ne.symm hWWW, hWl', this]
  · simp [hτl]

end Main

end GraphLinear.KernelMachine
