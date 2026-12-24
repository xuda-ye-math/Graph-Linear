import GraphLinear.KernelMachine.CycNext
import GraphLinear.KernelMachine.CycWalk

/-!
# Reading one pure cycle on the machine

`walkProg V S one z0 CYC VIS COFF N OFF CD` reads the cycle of the vertex `s` in the variable
`S`: it appends `s` and then the vertices of the walk (`nextProg` for every step) to the array
`CYC` at the position in `V + 8`, marks them in `VIS`, stops when the walk returns to `s`, and
records the new end of `CYC` in `COFF` after the count of cycles in `V + 9`. The first step
(`walkInit`) and every round of the loop (`walkRound`) keep the state described by `WalkAt`; the
vertices appended are the reading `cread` (`walkProg_wp`), and the cost is at most
`14 deg v + 40` for every vertex `v` of the cycle.
-/

namespace GraphLinear.KernelMachine

open Structured Routines Decomp

/-- One step of the walk: append the current vertex `cur` (`V + 11`), mark it, and move to the
next vertex; the flag `V + 12` says that the walk is not back at `s`. -/
def walkRound (V S one z0 CYC VIS N OFF CD : ℕ) : Stmt :=
  .seq (.store CYC (V + 8) (V + 11)) <| .seq (.alu .add (V + 8) (V + 8) one) <|
  .seq (.store VIS (V + 11) one) <| .seq (nextProg (V + 20) one z0 (V + 10) (V + 11) N OFF CD) <|
  .seq (.alu .add (V + 10) (V + 11) z0) <| .seq (.alu .add (V + 11) (V + 20) z0) <|
  .seq (.alu .eq (V + 12) (V + 11) S) (.alu .sub (V + 12) one (V + 12))

/-- The first step of the walk: append `s`, mark it, and move to its first core neighbour. -/
def walkInit (V S one z0 CYC VIS N OFF CD : ℕ) : Stmt :=
  .seq (.store CYC (V + 8) S) <| .seq (.alu .add (V + 8) (V + 8) one) <|
  .seq (.store VIS S one) <| .seq (nextProg (V + 20) one z0 S S N OFF CD) <|
  .seq (.alu .add (V + 10) S z0) <| .seq (.alu .add (V + 11) (V + 20) z0) <|
  .seq (.alu .eq (V + 12) (V + 11) S) (.alu .sub (V + 12) one (V + 12))

/-- **The reading of the cycle of `s`** (variables `V + 8, …, V + 12`, `V + 20, …, V + 29`). -/
def walkProg (V S one z0 CYC VIS COFF N OFF CD : ℕ) : Stmt :=
  .seq (walkInit V S one z0 CYC VIS N OFF CD) <|
  .seq (.loop (V + 12) (walkRound V S one z0 CYC VIS N OFF CD)) <|
  .seq (.alu .add (V + 9) (V + 9) one) (.store COFF (V + 9) (V + 8))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The facts on a reading used by the machine: the reading lists the first coordinates of the
darts until the walk returns to `s`. -/
theorem cread_walk (hR : Peel.IsRowsOf G R) (s : Fin n) (hs : IsCycleVertex G s) :
    3 ≤ (cread R (ext0 (coreDeg G)) n s).length ∧
      (∀ i (hi : i < (cread R (ext0 (coreDeg G)) n s).length),
        (cread R (ext0 (coreDeg G)) n s)[i] = (cpt R (ext0 (coreDeg G)) s i).1) ∧
      (cpt R (ext0 (coreDeg G)) s (cread R (ext0 (coreDeg G)) n s).length).1 = s ∧
      (∀ i, 0 < i → i < (cread R (ext0 (coreDeg G)) n s).length →
        (cpt R (ext0 (coreDeg G)) s i).1 ≠ s) ∧
      (∀ v ∈ cread R (ext0 (coreDeg G)) n s, v < n) ∧
      (cread R (ext0 (coreDeg G)) n s).Nodup := by
  obtain ⟨d, hnd, h3, h0, -, -, hcpt, hrd⟩ := cread_spec hR s hs
  have hL : (cread R (ext0 (coreDeg G)) n s).length = d.length := by rw [hrd, List.length_map]
  have hget : ∀ i (hi : i < d.length), d.getD i s = d[i] := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hd0 : d[0]'(by omega) = s := by
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some_injective _ h0
  refine ⟨hL ▸ h3, fun i hi => ?_, ?_, fun i hi0 hi => ?_, fun v hv => ?_, ?_⟩
  · simp only [hrd, List.getElem_map]
    rw [hcpt, Nat.mod_eq_of_lt (by omega), hget i (by omega)]
  · rw [hcpt, hL, Nat.mod_self, hget 0 (by omega), hd0]
  · rw [hcpt, Nat.mod_eq_of_lt (by omega), hget i (by omega)]
    intro e
    have := (hnd.getElem_inj_iff (i := i) (j := 0) (hi := by omega) (hj := by omega)).1
      (Fin.ext (e.trans (congrArg Fin.val hd0.symm)))
    omega
  · rw [hrd, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact u.2
  · rw [hrd]
    exact hnd.map Fin.val_injective

namespace CycWalkM

theorem nextCore_lt {R : ℕ → List ℕ} {cd : ℕ → ℕ} {p c : ℕ} (hn : 0 < n)
    (h : ∀ x ∈ R c, x < n) : nextCore R cd p c < n := by
  unfold nextCore
  cases hl : (R c).filter fun x => cd x ≠ 0 ∧ x ≠ p with
  | nil => simpa using hn
  | cons y l =>
    have hy : y ∈ (R c).filter fun x => cd x ≠ 0 ∧ x ≠ p := by rw [hl]; simp
    exact h y (List.mem_filter.1 hy).1

theorem take_succ_getD {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem sum_cons_range {f : ℕ → ℕ} : ∀ l : List ℕ,
    (l.map f).sum = ∑ k ∈ Finset.range l.length, f (l.getD k 0)
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, sum_cons_range l]
    simp [add_comm]

end CycWalkM

open CycDfs CycWalkM

variable {w : ℕ}

/-- The state of the reading of the cycle of `s` after `j` rounds of the loop: `j + 1` vertices
appended after the prefix `A` of `CYC` and marked in `VIS`, the current dart `cpt j` in
`V + 10`, `V + 11`, the flag `V + 12`, and the arrays and variables read by the walk unchanged. -/
structure WalkAt (V S one z0 CYC VIS COFF N OFF CD : ℕ) (R : ℕ → List ℕ) (cd : ℕ → ℕ)
    (n s Q0 K : ℕ) (A : List ℕ) (vis : ℕ → ℕ) (σ : HState) (j : ℕ) (ρ : HState) : Prop where
  pos : ρ.var (V + 8) = Q0 + (j + 1)
  cyc : (ρ.arr CYC).take (Q0 + (j + 1)) = A ++ (cread R cd n s).take (j + 1)
  cycl : (ρ.arr CYC).length = n
  vis : ρ.arr VIS = tab n (fun v => if v ∈ (cread R cd n s).take (j + 1) then 1 else vis v)
  prev : ρ.var (V + 10) = (cpt R cd s j).1
  cur : ρ.var (V + 11) = (cpt R cd s j).2
  flag : ρ.var (V + 12) = if j + 1 < (cread R cd n s).length then 1 else 0
  arrN : ρ.arr N = σ.arr N
  arrO : ρ.arr OFF = σ.arr OFF
  arrD : ρ.arr CD = σ.arr CD
  arrC : ρ.arr COFF = σ.arr COFF
  varS : ρ.var S = s
  var1 : ρ.var one = 1
  var0 : ρ.var z0 = 0
  var9 : ρ.var (V + 9) = K

section Round

variable {V S one z0 CYC VIS COFF N OFF CD : ℕ} {o vis : ℕ → ℕ} {s Q0 K : ℕ} {A : List ℕ}
  {σ : HState}

set_option maxHeartbeats 1000000 in
/-- One round of the loop of the walk. -/
theorem walkRound_wp (hR : Peel.IsRowsOf G R) (hsn : s < n) (hs : IsCycleVertex G ⟨s, hsn⟩)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G)))
    (hQ : Q0 + (cread R (ext0 (coreDeg G)) n s).length ≤ n)
    (hvars : ∀ x ∈ [S, one, z0], x < V + 8 ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w)
    {j : ℕ} {ρ : HState} (hj : j + 1 < (cread R (ext0 (coreDeg G)) n s).length)
    (hI : WalkAt V S one z0 CYC VIS COFF N OFF CD R (ext0 (coreDeg G)) n s Q0 K A vis σ j ρ) :
    WP w (walkRound V S one z0 CYC VIS N OFF CD) (fun k ρ' =>
      k ≤ 14 * (R ((cread R (ext0 (coreDeg G)) n s).getD (j + 1) 0)).length + 20 ∧
      WalkAt V S one z0 CYC VIS COFF N OFF CD R (ext0 (coreDeg G)) n s Q0 K A vis σ (j + 1) ρ')
      ρ := by
  obtain ⟨hL3, hget, hcL, hne, hlt, -⟩ := cread_walk hR ⟨s, hsn⟩ hs
  set cd := ext0 (coreDeg G) with hcd
  set cr := cread R cd n s with hcr
  set L := cr.length with hL
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have hRn : ∀ c < n, ∀ x ∈ R c, x < n := fun c hc x hx => by
    obtain ⟨hxn, -⟩ := ((hR ⟨c, hc⟩).2 x).1 hx
    exact hxn
  have hn0 : 0 < n := by omega
  have hw0 : n + 2 < 2 ^ w := by have := hw 0 (by omega); omega
  obtain ⟨h8, hC, hCl, hV, h10, h11, -, hN', hO', hD', hCO', hS', h1', h0', h9⟩ := hI
  set c := cr.getD (j + 1) 0 with hc
  have hcur : (cpt R cd s j).2 = c := by
    rw [show (cpt R cd s j).2 = (cpt R cd s (j + 1)).1 from rfl, ← hget (j + 1) hj]
    simp [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hcn : c < n := by
    apply hlt
    simp only [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hflag : (cpt R cd s (j + 1)).2 = s ↔ ¬ j + 2 < L := by
    rw [show (cpt R cd s (j + 1)).2 = (cpt R cd s (j + 2)).1 from rfl]
    constructor
    · intro e h
      exact hne (j + 2) (by omega) h e
    · intro h
      rw [show j + 2 = L by omega, hcL]
  have h11' : ρ.var (V + 11) = c := by rw [h11, hcur]
  have hd : S ≠ V + 8 ∧ S ≠ V + 9 ∧ S ≠ V + 10 ∧ S ≠ V + 11 ∧ S ≠ V + 12 ∧
      one ≠ V + 8 ∧ one ≠ V + 9 ∧ one ≠ V + 10 ∧ one ≠ V + 11 ∧ one ≠ V + 12 ∧
      z0 ≠ V + 8 ∧ z0 ≠ V + 9 ∧ z0 ≠ V + 10 ∧ z0 ≠ V + 11 ∧ z0 ≠ V + 12 := by
    omega
  obtain ⟨hS8, hS9, hS10, hS11, hS12, h18, h19, h110, h111, h112, h08, h09, h010, h011,
    h012⟩ := hd
  wp_simp [walkRound, h8, h11', h1', hCl, hV, hS8, hS9, hS10, hS11, hS12, h18, h19, h110,
    h111, h112, hCV, hCV.symm]
  refine ⟨by omega, by omega, by simpa using hcn, ?_⟩
  obtain ⟨hOC, hOV, -⟩ := hO
  obtain ⟨hNC, hNV, -⟩ := hN
  obtain ⟨hDC, hDV, -⟩ := hD
  have hpc : nextCore R cd (cpt R cd s j).1 c = (cpt R cd s (j + 1)).2 := by
    rw [← hcur]; rfl
  set ρ₁ := ((ρ.setArr CYC ((ρ.arr CYC).set (Q0 + (j + 1)) c)).setVar (V + 8)
    (Q0 + (j + 1) + 1)).setArr VIS
    ((tab n fun v => if v ∈ List.take (j + 1) cr then 1 else vis v).set c 1) with hρ₁
  refine (nextProg_wp (n := n) (R := R) (cd := cd) (o := o) (p := (cpt R cd s j).1) (c := c)
    hcn (by simp [hρ₁, hOC, hOV, hO', hOFF]) (ho c hcn)
    (by simpa [hρ₁, hNC, hNV, hN'] using hrow c hcn)
    (hRn c hcn) (by simp [hρ₁, hDC, hDV, hD', hCD]) (by simp [hρ₁, h10])
    (by simp [hρ₁, h11']) (by simp [hρ₁, h1', h18]) (by simp [hρ₁, h0', h08])
    (hw (c + 1) (by omega)) hcdw
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega)).mono ?_
  rintro k τ ⟨hk, hU, hK, -, -⟩
  have hz : τ.var z0 = 0 := by rw [hK.var z0 (by omega)]; simp [hρ₁, h0', h08]
  have h1τ : τ.var one = 1 := by rw [hK.var one (by omega)]; simp [hρ₁, h1', h18]
  have hSτ : τ.var S = s := by rw [hK.var S (by omega)]; simp [hρ₁, hS', hS8]
  have h11τ : τ.var (V + 11) = c := by rw [hK.var (V + 11) (by omega)]; simp [hρ₁, h11']
  have h8τ : τ.var (V + 8) = Q0 + (j + 1) + 1 := by rw [hK.var (V + 8) (by omega)]; simp [hρ₁]
  have h9τ : τ.var (V + 9) = K := by rw [hK.var (V + 9) (by omega)]; simp [hρ₁, h9]
  have ha : ∀ B, τ.arr B = ρ₁.arr B := fun B => hK.arr B id
  rw [hpc] at hU
  have hnx : (cpt R cd s (j + 1)).2 < n := by
    rw [← hpc]; exact nextCore_lt hn0 (hRn c hcn)
  simp only [hz, h1τ, hSτ, h11τ, hU, Nat.add_zero, show z0 ≠ V + 10 from h010, ↓reduceIte]
  refine ⟨by omega, by omega, by split_ifs <;> omega, by omega, by omega, ?_⟩
  refine ⟨by simp [h8τ]; omega, ?_, ?_, ?_, by simp; exact hcur.symm, by simp, ?_, ?_, ?_, ?_, ?_,
    by simp [hSτ, hS10, hS11, hS12], by simp [h1τ, h110, h111, h112],
    by simp [hz, h010, h011, h012], by simp [h9τ]⟩
  · simp only [HState.setVar_arr, ha, hρ₁, HState.setArr_arr, hCV, ↓reduceIte]
    rw [show Q0 + (j + 1 + 1) = Q0 + (j + 1) + 1 by omega, take_set_succ (by omega), hC,
      take_succ_getD hj, List.append_assoc]
  · simp [ha, hρ₁, hCV, hCl]
  · simp only [HState.setVar_arr, ha, hρ₁, HState.setArr_arr, ↓reduceIte, set_tab]
    refine tab_congr fun v _ => ?_
    rw [take_succ_getD hj, Function.update_apply]
    by_cases hvc : v = c
    · simp [hvc, hc]
    · simp only [hvc, ↓reduceIte, List.mem_append, List.mem_singleton, ← hc, or_false]
  · simp only [HState.setVar_apply, ↓reduceIte]
    by_cases h2 : j + 1 + 1 < L
    · rw [ite_eq_right (fun e => (hflag.1 e) (by omega)), ite_eq_left h2]
    · rw [ite_eq_left (hflag.2 (by omega)), ite_eq_right h2]
  · simp [ha, hρ₁, hNC, hNV, hN']
  · simp [ha, hρ₁, hOC, hOV, hO']
  · simp [ha, hρ₁, hDC, hDV, hD']
  · simp [ha, hρ₁, hCC.symm, hVC.symm, hCO']

set_option maxHeartbeats 1000000 in
/-- The first step of the walk. -/
theorem walkInit_wp (hR : Peel.IsRowsOf G R) (hsn : s < n) (hs : IsCycleVertex G ⟨s, hsn⟩)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G)))
    (hCYC : (σ.arr CYC).take Q0 = A) (hCYCl : (σ.arr CYC).length = n)
    (hQ : Q0 + (cread R (ext0 (coreDeg G)) n s).length ≤ n) (hVIS : σ.arr VIS = tab n vis)
    (hS : σ.var S = s) (h1 : σ.var one = 1) (h0 : σ.var z0 = 0) (hq : σ.var (V + 8) = Q0)
    (hnc : σ.var (V + 9) = K) (hvars : ∀ x ∈ [S, one, z0], x < V + 8 ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w) :
    WP w (walkInit V S one z0 CYC VIS N OFF CD) (fun k ρ =>
      k ≤ 14 * (R s).length + 20 ∧
      WalkAt V S one z0 CYC VIS COFF N OFF CD R (ext0 (coreDeg G)) n s Q0 K A vis σ 0 ρ) σ := by
  obtain ⟨hL3, -, -, hne, -, -⟩ := cread_walk hR ⟨s, hsn⟩ hs
  set cd := ext0 (coreDeg G) with hcd
  set cr := cread R cd n s with hcr
  set L := cr.length with hL
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have hRn : ∀ x ∈ R s, x < n := fun x hx => by
    obtain ⟨hxn, -⟩ := ((hR ⟨s, hsn⟩).2 x).1 hx
    exact hxn
  have hn0 : 0 < n := by omega
  have hw0 : n + 2 < 2 ^ w := by have := hw 0 (by omega); omega
  have hd : S ≠ V + 8 ∧ S ≠ V + 9 ∧ S ≠ V + 10 ∧ S ≠ V + 11 ∧ S ≠ V + 12 ∧
      one ≠ V + 8 ∧ one ≠ V + 9 ∧ one ≠ V + 10 ∧ one ≠ V + 11 ∧ one ≠ V + 12 ∧
      z0 ≠ V + 8 ∧ z0 ≠ V + 9 ∧ z0 ≠ V + 10 ∧ z0 ≠ V + 11 ∧ z0 ≠ V + 12 := by
    omega
  have hU : ∀ x ∈ [one, z0, S, S], x < V + 20 ∨ V + 20 + 9 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have nS : ¬ (V + 20 ≤ S ∧ S ≤ V + 20 + 9) := by omega
  have n1 : ¬ (V + 20 ≤ one ∧ one ≤ V + 20 + 9) := by omega
  have n0 : ¬ (V + 20 ≤ z0 ∧ z0 ≤ V + 20 + 9) := by omega
  clear hvars
  obtain ⟨hS8, hS9, hS10, hS11, hS12, h18, h19, h110, h111, h112, h08, h09, h010, h011,
    h012⟩ := hd
  obtain ⟨hOC, hOV, -⟩ := hO
  obtain ⟨hNC, hNV, -⟩ := hN
  obtain ⟨hDC, hDV, -⟩ := hD
  have hcr1 : cr.take 1 = [s] := by simp [hcr, cread]
  have hc1 : (cpt R cd s 1).1 ≠ s := hne 1 (by omega) (by omega)
  wp_simp [walkInit, hq, hS, h1, hCYCl, hVIS, hS8, hS9, hS10, hS11, hS12, h18, h19, h110,
    h111, h112, hCV, hCV.symm]
  refine ⟨by omega, by omega, by simpa using hsn, ?_⟩
  set ρ₁ := ((σ.setArr CYC ((σ.arr CYC).set Q0 s)).setVar (V + 8) (Q0 + 1)).setArr VIS
    ((tab n vis).set s 1) with hρ₁
  refine (nextProg_wp (n := n) (R := R) (cd := cd) (o := o) (p := s) (c := s)
    hsn (by simp [hρ₁, hOC, hOV, hOFF]) (ho s hsn)
    (by simpa [hρ₁, hNC, hNV] using hrow s hsn)
    hRn (by simp [hρ₁, hDC, hDV, hCD]) (by simp [hρ₁, hS, hS8])
    (by simp [hρ₁, hS, hS8]) (by simp [hρ₁, h1, h18]) (by simp [hρ₁, h0, h08])
    (hw (s + 1) (by omega)) hcdw hU).mono ?_
  rintro k τ ⟨hk, hUτ, hK, -, -⟩
  have hz : τ.var z0 = 0 := by rw [hK.var z0 n0]; simp [hρ₁, h0, h08]
  have h1τ : τ.var one = 1 := by rw [hK.var one n1]; simp [hρ₁, h1, h18]
  have hSτ : τ.var S = s := by rw [hK.var S nS]; simp [hρ₁, hS, hS8]
  have h8τ : τ.var (V + 8) = Q0 + 1 := by rw [hK.var (V + 8) (by omega)]; simp [hρ₁]
  have h9τ : τ.var (V + 9) = K := by rw [hK.var (V + 9) (by omega)]; simp [hρ₁, hnc]
  have ha : ∀ B, τ.arr B = ρ₁.arr B := fun B => hK.arr B id
  have hU' : τ.var (V + 20) = (cpt R cd s 0).2 := hUτ
  have hnx : (cpt R cd s 0).2 < n := nextCore_lt hn0 hRn
  have hc0 : (cpt R cd s 0).2 = (cpt R cd s 1).1 := rfl
  simp only [hz, h1τ, hSτ, hU', Nat.add_zero, show z0 ≠ V + 10 from h010, ↓reduceIte]
  refine ⟨by omega, by omega, by split_ifs <;> omega, by omega, by omega, ?_⟩
  have hfl : (cpt R cd s 0).2 ≠ s := by rw [hc0]; exact hc1
  have hcr1' : (cread R cd n s).take 1 = [s] := hcr1
  have hL3' : 3 ≤ (cread R cd n s).length := hL3
  refine ⟨by simp [h8τ], ?_, ?_, ?_, by simp; rfl, by simp, ?_, ?_, ?_, ?_, ?_,
    by simp [hSτ, hS10, hS11, hS12], by simp [h1τ, h110, h111, h112],
    by simp [hz, h010, h011, h012], by simp [h9τ]⟩
  · simp only [HState.setVar_arr, ha, hρ₁, HState.setArr_arr, hCV, ↓reduceIte]
    rw [take_set_succ (by omega), hCYC, hcr1']
  · simp [ha, hρ₁, hCV, hCYCl]
  · simp only [HState.setVar_arr, ha, hρ₁, HState.setArr_arr, ↓reduceIte, set_tab, hcr1']
    refine tab_congr fun v _ => ?_
    rw [Function.update_apply]
    by_cases hvc : v = s <;> simp [hvc]
  · simp only [HState.setVar_apply, ↓reduceIte, hfl]
    rw [ite_eq_left (by omega)]
  · simp [ha, hρ₁, hNC, hNV]
  · simp [ha, hρ₁, hOC, hOV]
  · simp [ha, hρ₁, hDC, hDV]
  · simp [ha, hρ₁, hCC.symm, hVC.symm]


set_option maxHeartbeats 1000000 in
/-- **The contract of the reading of one cycle.** -/
theorem walkProg_wp {B : List ℕ} (hR : Peel.IsRowsOf G R) (hsn : s < n)
    (hs : IsCycleVertex G ⟨s, hsn⟩)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G)))
    (hCYC : (σ.arr CYC).take Q0 = A) (hCYCl : (σ.arr CYC).length = n)
    (hQ : Q0 + (cread R (ext0 (coreDeg G)) n s).length ≤ n) (hVIS : σ.arr VIS = tab n vis)
    (hCOFF : (σ.arr COFF).take (K + 1) = B) (hK : K + 1 < (σ.arr COFF).length)
    (hS : σ.var S = s) (h1 : σ.var one = 1) (h0 : σ.var z0 = 0) (hq : σ.var (V + 8) = Q0)
    (hnc : σ.var (V + 9) = K) (hvars : ∀ x ∈ [S, one, z0], x < V + 8 ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hwC : (σ.arr COFF).length + 2 < 2 ^ w)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w) :
    WP w (walkProg V S one z0 CYC VIS COFF N OFF CD) (fun c τ =>
      c ≤ ((cread R (ext0 (coreDeg G)) n s).map fun v => 14 * (R v).length + 40).sum ∧
      τ.var (V + 8) = Q0 + (cread R (ext0 (coreDeg G)) n s).length ∧
      (τ.arr CYC).take (Q0 + (cread R (ext0 (coreDeg G)) n s).length) =
        A ++ cread R (ext0 (coreDeg G)) n s ∧ (τ.arr CYC).length = n ∧
      τ.arr VIS = tab n (fun v => if v ∈ cread R (ext0 (coreDeg G)) n s then 1 else vis v) ∧
      τ.var (V + 9) = K + 1 ∧
      (τ.arr COFF).take (K + 2) = B ++ [Q0 + (cread R (ext0 (coreDeg G)) n s).length] ∧
      (τ.arr COFF).length = (σ.arr COFF).length ∧
      Keeps (fun x => V + 8 ≤ x ∧ x ≤ V + 29) (fun X => X = CYC ∨ X = VIS ∨ X = COFF) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  obtain ⟨hL3, -, -, -, -, -⟩ := cread_walk hR ⟨s, hsn⟩ hs
  set cd := ext0 (coreDeg G) with hcd
  set cr := cread R cd n s with hcr
  set L := cr.length with hL
  have hvars' := hvars
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars'
  have h19 : one ≠ V + 9 := by omega
  have h18 : one ≠ V + 8 := by omega
  have hLL : (cread R cd n s).length = L := rfl
  have hcore : WP w (walkProg V S one z0 CYC VIS COFF N OFF CD) (fun c τ =>
      c ≤ (cr.map fun v => 14 * (R v).length + 40).sum ∧
      τ.var (V + 8) = Q0 + L ∧ (τ.arr CYC).take (Q0 + L) = A ++ cr ∧ (τ.arr CYC).length = n ∧
      τ.arr VIS = tab n (fun v => if v ∈ cr then 1 else vis v) ∧ τ.var (V + 9) = K + 1 ∧
      (τ.arr COFF).take (K + 2) = B ++ [Q0 + L] ∧
      (τ.arr COFF).length = (σ.arr COFF).length) σ := by
    rw [walkProg, wp_seq]
    refine (walkInit_wp hR hsn hs hCV hCC hVC hN hO hD hOFF ho hrow hCD hCYC hCYCl hQ hVIS hS h1
      h0 hq hnc hvars hw hcdw).mono ?_
    rintro k ρ ⟨hk, hI⟩
    rw [wp_seq]
    refine wp_loop_count_le (L - 1)
      (fun j ρ => WalkAt V S one z0 CYC VIS COFF N OFF CD R cd n s Q0 K A vis σ j ρ)
      (fun j => 14 * (R (cr.getD (j + 1) 0)).length + 20) ?_ ?_ ?_ hI
    · rintro j ρ hj hI'
      rw [hI'.flag, hLL]
      split_ifs <;> simp <;> omega
    · rintro j ρ hj hI'
      exact walkRound_wp hR hsn hs hCV hCC hVC hN hO hD hOFF ho hrow hCD hQ hvars hw hcdw
        (by rw [hLL]; omega) hI'
    · rintro k' τ hk' hI'
      have hpos := hI'.pos
      have hcyc := hI'.cyc
      have hvis := hI'.vis
      have hcl := hI'.cycl
      have hco := hI'.arrC
      rw [show L - 1 + 1 = L by omega] at hpos hcyc hvis
      wp_simp [hI'.var9, hI'.var1, hpos, hco, hCC, hVC]
      refine ⟨by omega, hK, ?_, ?_, hcl, ?_, ?_⟩
      · have hsum : (cr.map fun v => 14 * (R v).length + 40).sum =
            (14 * (R (cr.getD 0 0)).length + 40) +
              ∑ j ∈ Finset.range (L - 1), (14 * (R (cr.getD (j + 1) 0)).length + 40) := by
          rw [sum_cons_range]
          obtain ⟨M, hM⟩ : ∃ M, cr.length = M + 1 := ⟨L - 1, by omega⟩
          rw [hM, Finset.sum_range_succ', add_comm, show L - 1 = M by omega]
        have hs0 : cr.getD 0 0 = s := by simp [hcr, cread]
        have hle : ∑ j ∈ Finset.range (L - 1), (14 * (R (cr.getD (j + 1) 0)).length + 20 + 1) ≤
            ∑ j ∈ Finset.range (L - 1), (14 * (R (cr.getD (j + 1) 0)).length + 40) :=
          Finset.sum_le_sum fun j _ => by omega
        rw [hsum, hs0]
        omega
      · rwa [List.take_of_length_le (le_of_eq rfl)] at hcyc
      · have htk : (cread R cd n s).take L = cread R cd n s := List.take_of_length_le (le_of_eq hLL)
        rw [hvis, htk]
      · rw [take_set_succ hK, hCOFF]
  refine ((hcore.frame').used_frame fun B _ => by
    simp [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Pushes]).mono
    fun c τ ⟨⟨⟨hc, h8, hC, hCl, hV, h9, hCO, hCOl⟩, hf⟩, hu⟩ => ⟨hc, h8, hC, hCl, hV, h9, hCO,
      hCOl, hf.keeps (fun x hx => ?_) (fun B hB => ?_)
      (by simp [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Reads])
      (by simp [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Prints])
      (by simp [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Moves]), hf.live, hu⟩
  · simp only [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Assigns, or_false,
      false_or] at hx
    omega
  · simp only [walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Writes, or_false,
      false_or] at hB
    tauto

end Round

end GraphLinear.KernelMachine
