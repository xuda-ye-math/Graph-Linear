import GraphLinear.KernelMachine.CycScan
import GraphLinear.KernelMachine.CycWalkM
import GraphLinear.Routines.ListFamily
import GraphLinear.Structured.ForLoop

/-!
# Finding the pure cycles on the machine

`scanProg V NV one z0 KD CYC VIS COFF N OFF CD` scans the vertices `s < n` (`n` in the variable
`NV`) in increasing order and reads the cycle of every vertex of kind `4` (the array `KD`) that
is not marked in `VIS` (`walkProg`). The readings are appended to `CYC`, their number is kept in
`V + 9` and their ends in `COFF` (`COFF[0] = 0`). After the scan, `CYC` starts with the
concatenation of the readings `cycScan` of the scan, `COFF` with their offsets, and the cost is
at most `30 n + 3` plus `14 deg v + 40` for every vertex `v` of a pure cycle (`scanProg_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines Decomp

/-- One step of the scan at the vertex in `V`. -/
def scanBody (V one z0 KD CYC VIS COFF N OFF CD : ℕ) : Stmt :=
  .seq (.load (V + 2) KD V) <| .seq (.const (V + 3) 4) <| .seq (.alu .eq (V + 2) (V + 2) (V + 3)) <|
  .seq (.load (V + 4) VIS V) <| .seq (.alu .eq (V + 4) (V + 4) z0) <|
  .seq (.alu .mul (V + 5) (V + 2) (V + 4)) <|
    .ite (V + 5) (walkProg V V one z0 CYC VIS COFF N OFF CD) .skip

/-- **The scan of the vertices** (variables `V, …, V + 29`; the loop counter in `V`). -/
def scanProg (V NV one z0 KD CYC VIS COFF N OFF CD : ℕ) : Stmt :=
  .seq (.const (V + 8) 0) <| .seq (.const (V + 9) 0) <|
    forLoop V NV (V + 1) one (scanBody V one z0 KD CYC VIS COFF N OFF CD)

/-- The readings after the vertices below `s`. -/
def scanAcc (R : ℕ → List ℕ) (cd kd : ℕ → ℕ) (N s : ℕ) : List (List ℕ) :=
  (List.range s).foldl (scanStep R cd kd N) []

/-- The cost of the walk started at the vertex `s`, if any. -/
def scanExtra (R : ℕ → List ℕ) (cd kd : ℕ → ℕ) (N : ℕ) (f : ℕ → ℕ) (s : ℕ) : ℕ :=
  if kd s = 4 ∧ s ∉ (scanAcc R cd kd N s).flatten then ((cread R cd N s).map f).sum else 0

namespace CycScanM

variable {R : ℕ → List ℕ} {cd kd : ℕ → ℕ} {N : ℕ}

theorem scanAcc_succ (s : ℕ) : scanAcc R cd kd N (s + 1) =
    scanStep R cd kd N (scanAcc R cd kd N s) s := by
  rw [scanAcc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem sum_scanExtra (f : ℕ → ℕ) : ∀ s,
    ∑ k ∈ range s, scanExtra R cd kd N f k = ((scanAcc R cd kd N s).flatten.map f).sum
  | 0 => by simp [scanAcc]
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_scanExtra f s, scanAcc_succ, scanStep, scanExtra]
    split_ifs <;> simp

theorem length_le_flatten {L : List (List ℕ)} (h : ∀ c ∈ L, c ≠ []) :
    L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := ih fun c' hc' => h c' (by simp [hc'])
    have h2 : 0 < c.length := List.length_pos_iff.2 (h c (by simp))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem sum_le_of_nodup {n : ℕ} (f : ℕ → ℕ) {l : List ℕ} (hnd : l.Nodup)
    (hl : ∀ v ∈ l, v < n) : (l.map f).sum ≤ ∑ v ∈ range n, f v := by
  rw [← List.sum_toFinset f hnd]
  exact Finset.sum_le_sum_of_subset fun v hv =>
    Finset.mem_range.2 (hl v (List.mem_toFinset.1 hv))

theorem offs_append_le {ls : List (List ℕ)} {c : List ℕ} {i : ℕ} (hi : i ≤ ls.length) :
    offs (ls ++ [c]) i = offs ls i := by
  simp only [offs, List.map_append]
  rw [List.take_append_of_le_length (by simpa using hi)]

theorem offs_append_succ {ls : List (List ℕ)} {c : List ℕ} :
    offs (ls ++ [c]) (ls.length + 1) = ls.flatten.length + c.length := by
  rw [show ls.length + 1 = (ls ++ [c]).length by simp, offs_length]
  simp

theorem tab_offs_append {ls : List (List ℕ)} {c : List ℕ} :
    tab (ls.length + 1 + 1) (offs (ls ++ [c])) =
      tab (ls.length + 1) (offs ls) ++ [ls.flatten.length + c.length] := by
  rw [tab_succ, offs_append_succ]
  congr 1
  exact tab_congr fun i hi => offs_append_le (by omega)

end CycScanM

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {w : ℕ}

/-- The state of the scan after the vertices below `k`. -/
structure ScanAt (V CYC VIS COFF : ℕ) (R : ℕ → List ℕ) (cd kd : ℕ → ℕ) (n : ℕ) (σ : HState)
    (k : ℕ) (ρ : HState) : Prop where
  pos : ρ.var (V + 8) = (scanAcc R cd kd n k).flatten.length
  cyc : (ρ.arr CYC).take (scanAcc R cd kd n k).flatten.length = (scanAcc R cd kd n k).flatten
  cycl : (ρ.arr CYC).length = n
  vis : ρ.arr VIS = tab n (fun v => if v ∈ (scanAcc R cd kd n k).flatten then 1 else 0)
  cnt : ρ.var (V + 9) = (scanAcc R cd kd n k).length
  coff : (ρ.arr COFF).take ((scanAcc R cd kd n k).length + 1) =
    tab ((scanAcc R cd kd n k).length + 1) (offs (scanAcc R cd kd n k))
  coffl : (ρ.arr COFF).length = n + 1
  keeps : Keeps (fun x => V ≤ x ∧ x ≤ V + 29) (fun X => X = CYC ∨ X = VIS ∨ X = COFF) σ ρ
  live : ρ.live = σ.live
  used : ρ.used = σ.used

/-- The facts on the readings of the scan used by the machine. -/
theorem scanAcc_facts (hR : Peel.IsRowsOf G R) {k : ℕ} (hk : k ≤ n) :
    (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten.Nodup ∧
    (∀ v ∈ (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten, v < n) ∧
    (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten.length ≤ n ∧
    (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).length ≤ n := by
  obtain ⟨accF, he, hnd, -, hc⟩ := scanInv_foldl hR k hk
  have e : (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten =
      accF.flatten.map Fin.val := by
    rw [scanAcc, he, List.map_flatten]
  have hl : (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten.length ≤ n := by
    rw [e, List.length_map]
    simpa using hnd.length_le_card
  refine ⟨by rw [e]; exact hnd.map Fin.val_injective, fun v hv => ?_, hl,
    le_trans (CycScanM.length_le_flatten fun c hc' => ?_) hl⟩
  · rw [e, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact u.2
  · rw [scanAcc, he, List.mem_map] at hc'
    obtain ⟨c', hc', rfl⟩ := hc'
    have := (hc c' hc').2.1
    exact List.ne_nil_of_length_pos (by simp; omega)

theorem ScanAt.setVar {V CYC VIS COFF : ℕ} {cd kd : ℕ → ℕ} {σ ρ : HState} {k x : ℕ}
    (h : ScanAt V CYC VIS COFF R cd kd n σ k ρ) (hx : V ≤ x ∧ x ≤ V + 29) (h8 : x ≠ V + 8)
    (h9 : x ≠ V + 9) (v : ℕ) : ScanAt V CYC VIS COFF R cd kd n σ k (ρ.setVar x v) :=
  ⟨by simp [Ne.symm h8, h.pos], by simpa using h.cyc, by simpa using h.cycl,
    by simpa using h.vis, by simp [Ne.symm h9, h.cnt], by simpa using h.coff,
    by simpa using h.coffl, h.keeps.setVar hx v, by simpa using h.live, by simpa using h.used⟩

theorem ScanAt.of_eq {V CYC VIS COFF : ℕ} {cd kd : ℕ → ℕ} {σ ρ : HState} {j k : ℕ}
    (e : scanAcc R cd kd n j = scanAcc R cd kd n k)
    (h : ScanAt V CYC VIS COFF R cd kd n σ k ρ) : ScanAt V CYC VIS COFF R cd kd n σ j ρ :=
  ⟨by rw [e]; exact h.pos, by rw [e]; exact h.cyc, h.cycl, by rw [e]; exact h.vis,
    by rw [e]; exact h.cnt, by rw [e]; exact h.coff, h.coffl, h.keeps, h.live, h.used⟩

section Round

variable {V one z0 KD CYC VIS COFF N OFF CD : ℕ} {o : ℕ → ℕ} {σ : HState}

set_option maxHeartbeats 1000000 in
/-- The walk started by the scan at a new vertex of a pure cycle. -/
theorem scanWalk_wp (hR : Peel.IsRowsOf G R)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G)))
    (h1 : σ.var one = 1) (h0 : σ.var z0 = 0)
    (hvars : ∀ x ∈ [one, z0], x < V ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hwn : n + 3 < 2 ^ w)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w) {k : ℕ} {ρ : HState} (hk : k < n)
    (hI' : ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ k ρ)
    (eV : ρ.var V = k)
    (hc : ext0 (kind G) k = 4 ∧
      k ∉ (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten) :
    WP w (walkProg V V one z0 CYC VIS COFF N OFF CD) (fun c ρ' =>
      c ≤ ((cread R (ext0 (coreDeg G)) n k).map fun v => 14 * (R v).length + 40).sum ∧
      ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ (k + 1) ρ') ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have e : scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n (k + 1) =
      scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k ++ [cread R (ext0 (coreDeg G)) n k] := by
    rw [CycScanM.scanAcc_succ, scanStep, ite_eq_left hc]
  obtain ⟨-, -, hlen, hcnt⟩ := scanAcc_facts hR (k := k + 1) (by omega)
  rw [e] at hlen hcnt
  simp only [List.flatten_append, List.flatten_singleton, List.length_append,
    List.length_singleton] at hlen hcnt
  have hs : IsCycleVertex G ⟨k, hk⟩ := (ext0_kind_eq_four_iff hk).1 hc.1
  obtain ⟨hOC, hOV, hOO⟩ := hO
  obtain ⟨hNC, hNV, hNO⟩ := hN
  obtain ⟨hDC, hDV, hDO⟩ := hD
  have hv3 : ∀ x ∈ [V, one, z0], x < V + 8 ∨ V + 29 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have n1 : ¬ (V ≤ one ∧ one ≤ V + 29) := by omega
  have n0 : ¬ (V ≤ z0 ∧ z0 ≤ V + 29) := by omega
  have eO : ρ.arr OFF = tab (n + 1) o := by rw [hI'.keeps.arr OFF (by tauto), hOFF]
  have eN : ρ.arr N = σ.arr N := hI'.keeps.arr N (by tauto)
  have eD : ρ.arr CD = tab n (ext0 (coreDeg G)) := by rw [hI'.keeps.arr CD (by tauto), hCD]
  have e1 : ρ.var one = 1 := by rw [hI'.keeps.var one n1, h1]
  have e0 : ρ.var z0 = 0 := by rw [hI'.keeps.var z0 n0, h0]
  have eC : (ρ.arr COFF).length = n + 1 := hI'.coffl
  refine (walkProg_wp (σ := ρ) (o := o)
    (vis := fun v =>
      if v ∈ (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten then 1 else 0) (s := k)
    (Q0 := (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten.length)
    (K := (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).length)
    (A := (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).flatten)
    (B := tab ((scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k).length + 1)
      (offs (scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n k)))
    hR hk hs hCV hCC hVC ⟨hNC, hNV, hNO⟩ ⟨hOC, hOV, hOO⟩ ⟨hDC, hDV, hDO⟩ eO ho
    (by rw [eN]; exact hrow) eD hI'.cyc hI'.cycl (by omega) hI'.vis hI'.coff (by omega)
    eV e1 e0 hI'.pos hI'.cnt hv3 hw (by omega) hcdw).mono ?_
  rintro c τ ⟨hc', h8τ, hCτ, hClτ, hVτ, h9τ, hCOτ, hCOlτ, hKe, hlτ, huτ⟩
  refine ⟨?_, ⟨?_, ?_, hClτ, ?_, ?_, ?_, by rw [hCOlτ, hI'.coffl], ?_, ?_, ?_⟩⟩
  · exact hc'
  · rw [h8τ, e]; simp
  · rw [e]; simpa using hCτ
  · rw [hVτ, e]
    refine tab_congr fun v _ => ?_
    by_cases h1v : v ∈ cread R (ext0 (coreDeg G)) n k <;> simp [h1v]
  · rw [h9τ, e]; simp
  · rw [e, List.length_append, List.length_singleton, CycScanM.tab_offs_append]
    simpa using hCOτ
  · exact hI'.keeps.trans (hKe.mono (fun x hx => by omega) fun B hB => hB)
  · rw [hlτ, hI'.live]
  · rw [huτ, hI'.used]

set_option maxHeartbeats 1000000 in
/-- One step of the scan. -/
theorem scanBody_wp (hR : Peel.IsRowsOf G R)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF) (hKD : KD ≠ CYC ∧ KD ≠ VIS ∧ KD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G))) (hK : σ.arr KD = tab n (ext0 (kind G)))
    (h1 : σ.var one = 1) (h0 : σ.var z0 = 0)
    (hvars : ∀ x ∈ [one, z0], x < V ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hwn : n + 3 < 2 ^ w)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w) {k : ℕ} {ρ : HState} (hk : k < n)
    (hI : ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ k ρ)
    (hi : ρ.var V = k) :
    WP w (scanBody V one z0 KD CYC VIS COFF N OFF CD) (fun c ρ' =>
      c ≤ 10 + scanExtra R (ext0 (coreDeg G)) (ext0 (kind G)) n
        (fun v => 14 * (R v).length + 40) k ∧
      ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ (k + 1) ρ') ρ := by
  set cd := ext0 (coreDeg G) with hcd
  set kd := ext0 (kind G) with hkd
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  obtain ⟨hKC, hKV, hKO⟩ := hKD
  have hK' : ρ.arr KD = tab n kd := by
    rw [hI.keeps.arr KD (by tauto), hK]
  have h1' : ρ.var one = 1 := by rw [hI.keeps.var one (by omega), h1]
  have h0' : ρ.var z0 = 0 := by rw [hI.keeps.var z0 (by omega), h0]
  have hd : one ≠ V + 2 ∧ one ≠ V + 3 ∧ one ≠ V + 4 ∧ one ≠ V + 5 ∧ z0 ≠ V + 2 ∧
      z0 ≠ V + 3 ∧ z0 ≠ V + 4 ∧ z0 ≠ V + 5 ∧ V ≠ V + 2 ∧ V ≠ V + 3 ∧ V ≠ V + 4 ∧
      V ≠ V + 5 := by omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hd
  have hvk : (tab n fun v => if v ∈ (scanAcc R cd kd n k).flatten then 1 else 0)[k]?.getD 0 =
      if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0 := getD_tab _ hk
  have hp : ((if kd k = 4 then 1 else 0) *
      if (if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0) = 0 then 1 else 0) =
      if kd k = 4 ∧ k ∉ (scanAcc R cd kd n k).flatten then 1 else 0 := by
    by_cases h4 : kd k = 4 <;> by_cases hF : k ∈ (scanAcc R cd kd n k).flatten <;>
      simp [h4, hF]
  wp_simp [scanBody, hi, hK', hI.vis, getD_tab kd hk, h0', d1, d2, d3, d4, d5, d6, d7, d8,
    d9, d10, d11, d12, hvk, hp]
  have hw1 : 4 < 2 ^ w := by omega
  refine ⟨by simpa using hk, hw1, by split_ifs <;> omega, by simpa using hk,
    by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  have h8 : V + 2 ≠ V + 8 ∧ V + 3 ≠ V + 8 ∧ V + 4 ≠ V + 8 ∧ V + 5 ≠ V + 8 := by omega
  have h9 : V + 2 ≠ V + 9 ∧ V + 3 ≠ V + 9 ∧ V + 4 ≠ V + 9 ∧ V + 5 ≠ V + 9 := by omega
  have hI' := ((((((hI.setVar (x := V + 2) (by omega) h8.1 h9.1 (kd k)).setVar (x := V + 3)
    (by omega) h8.2.1 h9.2.1 4).setVar (x := V + 2) (by omega) h8.1 h9.1
    (if kd k = 4 then 1 else 0)).setVar (x := V + 4) (by omega) h8.2.2.1 h9.2.2.1
    (if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0)).setVar (x := V + 4) (by omega)
    h8.2.2.1 h9.2.2.1
    (if (if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0) = 0 then 1 else 0)).setVar
    (x := V + 5) (by omega) h8.2.2.2 h9.2.2.2
    (if kd k = 4 ∧ k ∉ (scanAcc R cd kd n k).flatten then 1 else 0))
  by_cases hc : kd k = 4 ∧ k ∉ (scanAcc R cd kd n k).flatten
  · rw [ite_eq_right (by rw [ite_eq_left hc]; omega)]
    have eV : ((((((ρ.setVar (V + 2) (kd k)).setVar (V + 3) 4).setVar (V + 2)
      (if kd k = 4 then 1 else 0)).setVar (V + 4)
      (if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0)).setVar
      (V + 4) (if (if k ∈ (scanAcc R cd kd n k).flatten then 1 else 0) = 0 then 1 else 0)).setVar
      (V + 5) (if kd k = 4 ∧ k ∉ (scanAcc R cd kd n k).flatten then 1 else 0)).var V = k := by
      simp [hi]
    refine (scanWalk_wp hR hCV hCC hVC hN hO hD hOFF ho hrow hCD h1 h0
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact hvars) hw hwn hcdw hk hI' eV hc).mono fun c τ ⟨hc', hS⟩ => ⟨?_, hS⟩
    rw [scanExtra, ite_eq_left hc]
    exact le_trans (show _ ≤ 10 + c by omega) (Nat.add_le_add_left hc' 10)
  · rw [ite_eq_left (ite_eq_right hc)]
    refine ⟨by omega, ScanAt.of_eq ?_ hI'⟩
    rw [CycScanM.scanAcc_succ, scanStep, ite_eq_right hc]

set_option maxHeartbeats 1000000 in
/-- **The contract of the scan**: after the scan, the arrays hold the readings of the pure
cycles `cycScan` (`ScanAt` at `n`). -/
theorem scanProg_wp {NV : ℕ} (hR : Peel.IsRowsOf G R)
    (hCV : CYC ≠ VIS) (hCC : CYC ≠ COFF) (hVC : VIS ≠ COFF)
    (hN : N ≠ CYC ∧ N ≠ VIS ∧ N ≠ COFF) (hO : OFF ≠ CYC ∧ OFF ≠ VIS ∧ OFF ≠ COFF)
    (hD : CD ≠ CYC ∧ CD ≠ VIS ∧ CD ≠ COFF) (hKD : KD ≠ CYC ∧ KD ≠ VIS ∧ KD ≠ COFF)
    (hOFF : σ.arr OFF = tab (n + 1) o) (ho : ∀ v < n, o v + (R v).length = o (v + 1))
    (hrow : ∀ v < n, ∀ k < (R v).length, (σ.arr N)[o v + k]? = (R v)[k]?)
    (hCD : σ.arr CD = tab n (ext0 (coreDeg G))) (hK : σ.arr KD = tab n (ext0 (kind G)))
    (hCYCl : (σ.arr CYC).length = n) (hVIS : σ.arr VIS = tab n fun _ => 0)
    (hCOFF : (σ.arr COFF).take 1 = [0]) (hCOFFl : (σ.arr COFF).length = n + 1)
    (hNV : σ.var NV = n) (h1 : σ.var one = 1) (h0 : σ.var z0 = 0)
    (hvars : ∀ x ∈ [NV, one, z0], x < V ∨ V + 29 < x)
    (hw : ∀ v ≤ n, o v + n + 2 < 2 ^ w) (hwn : n + 3 < 2 ^ w)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w) :
    WP w (scanProg V NV one z0 KD CYC VIS COFF N OFF CD) (fun c τ =>
      c ≤ 13 * n + 5 + ∑ v ∈ range n, (14 * (R v).length + 40) ∧
      ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ n τ) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  have hv2 : ∀ x ∈ [one, z0], x < V ∨ V + 29 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hA : ∀ x, (scanBody V one z0 KD CYC VIS COFF N OFF CD).Assigns x →
      V + 2 ≤ x ∧ x ≤ V + 29 := by
    intro x hx
    simp only [scanBody, walkProg, walkInit, walkRound, nextProg, nextRound, Stmt.Assigns,
      or_false, false_or] at hx
    omega
  have e0 : scanAcc R (ext0 (coreDeg G)) (ext0 (kind G)) n 0 = [] := rfl
  have hil : V ≠ NV := by omega
  have hio : V ≠ one := by omega
  have hfl : V + 1 ≠ NV := by omega
  have hfo : V + 1 ≠ one := by omega
  have eNV : ((σ.setVar (V + 8) 0).setVar (V + 9) 0).var NV = n := by
    simp only [HState.setVar_apply]
    split_ifs <;> omega
  have e1 : ((σ.setVar (V + 8) 0).setVar (V + 9) 0).var one = 1 := by
    simp only [HState.setVar_apply]
    split_ifs <;> omega
  rw [scanProg, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp n (fun k ρ => ScanAt V CYC VIS COFF R (ext0 (coreDeg G)) (ext0 (kind G)) n σ
    k ρ) (fun k => 10 + scanExtra R (ext0 (coreDeg G)) (ext0 (kind G)) n
      (fun v => 14 * (R v).length + 40) k) hil (by omega) hio hfl hfo
    (fun h => by have := hA V h; omega) (fun h => by have := hA NV h; omega)
    (fun h => by have := hA one h; omega) eNV e1 (by omega)
    (fun k ρ v h => h.setVar (by omega) (by omega) (by omega) v)
    (fun k ρ v h => h.setVar (by omega) (by omega) (by omega) v) ?_
    (fun k ρ hk hI hi _ _ => scanBody_wp hR hCV hCC hVC hN hO hD hKD hOFF ho hrow hCD hK h1 h0
      hv2 hw hwn hcdw hk hI hi) ?_
  · refine ⟨by simp [e0], by simp [e0], by simp [hCYCl], ?_, by simp [e0], ?_,
      by simp [hCOFFl], ?_, by simp, by simp⟩
    · simp [hVIS, e0]
    · simp [hCOFF, e0, tab, offs]
    · exact (Keeps.refl σ).setVar (by omega) _ |>.setVar (by omega) _
  · rintro c ρ hc hI - - - -
    refine ⟨?_, hI⟩
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, CycScanM.sum_scanExtra] at hc
    obtain ⟨hnd, hlt, -, -⟩ := scanAcc_facts hR (k := n) le_rfl
    have := CycScanM.sum_le_of_nodup (fun v => 14 * (R v).length + 40) hnd hlt
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    omega

end Round

end GraphLinear.KernelMachine
