import GraphLinear.KernelMachine.CycMid
import GraphLinear.KernelMachine.CycPhase1

/-!
# The scan and the rotations of the block of the pure cycles

`cycMidB_wp`: from the state in which the stack and the arrays of the scan are allocated, the
scan, the sizes, the arrays of the rotations and `cycMidC` write `cycOut` into the output array
`a + 1035`; `cycMid_wp`: the same from the state before these allocations. The facts on the
readings of the scan used here (`cycScan_more`): every vertex of a reading lies on a pure cycle,
so that its traversal has at most `n` entries, and every reading has at least three vertices.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Structured.Incidence Routines Decomp Kernel

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {w : ℕ}

/-- The readings of the scan: their vertices lie on pure cycles, and three times their number is
at most the number of their vertices. -/
theorem cycScan_more {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    (∀ c ∈ cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n, ∀ v ∈ c,
      ∃ hv : v < n, IsCycleVertex G ⟨v, hv⟩) ∧
    3 * (cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n).length ≤
      (cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length := by
  obtain ⟨csF, he, -, hmem, hc⟩ := cycScan_spec hR
  refine ⟨fun c hc' v hv => ?_, ?_⟩
  · rw [he, List.mem_map] at hc'
    obtain ⟨c', hc'', rfl⟩ := hc'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨u.2, (hmem u).1 (List.mem_flatten.2 ⟨c', hc'', hu⟩)⟩
  · rw [he]
    clear he hmem
    induction csF with
    | nil => simp
    | cons c cs ih =>
      have h3 := (hc c (by simp)).2.1
      have := ih fun c' h' => hc c' (by simp [h'])
      simp only [List.map_cons, List.length_cons, List.flatten_cons, List.length_append,
        List.length_map] at this ⊢
      omega

/-- A traversal at a vertex of a reading has at most `n` entries. -/
theorem travOf_le_n {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) {c : List ℕ}
    (hc : c ∈ cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n) {v : ℕ} (hv : v ∈ c) :
    (travOf G v).length ≤ n := by
  obtain ⟨hvn, hcyc⟩ := (cycScan_more hR).1 c hc v hv
  have h4 : ext0 (kind G) v = 4 := (ext0_kind_eq_four_iff hvn).2 hcyc
  have := travOf_le_count (G := G) hvn h4
  have hcnt : (countPref (ext0 (kind G)) (travOf G) n).length = #(cycPart G) :=
    length_cycCount G hR
  have hle : #(cycPart G) ≤ n := by simpa using card_le_univ (cycPart G)
  omega

set_option maxHeartbeats 4000000 in
/-- **The scan and the rotations**, from the state in which the stack and the arrays of the scan
are allocated. -/
theorem cycMidB_wp {cS : ℕ} {S : Machine.Program} (hS : External.ShiloachSpec cS S)
    {H : List (ℕ × ℕ)} (hR : Peel.IsRowsOf G (row H)) (hH : ∀ p ∈ H, p.1 < n)
    {t a : ℕ} {ρ : HState}
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 2901) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (ρ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : ρ.arr (a + 3) = tab (n + 1) (off H))
    (a1000 : ρ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (a1003 : ρ.arr (a + 1003) = tab n (ext0 (kind G)))
    (a1022 : ρ.arr (a + 1022) = tab n (coreRk G))
    (aCH : ρ.arr (a + 1104) =
      csort (ext0 (dpar G)) (n + 1) (sortIdx (ext0 (decoForest G).levelRank) n n))
    (aEN : ρ.arr (a + 1103) = tab (n + 1) fun c =>
      off (keyed (ext0 (dpar G)) (sortIdx (ext0 (decoForest G).levelRank) n n)) (c + 1))
    (aCY : (ρ.arr (a + 1107)).length = n) (aVIS : ρ.arr (a + 1108) = tab n fun _ => 0)
    (aCO : (ρ.arr (a + 1109)).take 1 = [0]) (aCOl : (ρ.arr (a + 1109)).length = n + 1)
    (aSTK : (ρ.arr (a + 1105)).length = n) (hSl : a + 1105 ∈ ρ.live)
    (aOUT : (ρ.arr (a + 1035)).length = #(cycPart G))
    (hl : ∀ i, 1110 ≤ i → i ≤ 1219 → a + i ∉ ρ.live)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w)
    (hcap : ρ.used + 300 * n + 300 + cS * (n + 1) < 2 ^ w)
    (hw : 8 * n + 10 + H.length < 2 ^ w) :
    WP w (cycMidB cS S t a) (fun c τ =>
      c ≤ 2 * cS * ((cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length +
          (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length) +
        (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length *
          (2 * Machine.Program.regBound S) + 14 * H.length + 1300 * n + 1300 ∧
      τ.arr (a + 1035) =
        cycOut (row H) (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G)) ρ := by
  have hHn : off H n ≤ H.length := off_le_length hH le_rfl
  obtain ⟨hcs, hP, hC⟩ := cycScan_facts (G := G) hR
  have hsum : ∑ v ∈ range n, (14 * (row H v).length + 40) ≤ 14 * H.length + 40 * n := by
    have : ∑ v ∈ range n, (row H v).length = off H n := rfl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, this]
    simp
    omega
  rw [cycMidB, wp_seq]
  refine (scanProg_wp (V := t + 2940) (NV := t) (one := t + 4) (z0 := t + 2901) (KD := a + 1003)
    (CYC := a + 1107) (VIS := a + 1108) (COFF := a + 1109) (N := a + 2) (OFF := a + 3)
    (CD := a + 1000) (o := off H) (σ := ρ) hR (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega⟩ a3 (fun v _ => (off_succ H v).symm ▸ rfl)
    (fun v hv k hk => a2 v hv k hk) a1000 a1003 aCY aVIS aCO aCOl hn h1 h0
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (fun v hv => by have := off_le_length hH hv; omega) (by omega) hcdw).mono ?_
  rintro c1 τ1 ⟨hc1, hSA⟩
  set cs := cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n with hcs_def
  have hpos : τ1.var (t + 2948) = cs.flatten.length := hSA.pos
  have hcnt : τ1.var (t + 2949) = cs.length := hSA.cnt
  have v1 : ∀ x, ¬ (t + 2940 ≤ x ∧ x ≤ t + 2940 + 29) → τ1.var x = ρ.var x :=
    fun x hx => hSA.keeps.var x (by simpa using hx)
  have h1' : τ1.var (t + 4) = 1 := by rw [v1 _ (by omega), h1]
  have hl1 : ∀ i, 1110 ≤ i → i ≤ 1219 → (a + i ∈ τ1.live) = False := fun i h h' => by
    rw [hSA.live]; exact eq_false (hl i h h')
  wp_simp [hpos, hcnt, h1', hl1 1110 le_rfl (by omega), hl1 1111 (by omega) (by omega),
    hl1 1112 (by omega) (by omega), hl1 1113 (by omega) (by omega), HState.used_alloc]
  have hu1 : τ1.used = ρ.used := hSA.used
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have r1 : ∀ X, X ≠ a + 1107 → X ≠ a + 1108 → X ≠ a + 1109 → τ1.arr X = ρ.arr X :=
    fun X h h' h'' => hSA.keeps.arr X (by rintro (e | e | e) <;> contradiction)
  have hcnt' : (countPref (ext0 (kind G)) (travOf G) n).length = #(cycPart G) :=
    length_cycCount G hR
  have hout : (outPref (pickOf (coreRk G) cs) (cs.map (rotR (coreRk G)))
      (cs.map fun c => rotR (coreRk G) c.reverse) (travOf G)
      (cycOrder (chosenWords (coreRk G) cs)) cs.length) =
      cycOut (row H) (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G) :=
    outPref_eq (travOf G)
  have hlen := length_cycOut G hR
  have hcyc : (τ1.arr (a + 1107)).take cs.flatten.length = cs.flatten := hSA.cyc
  have hcoff : (τ1.arr (a + 1109)).take (cs.length + 1) = tab (cs.length + 1) (offs cs) :=
    hSA.coff
  have hle : #(cycPart G) ≤ n := by simpa using card_le_univ (cycPart G)
  refine (cycMidC_wp (K := kids G) (D := (· < n)) (Tr := travOf G) (rk := coreRk G) (cs := cs)
    hS (fun c hc => ⟨(hcs c hc).1, fun v hv => ⟨(hcs c hc).2 v hv,
      coreRk_lt G v (by have := (hcs c hc).2 v hv; omega), (hcs c hc).2 v hv⟩⟩) hP hC
    (childTab_kids G) (fun v hv => travOf_eq G hv)
    (fun c hc v hv => travOf_le_n hR hc hv)
    (by simp [v1 t (by omega), hn]) (by simp [h1'])
    (by simp [hcnt]) (by simp; omega) (by simp; omega)
    (by simp [hcyc, -List.length_flatten]) (by simpa using hSA.cycl) (by simp [hcoff])
    (by simpa using hSA.coffl) (by simp [r1 (a + 1022) (by omega) (by omega) (by omega), a1022])
    (by simp) (by simp) (by simp; omega) (by simp; omega) (by simp)
    (by simp [r1 (a + 1104) (by omega) (by omega) (by omega), aCH])
    (by simp [r1 (a + 1103) (by omega) (by omega) (by omega), aEN])
    (by simp [r1 (a + 1105) (by omega) (by omega) (by omega), aSTK])
    (by simp [hSA.live, hSl])
    (by simp [r1 (a + 1035) (by omega) (by omega) (by omega), aOUT, hle])
    (by simp [r1 (a + 1035) (by omega) (by omega) (by omega), aOUT, hout, hlen])
    (by simp [length_csort fun x _ => ext0_dpar_lt G x,
      length_sortIdx fun i hi => ext0_levelRank_lt G hi]; omega)
    (fun i h h' => by simp [hSA.live, hl i (by omega) h']; omega)
    (by
      have hc' := hcap
      have hP' : (List.map List.length cs).sum ≤ n := by simpa using hP
      simp only [Nat.mul_add_one] at hc'
      simp [HState.used_alloc, hl1 1110 le_rfl (by omega), hl1 1111 (by omega) (by omega),
        hl1 1112 (by omega) (by omega), hl1 1113 (by omega) (by omega), hu1, Nat.mul_add_one]
      omega)
    (by omega)).mono ?_
  rintro c τ ⟨hc, hO⟩
  refine ⟨by omega, by rw [hO, hout]⟩

set_option maxHeartbeats 4000000 in
/-- **The contract of the readings, their rotations and the output.** -/
theorem cycMid_wp {cS : ℕ} {S : Machine.Program} (hS : External.ShiloachSpec cS S)
    {H : List (ℕ × ℕ)} (hR : Peel.IsRowsOf G (row H)) (hH : ∀ p ∈ H, p.1 < n)
    {t a : ℕ} {ρ : HState}
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 2901) = 0)
    (a2 : ∀ v < n, ∀ k < deg H v, (ρ.arr (a + 2))[off H v + k]? = (row H v)[k]?)
    (a3 : ρ.arr (a + 3) = tab (n + 1) (off H))
    (a1000 : ρ.arr (a + 1000) = tab n (ext0 (coreDeg G)))
    (a1003 : ρ.arr (a + 1003) = tab n (ext0 (kind G)))
    (a1022 : ρ.arr (a + 1022) = tab n (coreRk G))
    (aCH : ρ.arr (a + 1104) =
      csort (ext0 (dpar G)) (n + 1) (sortIdx (ext0 (decoForest G).levelRank) n n))
    (aEN : ρ.arr (a + 1103) = tab (n + 1) fun c =>
      off (keyed (ext0 (dpar G)) (sortIdx (ext0 (decoForest G).levelRank) n n)) (c + 1))
    (aOUT : (ρ.arr (a + 1035)).length = #(cycPart G))
    (hl : ∀ i, 1105 ≤ i → i ≤ 1219 → a + i ∉ ρ.live)
    (hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w)
    (hcap : ρ.used + 400 * n + 400 + cS * (n + 1) < 2 ^ w)
    (hw : 8 * n + 10 + H.length < 2 ^ w) :
    WP w (cycMid cS S t a) (fun c τ =>
      c ≤ 2 * cS * ((cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length +
          (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length) +
        (cycScan (row H) (ext0 (coreDeg G)) (ext0 (kind G)) n).length *
          (2 * Machine.Program.regBound S) + 14 * H.length + 1400 * n + 1400 ∧
      τ.arr (a + 1035) =
        cycOut (row H) (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G)) ρ := by
  have L5 : (a + 1105 ∈ ρ.live) = False := eq_false (hl 1105 le_rfl (by omega))
  have L7 : (a + 1107 ∈ ρ.live) = False := eq_false (hl 1107 (by omega) (by omega))
  have L8 : (a + 1108 ∈ ρ.live) = False := eq_false (hl 1108 (by omega) (by omega))
  have L9 : (a + 1109 ∈ ρ.live) = False := eq_false (hl 1109 (by omega) (by omega))
  rw [cycMid, wp_scope]
  refine ⟨hl 1105 le_rfl (by omega), by rw [hn]; omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [L7], by simp [hn, HState.used_alloc, L5]; omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [L8], by simp [hn, HState.used_alloc, L5, L7]; omega, ?_⟩
  rw [wp_seq, wp_alu]
  refine ⟨by simp [hn, h1, Machine.AluOp.eval]; omega, ?_⟩
  rw [wp_scope]
  refine ⟨by simp [L9], by simp [hn, h1, HState.used_alloc, L5, L7, L8, Machine.AluOp.eval]
                           omega, ?_⟩
  refine (cycMidB_wp hS hR hH (by simp [hn]) (by simp [h1]) (by simp [h0])
    (by simpa using a2) (by simp [a3]) (by simp [a1000]) (by simp [a1003]) (by simp [a1022])
    (by simp [aCH]) (by simp [aEN]) (by simp [hn]) (by simp [hn, replicate_eq_tab])
    (by simp [hn, h1, Machine.AluOp.eval]) (by simp [hn, h1, Machine.AluOp.eval]) (by simp [hn])
    (by simp) (by simp [aOUT])
    (fun i h h' => by simp [hl i (by omega) h']; omega) hcdw
    (by
      have hc' := hcap
      simp only [Nat.mul_add_one] at hc'
      simp [HState.used_alloc, L5, L7, L8, L9, hn, h1, Machine.AluOp.eval, Nat.mul_add_one]
      omega) hw).mono ?_
  rintro c τ ⟨hc, hO⟩
  refine ⟨?_, ?_⟩
  · simp only [HState.alloc_var, HState.setVar_apply, hn, h1, Machine.AluOp.eval]
    split_ifs <;> omega
  · simpa using hO

end GraphLinear.KernelMachine
