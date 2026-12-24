import GraphLinear.KernelMachine.CycBlockP

/-!
# The kernel procedure on the machine: the block of the pure cycles

`cycBlock_spec`: the program `cycBlockP` meets the contract of the stage `cycBlock` for every
routine `S` of Shiloach's theorem with the constant `cS`. The count of the block is the number
of vertices of the part of the pure cycles (`cycCountPhase_wp`), the output array holds `cycOut`
(`cycBody_wp`), which is a block of the pure cycles (`exists_isPartBlock_cycOut`), and the cost
is at most `(3 cS + regBound S + 4000) X`: the calls of Shiloach's routine cost at most
`2 cS (P + C) + 2 C regBound S` for `P` vertices on `C` pure cycles, and `3 C ≤ P ≤ n`.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
  Routines

set_option maxHeartbeats 4000000 in
/-- **The contract of the stage `cycBlock`.** -/
theorem cycBlock_spec (R : Procs) (hR : R.cycBlock = cycBlockP) (cS : ℕ) (S : Program)
    (hS : ShiloachSpec cS S) :
    StageSpec (fun G _ es _ _ t a => cycBlock G es R t a cS S)
      fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes hacc hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -, -⟩ := hp
  -- the facts read by the stage
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [cycBlock, cycBlockShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [cycBlock, cycBlockShape])
  have a2 := hH.1 (2, fun l => l.length = (half (vals es)).length ∧ ∀ v < n,
      ∀ k < deg (half (vals es)) v, l[off (half (vals es)) v + k]? = (rows es v)[k]?)
    (List.mem_append_left _ (by unfold FL0; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a3 : σ.arr (a + 3) = tab (n + 1) (off (half (vals es))) :=
    hH.arr_eq (List.mem_append_left _ (by unfold FL0; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a1000 : σ.arr (a + 1000) = List.ofFn fun v => coreDeg G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a1002 : σ.arr (a + 1002) = List.ofFn (dpar G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a1003 : σ.arr (a + 1003) = List.ofFn (kind G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a1021 : σ.arr (a + 1021) = List.ofFn (decoForest G).levelRank :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [cycBlock, cycBlockShape])
  have a1022 : σ.arr (a + 1022) = List.ofFn fun v => bit (v ∈ core G) * coreRank G v :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [cycBlock, cycBlockShape])
  rw [ofFn_eq_tab] at a1000 a1002 a1003 a1021 a1022
  have hdl : ∀ i, (1100 ≤ i ∧ i < 1300) ∨ i = 1035 → a + i ∉ σ.live := fun i hi =>
    hdead _ ⟨i, by
      rcases hi with hi | rfl
      · exact Or.inl (by simp only [cycBlock, cycBlockShape, sc, List.mem_range'_1]; omega)
      · exact Or.inr (by simp [cycBlock, cycBlockShape]), rfl⟩
  have hcap' : σ.used + (cS + 512) * (n + es.length + 1) < 2 ^ w := hcap
  have hRw : Peel.IsRowsOf G (row (half (vals es))) := Peel.isRowsOf_row_half hes
  have hHn : ∀ p ∈ half (vals es), p.1 < n := fst_mem_half fun e he => by
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact ⟨e'.1.2, e'.2.2⟩
  have hHl : (half (vals es)).length = 2 * es.length := by
    rw [length_half]; simp [vals]
  show WP w (R.cycBlock cS S t a k) (fun c τ' => Q c τ'.out) σ
  rw [hR]
  wp_simp [cycBlockP, hn, h1]
  have hX : 4096 * (n + es.length + 1) < 2 ^ w := hw
  have hpk : 512 * (n + es.length + 1) + cS * (n + es.length + 1) =
      (cS + 512) * (n + es.length + 1) := by ring
  have hcn : cS * (n + 1) ≤ cS * (n + es.length + 1) := Nat.mul_le_mul_left _ (by omega)
  have hle : #(cycPart G) ≤ n := by simpa using card_le_univ (cycPart G)
  refine ⟨by omega, ?_⟩
  set σ1 := (σ.setVar (t + 2901) 0).setVar (t + 2902) (n + 1) with hσ1
  have e1 : ∀ i, σ1.arr (a + i) = σ.arr (a + i) := fun i => by simp [hσ1]
  refine (((cycCountPhase_wp hRw (σ := σ1) (by simp [hσ1, hn]) (by simp [hσ1, h1])
    (by simp [hσ1]) (by simp [hσ1]) (by rw [e1, a1002]) (by rw [e1, a1021]) (by rw [e1, a1003])
    (fun i h h' => by simpa [hσ1] using hdl i (Or.inl ⟨h, by omega⟩)) (by simp [hσ1]; omega)
    (by omega)).frame').used_frame fun B _ => cycCountPhase_syn.2.2.2 B).mono ?_
  rintro c1 τ1 ⟨⟨⟨hc1, hcnt⟩, hf1⟩, hu1⟩
  have v1 : ∀ x, (x < t + 2910 ∨ t + 2938 < x) → τ1.var x = σ1.var x := fun x hx =>
    hf1.var x fun h => by have := cycCountPhase_assigns h; omega
  have r1 : ∀ B, (B < a + 1100 ∨ a + 1300 ≤ B) → τ1.arr B = σ1.arr B := fun B hB =>
    hf1.arr B fun h => by have := cycCountPhase_writes h; omega
  have l1 : τ1.live = σ.live := by rw [hf1.live]; simp [hσ1]
  have u1 : τ1.used = σ.used := by rw [hu1]; simp [hσ1]
  have z1 : τ1.var (t + 2901) = 0 := by rw [v1 _ (by omega)]; simp [hσ1]
  rw [z1, hcnt, Nat.add_zero]
  refine ⟨by omega, by rw [l1]; exact hdl 1035 (Or.inr rfl), by rw [u1]; omega, ?_⟩
  set ρ2 := (τ1.setVar (t + 2900) #(cycPart G)).alloc (a + 1035) #(cycPart G) with hρ2
  have e2 : ∀ i, i ≠ 1035 → (i < 1100 ∨ 1300 ≤ i) → ρ2.arr (a + i) = σ.arr (a + i) :=
    fun i hi hi' => by
      rw [hρ2, HState.alloc_arr, ite_eq_right (by omega), HState.setVar_arr, r1 _ (by omega), e1]
  have hcdw : ∀ x < n, ext0 (coreDeg G) x < 2 ^ w := fun x hx => by
    simp only [ext0, hx, ↓reduceDIte]
    have := (coreGraph G).degree_lt_card_verts ⟨x, hx⟩
    simp only [Fintype.card_fin] at this
    exact lt_of_lt_of_le (show coreDeg G ⟨x, hx⟩ < n from this) (by omega)
  have hl2 : ρ2.live = (a + 1035) :: σ.live := by simp [hρ2, l1]
  have hu2 : ρ2.used = σ.used + #(cycPart G) := by
    rw [hρ2, HState.used_alloc _ (by simpa [l1] using hdl 1035 (Or.inr rfl))]
    simp [u1]
  obtain ⟨hcsf, hP, hC⟩ := cycScan_facts (G := G) hRw
  have h3C := (cycScan_more (G := G) hRw).2
  refine (((cycBody_wp hS hRw hHn (ρ := ρ2) (by simp [hρ2, v1 t (by omega), hσ1, hn])
    (by simp [hρ2, v1 (t + 4) (by omega), hσ1, h1]) (by simp [hρ2, z1])
    (by simp [hρ2, v1 (t + 2902) (by omega), hσ1])
    (by rw [e2 2 (by omega) (by omega)]; exact a2.2) (by rw [e2 3 (by omega) (by omega), a3])
    (by rw [e2 1000 (by omega) (by omega), a1000]) (by rw [e2 1002 (by omega) (by omega), a1002])
    (by rw [e2 1003 (by omega) (by omega), a1003]) (by rw [e2 1021 (by omega) (by omega), a1021])
    (by rw [e2 1022 (by omega) (by omega), a1022]; rfl) (by simp [hρ2])
    (fun i h h' => by rw [hl2]; simp only [List.mem_cons, not_or]
                      exact ⟨by omega, hdl i (Or.inl ⟨h, by omega⟩)⟩) hcdw
    (by rw [hu2]; omega) (by rw [hHl]; omega)).frame').used_frame
    fun B _ => cycBody_syn.2.2.2 B).mono ?_
  rintro c2 τ2 ⟨⟨⟨hc2, hO⟩, hf2⟩, hu2'⟩
  obtain ⟨hsR, hsP, hsM, -⟩ := cycBody_syn (cS := cS) (S := S) (t := t) (a := a)
  have v2 : ∀ x, (x < t + 2910 ∨ t + 3068 < x) → τ2.var x = ρ2.var x := fun x hx =>
    hf2.var x fun h => by have := cycBody_assigns h; omega
  have r2 : ∀ B, B ≠ a + 1035 → (B < a + 1100 ∨ a + 1300 ≤ B) → τ2.arr B = ρ2.arr B :=
    fun B hB hB' => hf2.arr B fun h => by have := cycBody_writes h; omega
  obtain ⟨L, hL, hLe⟩ := exists_isPartBlock_cycOut G hRw
  have hVL : (VL G es ℓ U).map Prod.fst =
      [0, 1, 4, 998, 999, 1000, 1001, 1002, 1220, 1221, 1222, 1400, 1800, 1801, 1802, 2900,
        3200] := rfl
  have hVLn : ((VL G es ℓ U).map Prod.fst).Nodup := by rw [hVL]; decide
  have h2900 : ((2900, #(cycPart G)) : ℕ × ℕ) ∈ VL G es ℓ U := by unfold VL; mem_tac
  have h1035 : ((1035, fun l => ∃ L, IsPartBlock G (fun _ => Necklace.Necklaces.canonRel)
      (cycPart G) L ∧ l = L.map Fin.val) : ℕ × (List ℕ → Prop)) ∈ FL G es ℓ loc :=
    mem_FLK (by unfold FLK; mem_tac)
  refine (hk (fun h => h) τ2 ⟨⟨fun p hp hi => ?_, fun p hp hi => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1035 := by simpa [cycBlock, cycBlockShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h1035 hi'
    exact ⟨L, hL, hO.trans hLe⟩
  · have hi' : p.1 = 2900 := by simpa [cycBlock, cycBlockShape] using hi
    obtain rfl := eq_of_fst_eq hVLn hp h2900 hi'
    show τ2.var (t + 2900) = #(cycPart G)
    rw [v2 _ (by omega)]
    simp [hρ2]
  · rw [hf2.inp hsR]
    simp only [hρ2, HState.alloc_inp, HState.setVar_inp]
    rw [hf1.inp cycCountPhase_syn.1]
    simp [hσ1]
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : ¬ (t + 2900 ≤ x ∧ x < t + 3200) := hx
      rw [v2 x (by omega)]
      simp only [hρ2, HState.alloc_var, HState.setVar_apply, ite_eq_right
        (show x ≠ t + 2900 by omega)]
      rw [v1 x (by omega)]
      simp [hσ1, show x ≠ t + 2901 by omega, show x ≠ t + 2902 by omega]
    · have hB1 : B ≠ a + 1035 := fun h =>
        hB ⟨1035, Or.inr (by simp [cycBlock, cycBlockShape]), h⟩
      have hB2 : B < a + 1100 ∨ a + 1300 ≤ B := by
        by_contra hc
        refine hB ⟨B - a, Or.inl ?_, by omega⟩
        simp only [cycBlock, cycBlockShape, sc, List.mem_range'_1]
        omega
      rw [r2 B hB1 hB2]
      simp only [hρ2, HState.alloc_arr, ite_eq_right hB1, HState.setVar_arr]
      rw [r1 B hB2]
      simp [hσ1]
    · rw [hf2.live, hl2]
      simp [cycBlock, cycBlockShape, Shape.new]
    · rw [hu2', hu2]
      simp [cycBlock]
    · rw [hf2.out hsP]
      simp only [hρ2, HState.alloc_out, HState.setVar_out]
      rw [hf1.out cycCountPhase_syn.2.1]
      simp [hσ1]
    · rw [(hf2.tape hsM).1]
      simp only [hρ2, HState.alloc_tape, HState.setVar_tape]
      rw [(hf1.tape cycCountPhase_syn.2.2.1).1]
      simp [hσ1]
    · rw [(hf2.tape hsM).2]
      simp only [hρ2, HState.alloc_head, HState.setVar_head]
      rw [(hf1.tape cycCountPhase_syn.2.2.1).2]
      simp [hσ1]
  · show _ ≤ (3 * cS + Program.regBound S + 4000) * (n + es.length + 1) + c'
    set P := (cycScan (row (half (vals es))) (ext0 (coreDeg G)) (ext0 (kind G)) n).flatten.length
    set C := (cycScan (row (half (vals es))) (ext0 (coreDeg G)) (ext0 (kind G)) n).length
    have k1 : 2 * cS * (P + C) ≤ 3 * cS * (n + es.length + 1) := by
      have : 2 * (P + C) ≤ 3 * (n + es.length + 1) := by omega
      calc 2 * cS * (P + C) = cS * (2 * (P + C)) := by ring
        _ ≤ cS * (3 * (n + es.length + 1)) := Nat.mul_le_mul_left _ this
        _ = 3 * cS * (n + es.length + 1) := by ring
    have k2 : C * (2 * Program.regBound S) ≤ Program.regBound S * (n + es.length + 1) := by
      calc C * (2 * Program.regBound S) = Program.regBound S * (2 * C) := by ring
        _ ≤ Program.regBound S * (n + es.length + 1) := Nat.mul_le_mul_left _ (by omega)
    have k3 : (3 * cS + Program.regBound S + 4000) * (n + es.length + 1) =
        3 * cS * (n + es.length + 1) + Program.regBound S * (n + es.length + 1) +
          4000 * (n + es.length + 1) := by ring
    rw [hHl] at hc2
    omega

end GraphLinear.KernelMachine
