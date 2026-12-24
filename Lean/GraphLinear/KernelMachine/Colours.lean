import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.ColLink

/-!
# The kernel procedure on the machine: the stage of the colours

The program `coloursP` of the stage `colours` (`kernel def::messages`, `def::trial`) is the
program `ColPasses.colProg`: the ranks of the pairs of the messages, the two least ranks arriving
at every kernel vertex, the keys and their dense ranks, the counts of the ranks, the positions,
the ranks `1016`, the flags `1017` of `Q`, the positions `1018`, the named list `1019`, the list
`1020` of `Q`, the number `u` in `1800`, the bit of the second test in `1801` and the number of
named vertices in `1802`. On the tables of the kernel these are the values of the kernel
specification (`ColLink`). The stage meets its contract with the cost `3000 (n + m + 1)`
(`colours_spec`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input External Structured Structured.Incidence Decomp HEGraph Kernel
open Routines ColPasses ColLink

/-- The program of the stage `colours`. -/
def coloursP (t a : ℕ) (k : Stmt) : Stmt := colProg t a k

/-- The contract of the stage `colours`. -/
theorem colours_spec (R : Procs) (hR : R.colours = coloursP) :
    StageSpec (fun G _ es ℓ _ t a => colours G es ℓ R t a) fun G _ ℓ => FirstTest G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  set A := (arcs G (rows es)).length with hAdef
  set T := tabs G (rows es) ℓ with hT
  -- the facts of the table
  have hV : ∀ x v, (x, v) ∈ VL G es ℓ U → x ∈ coloursShape.needV → σ.var (t + x) = v :=
    fun x v hx hn => hH.var_eq hx hn
  have hn : σ.var t = T.n := hV 0 n (by unfold VL; mem_tac) (by simp [coloursShape])
  have hone : σ.var (t + 4) = 1 := hV 4 1 (by unfold VL; mem_tac) (by simp [coloursShape])
  have hl : σ.var (t + 999) = ℓ := hV 999 ℓ (by unfold VL; mem_tac) (by simp [coloursShape])
  have hA : σ.var (t + 1000) = T.A :=
    hV 1000 A (by unfold VL; mem_tac) (by simp [coloursShape])
  have hS : σ.var (t + 1400) = T.S :=
    hV 1400 _ (by unfold VL; mem_tac) (by simp [coloursShape])
  have hF : ∀ i c, is i c ∈ FLK G es ℓ loc → i ∈ coloursShape.needA → σ.arr (a + i) = c :=
    fun i c hi hn => hH.arr_eq (mem_FLK hi) hn
  have hbr : σ.arr (a + 1001) = tab T.n T.br := by
    rw [hF 1001 _ (by unfold FLK; mem_tac) (by simp [coloursShape])]
    exact eq_tab (by simp [hT, tabs])
  have hko : σ.arr (a + 1004) = tab (T.n + 1) T.ko :=
    hF 1004 _ (by unfold FLK; mem_tac) (by simp [coloursShape])
  have hop : σ.arr (a + 1007) = tab T.A T.op := by
    rw [hF 1007 _ (by unfold FLK; mem_tac) (by simp [coloursShape]), MsgKernel.atab_eq_tab]
    rfl
  have hsn : σ.arr (a + 1013) = tab T.n T.sn := by
    rw [hF 1013 _ (by unfold FLK; mem_tac) (by simp [coloursShape]), MsgKernel.ktab_eq_tab]
    rfl
  have hlen : σ.arr (a + 1014) = tab T.A T.len := by
    rw [hF 1014 _ (by unfold FLK; mem_tac) (by simp [coloursShape]), MsgKernel.atab_eq_tab]
    rfl
  have hnm : σ.arr (a + 1015) = tab T.A T.nm := by
    rw [hF 1015 _ (by unfold FLK; mem_tac) (by simp [coloursShape]), MsgKernel.atab_eq_tab]
    rfl
  -- sizes
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    rw [rows, show Peel.ofs (row (half (vals es))) = off (half (vals es)) from rfl,
      off_eq_length (fst_mem_half hes2), length_half]
    simp [vals]
  have hA2 : A ≤ 2 * es.length := by
    have := MsgKernel.koff_le_ofs G (rows es) n
    rw [MsgKernel.koff_n, hofs] at this
    exact this
  have hSn : #(seeds G ℓ) ≤ n := ColKey.card_seeds_le ℓ
  have hTn : T.n = n := rfl
  have hTA : T.A = A := rfl
  have hTS : T.S = #(seeds G ℓ) := rfl
  -- dead arrays
  have hd : ∀ i, (1100 ≤ i ∧ i < 1300) ∨ (1016 ≤ i ∧ i ≤ 1020) → a + i ∉ σ.live := by
    intro i hi
    refine hdead _ ⟨i, ?_, rfl⟩
    rcases hi with hi | hi
    · exact Or.inl (by simp [colours, coloursShape, sc]; omega)
    · exact Or.inr (by simp [colours, coloursShape]; omega)
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  -- the facts of the tables
  have hopA : ∀ j < T.A, T.op j < T.A := fun j hj => by
    simp only [hT, tabs, ColArcs.opT]
    rw [MsgKernel.anum_lt G hj]
    exact arcIdx_lt G hG _
  have hlenA : ∀ i < T.A, T.len i ≤ T.A := fun i hi => by
    simp only [hT, tabs, ColArcs.lenT]
    rw [MsgKernel.anum_lt G hi]
    exact ColArcs.msg_len_le G hG ℓ _
  have hnmS : ∀ i < T.A, T.nm i ≤ T.S := fun i hi => by
    simp only [hT, tabs, ColArcs.nmT]
    rw [MsgKernel.anum_lt G hi]
    have := ColArcs.msg_name_lt G ℓ ((arcs G (rows es))[i])
    omega
  have hsnB : ∀ v < T.n, T.sn v ≤ T.A + T.n + 1 := fun v hv => by
    by_cases hk : ∃ x : KVert G, x.1.val = v
    · obtain ⟨x, rfl⟩ := hk
      rw [sn_eq]
      have := MsgKernel.seedName_lt G ℓ (x := x)
      by_cases hs : x ∈ seeds G ℓ
      · simp only [bit, hs, ↓reduceIte, one_mul]
        have := this hs
        rw [hTn]
        omega
      · simp [bit, hs]
    · have : T.sn v = 0 := by
        simp only [hT, tabs]
        rw [MsgKernel.sn_eq G ℓ hv]
        split_ifs with hK
        · exact absurd ⟨⟨⟨v, hv⟩, hK⟩, rfl⟩ hk
        · rfl
      omega
  obtain ⟨np1, np2, np3⟩ := named_props (G := G) (R := rows es) (ℓ := ℓ) hG
  change WP w (R.colours t a k) _ σ
  rw [hR]
  refine col_wp (T := T) (L := numsL G ℓ) (ℓ := ℓ) hQ hn hone hl hA hS hbr hko hop hsn hlen hnm
    hd (by rw [hTn, hTA, hTS]; omega) (MsgKernel.koff_mono G _) (le_of_eq (MsgKernel.koff_n G _))
    hopA hlenA hnmS hsnB (by rw [hTn, hTA, hTS]; omega) (by omega) (length_numsL hG) np1 np2 np3
    fun τ hg => ?_
  have hkeep : 3 * T.n + (numsL G ℓ).length + (flagged T.fl T.n).length =
      3 * n + (namedList G ℓ).length + numAmbiguous G ℓ := by
    rw [hTn, flagged_eq hG, length_klist]
    simp [numsL, numAmbiguous]
  have h16 : is 1016 (ktab G (chiRank G ℓ)) ∈ FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
  have h17 : is 1017 (kflags G (ambiguousSet G ℓ)) ∈ FL G es ℓ loc :=
    mem_FLK (by unfold FLK; mem_tac)
  have h18 : is 1018 (ktab G (namedPos G ℓ)) ∈ FL G es ℓ loc := mem_FLK (by unfold FLK; mem_tac)
  have h19 : is 1019 ((namedList G ℓ).map (vnum G)) ∈ FL G es ℓ loc :=
    mem_FLK (by unfold FLK; mem_tac)
  have h20 : is 1020 (klist G (ambiguousSet G ℓ)) ∈ FL G es ℓ loc :=
    mem_FLK (by unfold FLK; mem_tac)
  have X := hg.ext
  rw [hkeep] at X
  refine (hk (by simp [colours]) τ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, hg.inp,
    X.mono (fun x h => h) fun B hB => ?_⟩).mono fun c τ' hq => hQ _ _ _ ?_ hq
  · simp only [colours, coloursShape, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi | hi | hi
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h16 hi
      show τ.arr (a + 1016) = _
      rw [hg.arr_c, hTn]
      exact cv_tab hG
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h17 hi
      show τ.arr (a + 1017) = _
      rw [hg.arr_f, hTn]
      exact fl_tab hG
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h18 hi
      show τ.arr (a + 1018) = _
      rw [hg.arr_p, hTn]
      exact np_tab hG
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h19 hi
      show τ.arr (a + 1019) = _
      exact hg.arr_L
    · obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp h20 hi
      show τ.arr (a + 1020) = _
      rw [hg.arr_Q]
      exact flagged_eq hG
  · obtain ⟨x, v⟩ := p
    simp only [colours, coloursShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [VL] at hp <;> subst hp
    · exact hg.var_u.trans (u_eq hG)
    · exact hg.var_test.trans (test_eq hG)
    · rw [hg.var_named]
      show pc T.cnt T.n = (namedList G ℓ).length
      rw [hTn, ← length_numsL hG]
      simp [numsL]
  · obtain ⟨i, hi, rfl⟩ : ∃ i, ((1100 ≤ i ∧ i < 1300) ∨ (1016 ≤ i ∧ i ≤ 1020)) ∧ B = a + i := by
      simp only [AsS, AsC] at hB
      refine ⟨B - a, ?_, by omega⟩
      omega
    rcases hi with hi | hi
    · exact ⟨i, Or.inl (by simp [colours, coloursShape, sc]; omega), rfl⟩
    · exact ⟨i, Or.inr (by simp [colours, coloursShape]; omega), rfl⟩
  · simp only [colours]
    rw [hTn, hTA, hTS]
    omega

end GraphLinear.KernelMachine
