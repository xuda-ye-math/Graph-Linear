import GraphLinear.KernelMachine.Contracts
import GraphLinear.Routines.CoreRun

/-!
# The kernel procedure on the machine: the leaf counts

The stage `leaves` of the kernel branch meets its contract (`leaves_spec`): its program copies
`n` and the constant one into the window of the library routine `Peel.leafCounts`, which
allocates the array `1010` and fills it with the numbers of neighbours of degree one
(`Peel.leafCount_eq`), in at most `15 n + 8` operations.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines

/-- The contract of the stage `leaves`. -/
theorem leaves_spec : StageSpec (fun _ _ es _ _ t a => leaves es t a) fun _ _ _ => True := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hrow := hH.1 _ (show _ ∈ FL G es ℓ loc from List.mem_append_left _ (by unfold FL0; mem_tac))
    (show 2 ∈ [2, 3] by decide)
  have h3 : σ.arr (a + 3) = tab (n + 1) (off (half (vals es))) :=
    hH.arr_eq (List.mem_append_left _ (by unfold FL0; mem_tac)) (show 3 ∈ [2, 3] by decide)
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (show 0 ∈ [0, 1, 4] by decide)
  have hres : a + 1010 ∉ σ.live := hdead _ ⟨1010, Or.inr (by simp [leaves, leavesShape]), rfl⟩
  have hes2 : ∀ e ∈ vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hR := Peel.isRowsOf_row_half hes
  have hofs : Peel.ofs (rows es) n = 2 * es.length := by
    rw [rows, Peel.ofs_row, off_eq_length (fst_mem_half hes2), length_half]
    simp [vals]
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  change WP w (leavesP t a k) _ σ
  wp_simp [leavesP, hn]
  refine ⟨by omega, by omega, ?_⟩
  set σ₃ := ((σ.setVar (t + 1201) 0).setVar (t + 1200) n).setVar (t + 1202) 1 with hσ₃
  refine Peel.leafCounts_wp (R := rows es) (n := n) hR.symRows (by simp [hσ₃, hofs]; omega)
    (by omega) (by omega) (by simp [hσ₃]) (by simp [hσ₃])
    (by simpa [hσ₃, rows, Peel.ofs_row] using h3)
    (fun v hv j hj => by simpa [hσ₃, rows, Peel.ofs_row] using hrow.2 v hv j hj)
    (by simpa [hσ₃] using hres)
    fun τ hτ => ?_
  have hcnt : τ.arr (a + 1010) = List.ofFn fun v => leafCount G v := by
    rw [hτ.cnt, List.ofFn_eq_map, tab, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun v _ => (Peel.leafCount_eq hR v).symm
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c τ' hq c₀ hc₀ => hQ _ _ _ ?_ (by simpa using hq)
  · have hq : is 1010 (List.ofFn fun v => leafCount G v) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    have hi' : p.1 = 1010 := by simpa [leaves, leavesShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
    exact hcnt
  · simp [leaves, leavesShape] at hx
  · rw [hτ.inp]
    simp [hσ₃]
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : ¬ (t + 1200 ≤ x ∧ x < t + 1220) := hx
      rw [hτ.var x (by omega)]
      simp [hσ₃, show x ≠ t + 1202 by omega, show x ≠ t + 1200 by omega,
        show x ≠ t + 1201 by omega]
    · rw [hτ.arr B fun h => hB ⟨1010, Or.inr (by simp [leaves, leavesShape]), h⟩]
      simp [hσ₃]
    · rw [hτ.live]
      simp [hσ₃, leaves, leavesShape, Shape.new]
    · rw [hτ.used]
      simp [hσ₃, leaves]
    · rw [hτ.out]
      simp [hσ₃]
    · rw [hτ.tape]
      simp [hσ₃]
    · rw [hτ.head]
      simp [hσ₃]
  · change 1 + (1 + (1 + (c + c₀))) ≤ 20 * (n + es.length + 1) + c
    omega

end GraphLinear.KernelMachine
