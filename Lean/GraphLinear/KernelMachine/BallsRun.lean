import GraphLinear.KernelMachine.BallKernel
import GraphLinear.KernelMachine.BallLoop
import GraphLinear.KernelMachine.Cells
import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.FirstTestRun

/-!
# The kernel procedure on the machine: the contract of the balls

The program `ballsP` of the stage `balls` and its contract `balls_spec`: the radius
`d = 3 ℓ² = 3 r`, the array `1012` of the flags (`n` cells), the scratch arrays of the
timestamps (`1100`) and of the queue (`1101`), and the loop over the candidates
(`ballLoop_wp`). The flags are those of the retained candidates (`tab_flags_eq`). When the
first test passes, every search costs at most `64 (1 + Δ) ^ (3 r + 2)` and the `N*` searches
cost at most `64 n` in all, so the stage spends at most `73 n + 9` operations.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Decomp HEGraph Kernel Routines BallSearch BallKernel

/-- **The program of the stage `balls`** (variables `t + 1300, …, t + 1333`). -/
def ballsP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 1318) (t + 999) (t + 999)) <|
  .seq (.alu .add (t + 1317) (t + 1318) (t + 1318)) <|
  .seq (.alu .add (t + 1317) (t + 1317) (t + 1318)) <|
  .scope (a + 1012) t <|
  .seq (.scope (a + 1100) t <| .scope (a + 1101) t <| ballLoop t a) k

/-- **The contract of the stage `balls`.** -/
theorem balls_spec (R : Procs) (hR : R.balls = ballsP) :
    StageSpec (fun _ _ es _ _ t a => balls es R t a) fun G _ ℓ => FirstTest G ℓ := by
  intro n G _ es ℓ U loc t a w hes hF hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hK : σ.arr (a + 1004) = tab (n + 1) (koff G (rows es)) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [balls, ballsShape])
  have hHd : σ.arr (a + 1006) = tab (arcs G (rows es)).length
      (anum G (rows es) fun h => vnum G ((kernel G).head h)) := by
    rw [hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [balls, ballsShape])]
    exact eq_tab (by simp [atab])
  have hOp : σ.arr (a + 1007) = tab (arcs G (rows es)).length
      (anum G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h)) := by
    rw [hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [balls, ballsShape])]
    exact eq_tab (by simp [atab])
  have hC : σ.arr (a + 1011) = klist G (candidates G ℓ) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [balls, ballsShape])
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [balls, ballsShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (by simp [balls, ballsShape])
  have hl : σ.var (t + 999) = ℓ :=
    hH.var_eq (x := 999) (by unfold VL; mem_tac) (by simp [balls, ballsShape])
  have hNv : σ.var (t + 1220) = numCandidates G ℓ :=
    hH.var_eq (x := 1220) (by unfold VL; mem_tac) (by simp [balls, ballsShape])
  have hr12 : a + 1012 ∉ σ.live := hdead _ ⟨1012, Or.inr (by simp [balls, ballsShape]), rfl⟩
  have hr00 : a + 1100 ∉ σ.live :=
    hdead _ ⟨1100, Or.inl (by simp [balls, ballsShape, sc]), rfl⟩
  have hr01 : a + 1101 ∉ σ.live :=
    hdead _ ⟨1101, Or.inl (by simp [balls, ballsShape, sc]), rfl⟩
  have hpk : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hA := Cells.arcs_length_le_two_mul G es
  have hNn := Cells.numCandidates_le G ℓ
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right 4096 (Nat.succ_pos _)) hw
  have hd3 := FirstTest.three_sq_lt hℓ h4096
  have hl2 := FirstTest.pow_lt_of_le (show 2 ≤ 10 by norm_num) hℓ (by omega)
  have e2 : ℓ * ℓ = ℓ ^ 2 := by ring
  change WP w (R.balls t a k) _ σ
  rw [hR]
  wp_simp [ballsP, hl, hn, e2]
  set σ₀ := ((σ.setVar (t + 1318) (ℓ ^ 2)).setVar (t + 1317) (ℓ ^ 2 + ℓ ^ 2)).setVar (t + 1317)
    (ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 2) with hσ₀
  have hl₀ : σ₀.live = σ.live := by simp [hσ₀]
  have hu₁ : (σ₀.alloc (a + 1012) n).used = σ.used + n := by
    rw [HState.used_alloc _ (by rw [hl₀]; exact hr12)]
    simp [hσ₀]
  have hu₂ : ((σ₀.alloc (a + 1012) n).alloc (a + 1100) n).used = σ.used + n + n := by
    rw [HState.used_alloc _ (by simp [hl₀, hr00]), hu₁]
  refine ⟨hl2, by omega, by omega, hr12, by omega, hr00, by rw [hu₁]; omega, hr01,
    by rw [hu₂]; omega, ?_⟩
  set σ₃ := ((σ₀.alloc (a + 1012) n).alloc (a + 1100) n).alloc (a + 1101) n with hσ₃
  have hu₃ : σ₃.used = σ.used + n + n + n := by
    rw [hσ₃, HState.used_alloc _ (by simp [hl₀, hr01]), hu₂]
  have hdd : ℓ ^ 2 + ℓ ^ 2 + ℓ ^ 2 = 3 * seedRadius ℓ := by simp only [seedRadius]; ring
  have hmemC : ∀ v ∈ klist G (candidates G ℓ), ∃ y ∈ candidates G ℓ, vnum G y = v := by
    intro v hv
    simp only [klist, List.mem_map, Finset.mem_sort] at hv
    exact hv
  refine ((ballLoop_wp (n := n) (A := (arcs G (rows es)).length) (N := numCandidates G ℓ)
    (Δ := kernelMaxDegree G) (d := 3 * seedRadius ℓ)
    (K := 64 * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2)) (koff := koff G (rows es))
    (hd := anum G (rows es) fun h => vnum G ((kernel G).head h))
    (op := anum G (rows es) fun h => arcIdx G (rows es) ((kernel G).opp h))
    (C := klist G (candidates G ℓ))
    (by simp [hσ₃, hσ₀, h1]) (by simp [hσ₃, hσ₀, hNv]) (by simp [hσ₃, hσ₀, hdd])
    (by simp [hσ₃, hσ₀, hC]) (by simp [klist, numCandidates])
    (fun v hv => by obtain ⟨y, -, rfl⟩ := hmemC v hv; exact y.1.isLt)
    (by simp [hσ₃, hσ₀, hK]) (by simp [hσ₃, hσ₀, hHd]) (by simp [hσ₃, hσ₀, hOp])
    (by simp [hσ₃, hσ₀]) (by simp [hσ₃, hσ₀]) (by simp [hσ₃, hσ₀])
    (fun v hv => koff_bounds hv) (fun j hj => hd_lt hj)
    (fun v _ => length_outOf_le hG v)
    (fun v hv => by obtain ⟨y, hy, rfl⟩ := hmemC v hv; exact length_below_le hG hF hy)
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := hmemC v hv
      exact searchCost_le (one_le_maxDegree hy) (length_lay_le hG y))
    hNn (by omega) (by omega)).frame'.used_frame
    (by simp [ballLoop, ballRound, searchOne, layerStep, arcStep, finLoop, finStep, expLoop,
      forLoop, expRound, enq, deq, Stmt.Pushes])).mono
    fun c τ ⟨⟨⟨hc, hFl, hMl, hQl, K⟩, F⟩, hu⟩ => ?_
  -- the state after the release of the scratch arrays
  set τ' := (τ.free (a + 1101)).free (a + 1100) with hτ'
  have hne1 : a + 1101 ≠ a + 1100 := by omega
  have hlive : τ.live = (a + 1101) :: (a + 1100) :: (a + 1012) :: σ.live := by
    rw [F.live]
    simp [hσ₃, hl₀]
  have hτ'L : τ'.live = (a + 1012) :: σ.live := by simp [hτ', hlive]
  have hτ'U : τ'.used = σ.used + n := by
    have e1 := HState.used_free τ hlive (by simp [hr01])
    have e2 := HState.used_free (τ.free (a + 1101)) (A := a + 1100) (L := (a + 1012) :: σ.live)
      (by simp [hlive]) (by simp [hr00])
    simp only [HState.free_arr, hne1.symm, ↓reduceIte, hMl] at e2
    rw [hQl, hu, hu₃] at e1
    rw [hτ']
    omega
  have hτ'F : τ'.arr (a + 1012) = kflags G (retained G ℓ) := by
    have e1 : (a + 1012 = a + 1100) = False := by simp
    have e2 : (a + 1012 = a + 1101) = False := by simp
    simp only [hτ', HState.free_arr, e1, e2, ite_false, hFl, ballBit]
    exact tab_flags_eq hG ℓ
  -- the frame of the stage
  set A : ℕ → Prop := fun B => B = a + 1012 ∨ B = a + 1100 ∨ B = a + 1101 with hA
  have hW : ∀ i, 1300 ≤ i ∧ i < 1400 → win t 1300 1400 (t + i) :=
    fun i h => ⟨Nat.add_le_add_left h.1 t, Nat.add_lt_add_left h.2 t⟩
  have K₀ : Keeps (win t 1300 1400) A σ σ₃ := by
    rw [hσ₃, hσ₀]
    exact (((((((Keeps.refl σ).setVar (hW 1318 (by decide)) _).setVar
      (hW 1317 (by decide)) _).setVar (hW 1317 (by decide)) _).alloc (Or.inl rfl) _).alloc
      (Or.inr (Or.inl rfl)) _).alloc (Or.inr (Or.inr rfl)) _)
  have KK : Keeps (win t 1300 1400) A σ τ' := by
    rw [hτ']
    exact ((K₀.trans K).free (Or.inr (Or.inr rfl))).free (Or.inr (Or.inl rfl))
  have harrs : ∀ B, A B → (balls es R t a).arrs a B := by
    rintro B (rfl | rfl | rfl)
    · exact ⟨1012, Or.inr (by simp [balls, ballsShape]), rfl⟩
    · exact ⟨1100, Or.inl (by simp [balls, ballsShape, sc]), rfl⟩
    · exact ⟨1101, Or.inl (by simp [balls, ballsShape, sc]), rfl⟩
  refine (hk (fun h => h) τ' ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, KK.inp,
    ⟨KK.var, fun B hB => KK.arr B fun h => hB (harrs B h),
      by simpa [balls, ballsShape, Shape.new] using hτ'L, by simpa [balls] using hτ'U,
      KK.out, KK.tape, KK.head⟩⟩).mono fun c' τ'' hq => hQ _ _ _ ?_ hq
  · have hq : is 1012 (kflags G (retained G ℓ)) ∈ FL G es ℓ loc :=
      mem_FLK (by unfold FLK; mem_tac)
    have hi' : p.1 = 1012 := by simpa [balls, ballsShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
    exact hτ'F
  · simp [balls, ballsShape] at hx
  · have hX := (firstTest_iff G ℓ).1 hF
    rw [Fintype.card_fin] at hX
    have e : numCandidates G ℓ * (64 * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2) + 6) =
        64 * (numCandidates G ℓ * (1 + kernelMaxDegree G) ^ (3 * seedRadius ℓ + 2)) +
          6 * numCandidates G ℓ := by ring
    rw [e] at hc
    change _ ≤ 400 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
