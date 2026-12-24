import GraphLinear.Pilot.Bound
import GraphLinear.Pilot.Code
import GraphLinear.Routines.Frames

/-!
# The numbering of the pilot

`number W t a k` allocates the numbering `Π` (array `a + 4`, `n` cells) and fills it with a
numbering `π` onto the canonical form `canonPilot F n X`, then runs `k`: when two rounds of
refinement give a discrete colouring (the bit in `t + 9`), `Π` is a copy of the colours after
round two (`copyColours`, which are their own labelling); otherwise the graph is canonized by the
tape program of the Wiebking hypothesis (`Routines.Tape.canonize` with `n` in `t + 20`, which
writes the encoding of the graph on the tape, calls `W` and reads the permutation back).

`number_runs`: the routine costs at most `10 (n + 1)` operations in the discrete case and
`10 (n + 1) + 110 (n + 1)² + f A j n + regBound W` otherwise (`fallbackCost`), and leaves the
tape blank with the head at `0`.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine Routines.Tape

variable {w : ℕ}

/-- **The numbering.** -/
def number (W : Program) (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 20) t (t + 4)) <|
    .ite (t + 9) (.scope (a + 4) t (.seq (copyColours t a) k)) (canonize W (t + 20) a k)

/-- Copying the colours after round two into `Π` costs at most `5 n + 3` operations. -/
theorem copyColours_wp {t a n : ℕ} {σ : HState} (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (h9 : (σ.arr (a + 9)).length = n) (h4 : (σ.arr (a + 4)).length = n) (hw : n + 1 < 2 ^ w) :
    WP w (copyColours t a) (fun c τ => c ≤ 5 * n + 3 ∧ τ.arr (a + 4) = σ.arr (a + 9)) σ := by
  refine forLoop_wp_const n (fun k ρ => ρ.arr (a + 9) = σ.arr (a + 9) ∧
      ρ.arr (a + 4) = tab n (fun i => if i < k then (σ.arr (a + 9))[i]?.getD 0
        else (σ.arr (a + 4))[i]?.getD 0)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hn h1 hw
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ⟨rfl, ?_⟩
    (fun k ρ hk ⟨hL, hP⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨hL, hP⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab h4
  · wp_simp [hi, hL, hP, show a + 9 ≠ a + 4 by omega]
    refine ⟨by omega, by simpa using hk, by omega, ?_⟩
    rw [set_tab]
    refine tab_congr fun i hi' => ?_
    rw [Function.update_apply]
    by_cases h₁ : i = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hP]
    refine (tab_congr fun i hi => ?_).trans (eq_tab h9).symm
    simp [hi]

/-- **The numbering.** Cost `10 (n + 1)`, plus `110 (n + 1)² + f A j n + regBound W` in the
fallback; the tape is blank with the head at `0` before and after. -/
theorem number_runs {A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}
    (hW : WiebkingSpec A j W κW F) (t a : ℕ) {n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) :
    Runs w (number W t a)
      (fun σ => HasRows t a n (vals es) σ ∧ σ.var (t + 9) = discBit X ∧
        σ.arr (a + 9) = List.ofFn (mrounds X 2) ∧ a + 4 ∉ σ.live ∧ a + 6 ∉ σ.live ∧
        σ.arr (a + 6) = [] ∧ σ.used + n < 2 ^ w ∧ 4 * (n + n * n + 1) < 2 ^ w ∧
        κW * Scales.b n ≤ w ∧ σ.tape = (fun _ => false) ∧ σ.head = 0)
      (fun _ => False)
      (fun σ τ => (∃ π : Equiv.Perm (Fin n), π • X = canonPilot F n X ∧
          τ.arr (a + 4) = permWords π) ∧ τ.inp = σ.inp ∧
        Ext (win t 20 40) (· = a + 4) [a + 4] n σ τ)
      (fun _ => 10 * (n + 1) + fallbackCost A j (Program.regBound W) n X) := by
  rintro k Q σ hQ ⟨hR, h9, hc, hl4, hl6, hM, hcap, hw, hwW, hT, hh⟩ - hk
  have hk' := hk not_false
  have hn := hR.var_n
  have h1 := hR.var_one
  have hmn : es.length ≤ n * n := by rw [hes.length_eq]; exact edgeCount_le_sq X
  rw [number, wp_seq, wp_alu]
  simp only [AluOp.eval, hn, h1, Nat.mul_one]
  refine ⟨by nlinarith, ?_⟩
  set σ₁ := σ.setVar (t + 20) n with hσ₁
  rw [wp_ite]
  by_cases hd : IsDiscrete (mrounds X 2)
  · -- the discrete case: copy the colours
    have hb : σ₁.var (t + 9) ≠ 0 := by simp [hσ₁, h9, discBit_of_isDiscrete hd]
    simp only [hb, ↓reduceIte]
    simp only [wp_scope, hσ₁, HState.setVar_var, Function.update_of_ne
      (show t ≠ t + 20 by omega), hn, HState.setVar_live]
    refine ⟨hl4, by simpa using hcap, ?_⟩
    rw [wp_seq]
    set σ₂ := (σ.setVar (t + 20) n).alloc (a + 4) n with hσ₂
    refine (((copyColours_wp (n := n) (σ := σ₂) (by simp [hσ₂, hn]) (by simp [hσ₂, h1])
      (by simp [hσ₂, hc]) (by simp [hσ₂]) (by nlinarith)).frame').used_frame
      fun B _ => by simp [copyColours, forLoop, Stmt.Pushes]).mono
      fun c₁ τ ⟨⟨⟨hc₁, ha₄⟩, hf⟩, hu⟩ => ?_
    obtain ⟨hπ, hπw⟩ := numbers_of_isDiscrete F hd
    have hv : ∀ x, ¬ win t 20 40 x → τ.var x = σ.var x := fun x hx => by
      simp only [win] at hx
      rw [hf.var x (by simp [copyColours, forLoop, Stmt.Assigns]; omega)]
      simp [hσ₂, show x ≠ t + 20 by omega]
    have e : Ext (win t 20 40) (· = a + 4) [a + 4] n σ τ :=
      { var := hv
        arr := fun B hB => by
          rw [hf.arr B (by simp [copyColours, forLoop, Stmt.Writes]; omega)]
          simp [hσ₂, show B ≠ a + 4 from hB]
        live := by rw [hf.live]; simp [hσ₂]
        used := by rw [hu, hσ₂, HState.used_alloc _ (by simpa using hl4)]; simp
        out := by rw [hf.out (by simp [copyColours, forLoop, Stmt.Prints])]; simp [hσ₂]
        tape := by
          rw [(hf.tape (by simp [copyColours, forLoop, Stmt.Moves])).1]; simp [hσ₂]
        head := by
          rw [(hf.tape (by simp [copyColours, forLoop, Stmt.Moves])).2]; simp [hσ₂] }
    refine (hk' τ ⟨⟨labelling (mrounds X 2), hπ, by rw [ha₄, hσ₂]; simp [hc, hπw]⟩,
      by rw [hf.inp (by simp [copyColours, forLoop, Stmt.Reads])]; simp [hσ₂], e⟩).mono
      fun c τ' h => ?_
    refine hQ _ _ _ ?_ (by simpa using h)
    rw [fallbackCost_of_isDiscrete _ _ _ hd]
    omega
  · -- the fallback: canonize by the tape program
    have hb : σ₁.var (t + 9) = 0 := by simp [hσ₁, h9, discBit_of_not_isDiscrete hd]
    simp only [hb, ↓reduceIte]
    obtain ⟨-, htime, hlab⟩ := hW.writes hwW X
    refine canonize_wp hW hes hwW (by nlinarith) (by nlinarith) (by simpa [hσ₁] using hcap)
      (by simp [hσ₁]) (by simpa [hσ₁] using hR.offs) (by simpa [Placed, hσ₁] using hR.placed)
      (by simpa [hσ₁] using hl4) (by simpa [hσ₁] using hl6) (by simpa [hσ₁] using hM)
      (by simpa [hσ₁] using hT) (by simpa [hσ₁] using hh) fun τ hD => ?_
    have e : Ext (win t 20 40) (· = a + 4) [a + 4] n σ τ :=
      { var := fun x hx => by
          simp only [win] at hx
          rw [hD.var x (by omega)]
          simp [hσ₁, show x ≠ t + 20 by omega]
        arr := fun B hB => by rw [hD.arr B hB]; simp [hσ₁]
        live := by rw [hD.live]; simp [hσ₁]
        used := by rw [hD.used]; simp [hσ₁]
        out := by rw [hD.out]; simp [hσ₁]
        tape := by rw [hD.tape, hT]
        head := by rw [hD.head, hh] }
    have hπ : tapeLabel w W X • X = canonPilot F n X := by
      rw [canonPilot_of_not_isDiscrete F hd, hlab]
    refine (hk' τ ⟨⟨tapeLabel w W X, hπ, by rw [hD.perm, permWords_eq_tab]⟩,
      by rw [hD.inp]; simp [hσ₁], e⟩).mono fun c τ' h => ?_
    refine hQ _ _ _ ?_ (by simpa using h)
    rw [fallbackCost_of_not_isDiscrete _ _ _ hd]
    nlinarith

end GraphLinear.Pilot
