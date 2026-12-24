import GraphLinear.DriverV2.Contracts
import GraphLinear.Driver.Label

/-!
# The driver of the new algorithm: the labelling phase on the first graph

When the shortcut fails, the labelling phase runs on the incidence lists of the working graph
(bases `t + 200`, `a + 100`): the kernel procedure; on its decline the second procedure in the
block `t + 4000`, `a + 3000` (`6000` variables, `2000` arrays); on a failed naming the
canonization of the whole working graph by the tape program. The numbering of the branch taken
is copied into the array `a + 4` (`labelG`).

`labelG_wp`: the continuation of the branch `br` taken on `G` starts in a state described by
`Labelled` (an admissible numbering of the working graph in `a + 4`, the number of ambiguous
kernel vertices on the kernel branch, the recorded data of the second procedure on the other
branches, and the frame), after at most `LinearV2.labelCost K A' j G` operations.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

/-- **The labelling phase on the first graph**: the kernel procedure on the working graph; on
its decline the second procedure in the block `t + 4000`, `a + 3000`, then by the flag of the
naming its numbering or the canonization of the whole working graph; the numbering of the
branch taken is copied into `a + 4` before the continuation `k br`. -/
def labelG (R : Driver.Procs) (W : Program) (t a : ℕ) (k : LinearV2.Branch → Stmt) : Stmt :=
  R.kernel (t + 200) (a + 100) (Driver.toPi t a (a + 100 + 1037) (k .kernel))
    (R.second (t + 200) (a + 100) (t + 4000) (a + 3000) (t + 4000) (a + 3000)
      (.ite (t + 4000 + 4) (Driver.toPi t a (a + 3000 + 9) (k .second))
        (.seq (.alu .mul (t + 220) t (t + 4))
          (canonize W (t + 220) (a + 100) (Driver.toPi t a (a + 100 + 4) (k .whole))))))

section LabelG

variable {w : ℕ} {Sec : LinearV2.SecondSide}

/-- The state after the labelling of the working graph `X` by the branch `br`: an admissible
numbering of `X` in `a + 4`, the number of ambiguous kernel vertices on the kernel branch, the
recorded data of the second procedure on the other branches, and the frame. -/
structure Labelled (Sec : LinearV2.SecondSide) (C : Relations.GraphCanonizer)
    (Log : Driver.LogPred) (w t a n : ℕ) (X : Graph n) (br : LinearV2.Branch) (c : ℕ)
    (σ τ : HState) : Prop where
  /-- An admissible numbering of the working graph in `a + 4`. -/
  pi : ∃ π : Equiv.Perm (Fin n),
    LinearV2.branchRel Linear.kernelSide Sec C X π ∧ τ.arr (a + 4) = permWords π
  /-- On the kernel branch, the number of ambiguous kernel vertices. -/
  ambig : br = .kernel → τ.var (t + 200 + 1500) = Kernel.numAmbiguous X (ℓ n)
  /-- On the other branches, the recorded data of the second procedure. -/
  log : br ≠ .kernel → Log w (t + 4000) (a + 3000) n X τ
  /-- The frame of the labelling phase. -/
  grows : Driver.Grows (fun x => t + 60 ≤ x ∧ x < t + 10000)
    (fun B => B = a + 4 ∨ (a + 104 ≤ B ∧ B < a + 5000)) c σ τ

/-- **The labelling phase on the first graph**, when the shortcut fails. From the state after
the orientation, the continuation of the branch taken on the working graph starts in a state
described by `Labelled`, after at most `LinearV2.labelCost K A' j G` operations. -/
theorem labelG_wp {R : Driver.Procs} {Log : Driver.LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ}
    {W : Program} {F : ∀ u, Graph u → Graph u} (hW : WiebkingSpec A₀ j W κW F)
    (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    {t a n : ℕ} {G : Graph n} (hsc : ¬ LinearV2.Shortcut G) {S : ℕ → Prop} {u : ℕ}
    (hκ : κ₀ * b n ≤ w) (hκW : κW * b n ≤ w) (hw : 4 * (n * n + n + 1) < 2 ^ w)
    (hcap : u + 2 * (n + 2) ^ e₀ + 2 * n < 2 ^ w)
    (hS : ∀ B, S B → B < a + 4 ∨ (a + 7 ≤ B ∧ B ≤ a + 10) ∨ (a + 20 ≤ B ∧ B < a + 80) ∨
      B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (k : LinearV2.Branch → Stmt) (Q : ℕ → List ℕ → Prop) (hQ : CostAntitone Q) {σ : HState}
    (hF : Driver.Fronted t a n G σ) (hB : Driver.Base S u σ)
    (hk : ∀ br τ, LinearV2.branch Linear.kernelSide Sec G = br →
      Labelled Sec (hW.canonizerAt w) Log w t a n (Linear.work G) br
        (2 * (n + 2) ^ e₀ + 2 * n) σ τ →
      WP w (k br) (fun c τ' =>
        Q (LinearV2.labelCost Linear.kernelSide Sec K A' j G + c) τ'.out) τ) :
    WP w (labelG R W t a k) (fun c τ' => Q c τ'.out) σ := by
  obtain ⟨esX, hX, hrows⟩ := hF.rows
  have hmX : esX.length = edgeCount (Linear.work G) := hX.length_eq
  have hmn := two_mul_edgeCount_add_le (Linear.work G)
  have huse := hB.used
  -- the common ending: copy the labelling and continue
  have fin : ∀ (br : LinearV2.Branch) (src c₀ : ℕ) (ρ : HState) (π : Equiv.Perm (Fin n)),
      LinearV2.branch Linear.kernelSide Sec G = br →
      LinearV2.branchRel Linear.kernelSide Sec (hW.canonizerAt w) (Linear.work G) π →
      ρ.arr src = permWords π → src ≠ a + 4 →
      (br = .kernel → ρ.var (t + 200 + 1500) = Kernel.numAmbiguous (Linear.work G) (ℓ n)) →
      (br ≠ .kernel → Log w (t + 4000) (a + 3000) n (Linear.work G) ρ) →
      Driver.Grows (fun x => t + 63 ≤ x ∧ x < t + 10000) (fun B => a + 104 ≤ B ∧ B < a + 5000)
        (2 * (n + 2) ^ e₀ + n) σ ρ →
      c₀ + 6 * n + 4 ≤ LinearV2.labelCost Linear.kernelSide Sec K A' j G →
      WP w (Driver.toPi t a src (k br)) (fun c τ' => Q (c₀ + c) τ'.out) ρ := by
    intro br src c₀ ρ π hbr hπ hsrc hne ha hlog g hc
    have hu := g.used
    refine Driver.copyTo_runs (t + 60) t (t + 4) src (a + 4) (permWords π) (by omega) (by omega)
      hne (k br) (fun c o => Q (c₀ + c) o) ρ (hQ.shift _)
      ⟨by rw [g.var _ (by omega), hF.var_n, length_permWords],
        by rw [g.var _ (by omega), hF.one], hsrc,
        g.not_live (by omega) (hB.not_live fun h => by have := hS _ h; omega),
        by rw [length_permWords]; omega, by rw [length_permWords]; omega⟩
      (fun h => h.elim) fun _ τ ⟨hτ, g'⟩ => ?_
    rw [length_permWords] at g'
    refine (hk br τ hbr ⟨⟨π, hπ, hτ⟩, fun h => by rw [g'.var _ (by omega)]; exact ha h,
      fun h => hR.log_congr _ _ _ _ _ ρ τ (hlog h) (fun x _ _ => g'.var x (by omega))
        (fun B _ _ => g'.arr B (by omega)),
      (g.trans g').mono (fun x hx => by omega) (fun B hB => by omega) (by omega)⟩).mono
      fun c τ' h => hQ _ _ _ ?_ h
    beta_reduce
    rw [length_permWords]
    omega
  unfold labelG
  refine hR.kernel w (t + 200) (a + 100) n (Linear.work G) esX hX hκ _ _ Q σ hQ
    ⟨hrows, fun B hB' => hB.fresh B fun h => by have := hS B h; omega, by omega, hB.tape,
      hB.head⟩ (fun hd τ₁ g₁ => ?_) (fun hacc τ₁ p₁ => ?_)
  · -- the kernel procedure declines: the second procedure
    have hkw := Driver.kernelWork_of_declines A j hd
    have rows₁ : HasRows (t + 200) (a + 100) n (vals esX) τ₁ :=
      Driver.hasRows_grows hrows g₁ (by simp [win]) (by simp [win]) (by simp [win]) (by omega)
        (by omega) (by omega)
    have B₁ := hB.grow g₁
    have hu₁ := B₁.used
    refine hR.second w (t + 200) (a + 100) (t + 4000) (a + 3000) n (Linear.work G) esX hX hκ
      (by omega) (by omega) _ _ τ₁ (hQ.shift _)
      ⟨rows₁, fun B hB' => B₁.fresh B fun h => by
          rcases h with h | h
          · have := hS B h; omega
          · omega, by omega, B₁.tape, B₁.head⟩ (fun h => h.elim) fun _ τ₂ p₂ => ?_
    have g₁₂ := g₁.trans p₂.grows
    have B₂ := hB.grow g₁₂
    have hu₂ := B₂.used
    have v₂ : ∀ x, x < t + 220 → τ₂.var x = σ.var x := fun x hx =>
      g₁₂.var x (by simp only [win]; omega)
    rw [wp_ite]
    by_cases hsel : Sec.fails (Linear.work G)
    · -- the naming fails: the canonization of the whole working graph
      have hfl : τ₂.var (t + 4000 + 4) = 0 := by rw [p₂.flag]; simp [hsel]
      simp only [hfl, ↓reduceIte]
      rw [wp_seq, wp_alu]
      simp only [AluOp.eval, v₂ t (by omega), v₂ (t + 4) (by omega), hF.var_n, hF.one,
        Nat.mul_one]
      refine ⟨by omega, ?_⟩
      set τ₃ := τ₂.setVar (t + 220) n with hτ₃
      have rows₂ : HasRows (t + 200) (a + 100) n (vals esX) τ₂ :=
        Driver.hasRows_grows hrows g₁₂ (by simp [win]) (by simp [win]) (by simp [win])
          (by omega) (by omega) (by omega)
      have fr₂ : ∀ B, a + 104 ≤ B → B < a + 1100 → B ∉ τ₂.live ∧ τ₂.arr B = [] :=
        fun B h1 h2 => B₂.fresh B fun h => by
          rcases h with h | h | h
          · have := hS B h; omega
          · omega
          · omega
      obtain ⟨-, hTime, -⟩ := hW.writes hκW (Linear.work G)
      refine canonize_wp hW hX hκW (by omega) (by omega) (by simp [hτ₃]; omega)
        (by simp [hτ₃]) (by simpa [hτ₃] using rows₂.offs)
        (by simpa [Placed, hτ₃] using rows₂.placed)
        (by simpa [hτ₃] using (fr₂ (a + 100 + 4) (by omega) (by omega)).1)
        (by simpa [hτ₃] using (fr₂ (a + 100 + 6) (by omega) (by omega)).1)
        (by simpa [hτ₃] using (fr₂ (a + 100 + 6) (by omega) (by omega)).2)
        (by simpa [hτ₃] using B₂.tape) (by simpa [hτ₃] using B₂.head) fun τ₄ hD => ?_
      have g₃ : Driver.Grows (fun x => t + 220 ≤ x ∧ x ≤ t + 230) (· = a + 100 + 4) n τ₂ τ₄ :=
        { var := fun x hx => by
            rw [hD.var x (by omega)]
            simp [hτ₃, show x ≠ t + 220 by omega]
          arr := fun B hB' => by rw [hD.arr B hB']; simp [hτ₃]
          live := fun B hB' hl' => by
            rw [hD.live] at hl'
            simpa [hτ₃, show B ≠ a + 100 + 4 from hB'] using hl'
          used := by rw [hD.used]; simp [hτ₃]
          inp := by rw [hD.inp]; simp [hτ₃]
          out := by rw [hD.out]; simp [hτ₃]
          tape := by rw [hD.tape, B₂.tape]
          head := by rw [hD.head, B₂.head] }
      have hout :
          Sec.output (hW.canonizerAt w) (Linear.work G) (tapeLabel w W (Linear.work G)) := by
        have := Sec.output_of_fails (hW.canonizerAt w) (Linear.work G) hsel
        rwa [hW.canonizerAt_canon hκW] at this
      refine (fin .whole (a + 100 + 4)
        (K * (n + esX.length + 1 + Driver.kernelWork A j (Linear.work G)) +
          K * (Sec.count A j (Linear.work G) + 1) + 2 +
          (tapeTime w W (Linear.work G) + Program.regBound W + 21 * n * n + 29 * n +
            10 * esX.length + 26)) τ₄ (tapeLabel w W (Linear.work G))
        ((LinearV2.branch_eq_whole_iff Linear.kernelSide Sec G).2 ⟨hsc, hd, hsel⟩)
        (Or.inr ⟨hd, hout⟩)
        (by rw [hD.perm, permWords_eq_tab]) (by omega) (fun h => by cases h)
        (fun _ => hR.log_congr _ _ _ _ _ τ₂ τ₄ p₂.log (fun x _ _ => g₃.var x (by omega))
          (fun B _ _ => g₃.arr B (by omega)))
        ((g₁₂.trans g₃).mono (fun x hx => by simp only [win] at hx; omega)
          (fun B hB' => by omega) (by omega)) ?_).mono fun c τ' h => ?_
      · have := LinearV2.cost_whole Linear.kernelSide Sec (K := K) hA hfb hsc hd hsel hTime
        simp only [hkw, hmX, Nat.add_zero]
        omega
      · simp only [HState.free_out]
        exact hQ _ _ _ (by omega) h
    · -- the naming succeeds: the labelling of the second procedure
      have hfl : τ₂.var (t + 4000 + 4) ≠ 0 := by rw [p₂.flag]; simp [hsel]
      simp only [hfl, ↓reduceIte]
      obtain ⟨π, hπ, hπa⟩ := p₂.out hsel
      refine (fin .second (a + 3000 + 9)
        (K * (n + esX.length + 1 + Driver.kernelWork A j (Linear.work G)) +
          K * (Sec.count A j (Linear.work G) + 1) + 1) τ₂ π
        ((branch_eq_second_iff Linear.kernelSide Sec G).2 ⟨hsc, hd, hsel⟩)
        (Or.inr ⟨hd, hπ⟩) hπa (by omega) (fun h => by cases h) (fun _ => p₂.log)
        (g₁₂.mono (fun x hx => by simp only [win] at hx; omega) (fun B hB' => by omega)
          (by omega)) ?_).mono fun c τ' h => hQ _ _ _ (by omega) h
      have := LinearV2.cost_second Linear.kernelSide Sec (K := K) (j := j) hA hsc hd
      simp only [hkw, hmX, Nat.add_zero]
      omega
  · -- the kernel procedure accepts
    have hacc' : Kernel.KernelAccepts (Linear.work G) (ℓ n) := not_not.1 hacc
    obtain ⟨π, hπ, hπa⟩ := p₁.out
    refine fin .kernel (a + 100 + 1037) _ τ₁ π
      ((LinearV2.branch_eq_kernel_iff Linear.kernelSide Sec G).2 ⟨hsc, hacc'⟩)
      (Or.inl ⟨hacc', hπ⟩) hπa (by omega) (fun _ => p₁.ambig) (fun h => absurd rfl h)
      (p₁.grows.mono (fun x hx => by simp only [win] at hx; omega) (fun B hB => by omega)
        (by omega)) ?_
    have := LinearV2.cost_kernel Linear.kernelSide Sec (K := K) (j := j) hA hsc hacc'
    rw [show Linear.kernelSide.ambig (Linear.work G) = Kernel.numAmbiguous (Linear.work G) (ℓ n)
      from rfl] at this
    beta_reduce
    rw [Driver.kernelWork_of_accepts A j hacc', hmX]
    omega

end LabelG

end GraphLinear.DriverV2
