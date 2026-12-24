import GraphLinear.DriverV2.Label
import GraphLinear.Driver.LabelH

/-!
# The driver of the new algorithm: the labelling phase on the second graph

The labelling phase on the second graph `H` follows the branch taken on the first graph `G`
(`labelH`), in the comparison mode: on the kernel branch the kernel procedure compared with the
number of ambiguous kernel vertices of `G`; on the branch of the second procedure and on the
last branch the tests of the kernel procedure, then the second procedure compared with the data
recorded on `G`, and on the last branch the canonization of the whole working graph.

`labelH_runs`: the run rejects only when `G` and `H` are not isomorphic; otherwise the array
`a + 4` holds an admissible numbering of the working graph of `H`. The cost is at most
`LinearV2.labelCost K A' j G`, a bound in terms of the first graph.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot Routines.Tape External
open scoped Classical

/-- **The labelling phase on the second graph**, for the branch taken on the first graph:
nothing on the shortcut; the kernel procedure compared with the number of ambiguous kernel
vertices of the first graph (in `tG + 200 + 1500`) on the kernel branch; the tests of the kernel
procedure and the second procedure compared with the block `tG + 4000`, `aG + 3000` on the
other branches, followed on the last branch by the canonization of the whole working graph. -/
def labelH (R : Driver.Procs) (W : Program) (tG aG t a : ℕ) : LinearV2.Branch → Stmt → Stmt
  | .shortcut, k => k
  | .kernel, k =>
    .seq (.alu .mul (t + 200 + 998) (tG + 200 + 1500) (t + 4))
      (R.kernelCmp (t + 200) (a + 100) (Driver.toPi t a (a + 100 + 1037) k))
  | .second, k =>
    R.kernelTest (t + 200) (a + 100)
      (R.second (t + 200) (a + 100) (t + 4000) (a + 3000) (tG + 4000) (aG + 3000)
        (Driver.toPi t a (a + 3000 + 9) k))
  | .whole, k =>
    R.kernelTest (t + 200) (a + 100)
      (R.second (t + 200) (a + 100) (t + 4000) (a + 3000) (tG + 4000) (aG + 3000)
        (.seq (.alu .mul (t + 220) t (t + 4))
          (canonize W (t + 220) (a + 100) (Driver.toPi t a (a + 100 + 4) k))))

section LabelH

variable {w : ℕ} {Sec : LinearV2.SecondSide} {R : Driver.Procs} {Log : Driver.LogPred}
  {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}
  {C : ℕ → Relations.GraphCanonizer}

/-- **The tests of the kernel procedure and the second procedure in the comparison mode**,
after a first graph that the kernel procedure declined. -/
theorem declineH_runs (hR : ContractsV Sec R C Log A j K κ₀ e₀) {tG aG t a n : ℕ}
    {G H : Graph n} {S : ℕ → Prop} {u : ℕ} (hκ : κ₀ * b n ≤ w)
    (hcap : u + 2 * (n + 2) ^ e₀ < 2 ^ w)
    (hS : ∀ B, S B → B < a + 4 ∨ (a + 7 ≤ B ∧ B ≤ a + 10) ∨ (a + 20 ≤ B ∧ B < a + 80) ∨
      B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (ht : tG + 10000 ≤ t) (ha : aG + 10000 ≤ a) (hm : edgeCount H = edgeCount G)
    (hd : ¬ Kernel.KernelAccepts (Linear.work G) (ℓ n)) :
    ∃ D : Prop, (D → ¬ Nonempty (G ≃g H)) ∧
      (¬ D → ¬ Kernel.KernelAccepts (Linear.work H) (ℓ n) ∧
        (Sec.fails (Linear.work H) ↔ Sec.fails (Linear.work G))) ∧
      ∀ es : List (Fin n × Fin n), IsEdgeList (Linear.work H) es →
      Runs w (fun k => R.kernelTest (t + 200) (a + 100)
          (R.second (t + 200) (a + 100) (t + 4000) (a + 3000) (tG + 4000) (aG + 3000) k))
        (fun σ => HasRows (t + 200) (a + 100) n (vals es) σ ∧ Driver.Base S u σ ∧
          Log w (tG + 4000) (aG + 3000) n (Linear.work G) σ)
        (fun _ => D)
        (fun σ τ => τ.var (t + 4000 + 4) = (if Sec.fails (Linear.work H) then 0 else 1) ∧
          (¬ Sec.fails (Linear.work H) → ∃ π : Equiv.Perm (Fin n),
            Sec.output (C w) (Linear.work H) π ∧ τ.arr (a + 3000 + 9) = permWords π) ∧
          Driver.Grows (fun x => t + 1190 ≤ x ∧ x < t + 10000)
            (fun B => a + 1100 ≤ B ∧ B < a + 5000) (2 * (n + 2) ^ e₀) σ τ)
        (fun _ => K * (n + es.length + 1) + K * (Sec.count A j (Linear.work G) + 1)) := by
  obtain ⟨D₂, hD1, hD2, hRun⟩ := hR.secondCmp n (Linear.work G) (Linear.work H)
  refine ⟨Kernel.KernelAccepts (Linear.work H) (ℓ n) ∨ D₂, ?_, ?_, fun es hX => ?_⟩
  · rintro (h | h) ⟨φ⟩
    · obtain ⟨ψ⟩ := Driver.work_iso ⟨φ⟩
      exact hd ((Linear.kernelSide.accepts_iso ψ).1 h)
    · exact hD1 h (Driver.work_iso ⟨φ⟩)
  · intro h
    exact ⟨fun h' => h (Or.inl h'), hD2 fun h' => h (Or.inr h')⟩
  · rintro k Q σ hQ ⟨hrows, hB, hlog⟩ hex hk
    have huse := hB.used
    refine hR.kernelTest w (t + 200) (a + 100) n (Linear.work H) es hX hκ _ Q σ hQ
      ⟨hrows, fun B hB' => hB.fresh B fun h => by have := hS B h; omega, by omega, hB.tape,
        hB.head⟩ (fun he => hQ _ _ _ (by beta_reduce; omega) (hex (Or.inl he)))
      fun hne τ₁ g₁ => ?_
    have B₁ := hB.grow g₁
    have hu₁ := B₁.used
    have rows₁ : HasRows (t + 200) (a + 100) n (vals es) τ₁ :=
      Driver.hasRows_grows hrows g₁ (by simp [win]) (by simp [win]) (by simp [win]) (by omega)
        (by omega) (by omega)
    refine hRun w (t + 200) (a + 100) (t + 4000) (a + 3000) (tG + 4000) (aG + 3000) es hX
      (Linear.edgeCount_work_eq hm) hκ (by omega) (by omega) (by omega) (by omega) k _ τ₁
      (hQ.shift _)
      ⟨⟨rows₁, fun B hB' => B₁.fresh B fun h => by
          rcases h with h | h
          · have := hS B h; omega
          · omega, by omega, B₁.tape, B₁.head⟩,
        hR.log_congr _ _ _ _ _ σ τ₁ hlog (fun x _ _ => g₁.var x (by simp only [win]; omega))
          (fun B _ _ => g₁.arr B (by omega))⟩ (fun he => ?_) fun hne₂ τ₂ p₂ => ?_
    · rw [g₁.out]
      exact hex (Or.inr he)
    · refine (hk (not_or.2 ⟨hne, hne₂⟩) τ₂ ⟨p₂.flag, p₂.out,
        (g₁.trans p₂.grows).mono (fun x hx => by simp only [win] at hx; omega)
          (fun B hB' => by omega) (by omega)⟩).mono fun c τ' h => hQ _ _ _ ?_ h
      beta_reduce
      omega

/-- **The labelling phase on the second graph**, for the branch `br ≠ .shortcut` taken on the
first graph `G`. The second graph `H`, with as many edges as `G`, is rejected only when the
graphs are not isomorphic; otherwise the array `a + 4` holds an admissible numbering of the
working graph of `H`. The cost is at most `LinearV2.labelCost K A' j G`. -/
theorem labelH_runs (hW : WiebkingSpec A₀ j W κW F)
    (hR : ContractsV Sec R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    {tG aG t a n : ℕ} {G H : Graph n} {S : ℕ → Prop} {u : ℕ} (hκ : κ₀ * b n ≤ w)
    (hκW : κW * b n ≤ w) (hw : 4 * (n * n + n + 1) < 2 ^ w)
    (hcap : u + 2 * (n + 2) ^ e₀ + 2 * n < 2 ^ w)
    (hS : ∀ B, S B → B < a + 4 ∨ (a + 7 ≤ B ∧ B ≤ a + 10) ∨ (a + 20 ≤ B ∧ B < a + 80) ∨
      B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (ht : tG + 10000 ≤ t) (ha : aG + 10000 ≤ a) (hm : edgeCount H = edgeCount G)
    (hsc : ¬ LinearV2.Shortcut G) (br : LinearV2.Branch)
    (hbr : LinearV2.branch Linear.kernelSide Sec G = br) :
    ∃ D : Prop, (D → ¬ Nonempty (G ≃g H)) ∧
      Runs w (labelH R W tG aG t a br)
        (fun σ => Driver.Fronted t a n H σ ∧ Driver.Base S u σ ∧
          (br = .kernel →
            σ.var (tG + 200 + 1500) = Kernel.numAmbiguous (Linear.work G) (ℓ n)) ∧
          (br ≠ .kernel → Log w (tG + 4000) (aG + 3000) n (Linear.work G) σ))
        (fun _ => D)
        (fun σ τ => (∃ π : Equiv.Perm (Fin n),
            LinearV2.branchRel Linear.kernelSide Sec (hW.canonizerAt w) (Linear.work H) π ∧
            τ.arr (a + 4) = permWords π) ∧
          Driver.Grows (fun x => t + 60 ≤ x ∧ x < t + 10000)
            (fun B => B = a + 4 ∨ (a + 104 ≤ B ∧ B < a + 5000)) (2 * (n + 2) ^ e₀ + 2 * n) σ τ)
        (fun _ => LinearV2.labelCost Linear.kernelSide Sec K A' j G) := by
  have hmw : edgeCount (Linear.work H) = edgeCount (Linear.work G) :=
    Linear.edgeCount_work_eq hm
  have hmn := two_mul_edgeCount_add_le (Linear.work H)
  rcases br with _ | _ | _ | _
  · -- the shortcut: excluded
    exact absurd ((LinearV2.branch_eq_shortcut_iff Linear.kernelSide Sec G).1 hbr) hsc
  · -- the first graph was accepted by the kernel procedure
    have hacc : Kernel.KernelAccepts (Linear.work G) (ℓ n) :=
      ((LinearV2.branch_eq_kernel_iff Linear.kernelSide Sec G).1 hbr).2
    refine ⟨¬ Kernel.KernelAccepts (Linear.work H) (ℓ n) ∨
      Kernel.numAmbiguous (Linear.work H) (ℓ n) ≠ Kernel.numAmbiguous (Linear.work G) (ℓ n),
      ?_, ?_⟩
    · rintro hD ⟨φ⟩
      obtain ⟨ψ⟩ := Driver.work_iso ⟨φ⟩
      rcases hD with h | h
      · exact h ((Linear.kernelSide.accepts_iso ψ).2 hacc)
      · exact h (Linear.kernelSide.ambig_iso ψ)
    · rintro k Q σ hQ ⟨hF, hB, hU, -⟩ hex hk
      obtain ⟨esX, hX, hrows⟩ := hF.rows
      have hmX : esX.length = edgeCount (Linear.work H) := hX.length_eq
      have huse := hB.used
      have hUn : Kernel.numAmbiguous (Linear.work G) (ℓ n) ≤ n :=
        Linear.kernelSide.ambig_le (Linear.work G)
      have hcost := LinearV2.cost_kernel Linear.kernelSide Sec (K := K) (j := j) hA hsc hacc
      rw [show Linear.kernelSide.ambig (Linear.work G) =
        Kernel.numAmbiguous (Linear.work G) (ℓ n) from rfl] at hcost
      simp only [labelH]
      rw [wp_seq, wp_alu]
      simp only [AluOp.eval, hU rfl, hF.one, Nat.mul_one]
      refine ⟨by omega, ?_⟩
      set σ₁ := σ.setVar (t + 200 + 998) (Kernel.numAmbiguous (Linear.work G) (ℓ n)) with hσ₁
      have sv : ∀ x, x ≠ t + 200 + 998 → σ₁.var x = σ.var x := fun x hx => by simp [hσ₁, hx]
      refine hR.kernelCmp w (t + 200) (a + 100) n (Linear.work H) esX _ hX hκ _ _ σ₁
        (hQ.shift 1)
        ⟨⟨hrows.congr (sv _ (by omega)) (sv _ (by omega)) (sv _ (by omega)) rfl rfl rfl,
          fun B hB' => hB.fresh B fun h => by have := hS B h; omega,
          by simp only [hσ₁, HState.used_setVar]; omega, hB.tape, hB.head⟩, by simp [hσ₁]⟩
        (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₁ p₁ => ?_
      · beta_reduce
        rw [hmX, hmw]
        omega
      · obtain ⟨hne1, -⟩ := not_or.1 hne
        obtain ⟨π, hπ, hπa⟩ := p₁.out
        have g₁ := Driver.grows_of_setVar p₁.grows (by simp only [win]; omega)
        have hu₁ := g₁.used
        refine Driver.toPi_wp π ((hQ.shift 1).shift _)
          (by rw [g₁.var _ (by simp only [win]; omega), hF.var_n])
          (by rw [g₁.var _ (by simp only [win]; omega), hF.one]) hπa (by omega)
          (g₁.not_live (by omega) (hB.not_live fun h => by have := hS _ h; omega)) (by omega)
          (by omega) fun τ hτ g' => ?_
        refine (hk hne τ ⟨⟨π, Or.inl ⟨not_not.1 hne1, hπ⟩, hτ⟩,
          (g₁.trans g').mono (fun x hx => by simp only [win] at hx; omega)
            (fun B hB' => by omega) (by omega)⟩).mono fun c τ' h => hQ _ _ _ ?_ h
        beta_reduce
        rw [hmX, hmw]
        omega
  · -- the first graph was labelled by the second procedure
    obtain ⟨-, hd, hnf⟩ := (branch_eq_second_iff Linear.kernelSide Sec G).1 hbr
    obtain ⟨D, hD1, hD2, hRun⟩ := declineH_runs (w := w) (H := H) (S := S) (u := u) hR hκ
      (by omega) hS ht ha hm hd
    refine ⟨D, hD1, ?_⟩
    rintro k Q σ hQ ⟨hF, hB, -, hlog⟩ hex hk
    obtain ⟨esX, hX, hrows⟩ := hF.rows
    have hmX : esX.length = edgeCount (Linear.work H) := hX.length_eq
    have huse := hB.used
    have hcost := LinearV2.cost_second Linear.kernelSide Sec (K := K) (j := j) hA hsc hd
    simp only [labelH]
    refine hRun esX hX _ Q σ hQ ⟨hrows, hB, hlog (by simp)⟩
      (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₂ ⟨_, hout, g⟩ => ?_
    · beta_reduce
      rw [hmX, hmw]
      omega
    · obtain ⟨hnacc, hiff⟩ := hD2 hne
      obtain ⟨π, hπ, hπa⟩ := hout fun h => hnf (hiff.1 h)
      have hu₂ := g.used
      refine Driver.toPi_wp π (hQ.shift _) (by rw [g.var _ (by omega), hF.var_n])
        (by rw [g.var _ (by omega), hF.one]) hπa (by omega)
        (g.not_live (by omega) (hB.not_live fun h => by have := hS _ h; omega)) (by omega)
        (by omega) fun τ hτ g' => ?_
      refine (hk hne τ ⟨⟨π, Or.inr ⟨hnacc, hπ⟩, hτ⟩,
        (g.trans g').mono (fun x hx => by omega) (fun B hB' => by omega) (by omega)⟩).mono
        fun c τ' h => hQ _ _ _ ?_ h
      beta_reduce
      rw [hmX, hmw]
      omega
  · -- the working graph of the first graph was canonized as a whole
    obtain ⟨-, hd, hfail⟩ := (LinearV2.branch_eq_whole_iff Linear.kernelSide Sec G).1 hbr
    obtain ⟨D, hD1, hD2, hRun⟩ := declineH_runs (w := w) (H := H) (S := S) (u := u) hR hκ
      (by omega) hS ht ha hm hd
    refine ⟨D, hD1, ?_⟩
    rintro k Q σ hQ ⟨hF, hB, -, hlog⟩ hex hk
    obtain ⟨esX, hX, hrows⟩ := hF.rows
    have hmX : esX.length = edgeCount (Linear.work H) := hX.length_eq
    have huse := hB.used
    obtain ⟨-, hTime, -⟩ := hW.writes hκW (Linear.work H)
    have hcost := LinearV2.cost_whole Linear.kernelSide Sec (K := K) hA hfb hsc hd hfail hTime
    simp only [labelH]
    refine hRun esX hX _ Q σ hQ ⟨hrows, hB, hlog (by simp)⟩
      (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₂ ⟨_, _, g⟩ => ?_
    · beta_reduce
      rw [hmX, hmw]
      omega
    · obtain ⟨hnacc, hiff⟩ := hD2 hne
      have hsH : Sec.fails (Linear.work H) := hiff.2 hfail
      have B₂ := hB.grow g
      have hu₂ := B₂.used
      have rows₂ : HasRows (t + 200) (a + 100) n (vals esX) τ₂ :=
        Driver.hasRows_grows hrows g (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
      have fr₂ : ∀ B, a + 104 ≤ B → B < a + 1100 → B ∉ τ₂.live ∧ τ₂.arr B = [] :=
        fun B h1 h2 => B₂.fresh B fun h => by
          rcases h with h | h
          · have := hS B h; omega
          · omega
      rw [wp_seq, wp_alu]
      simp only [AluOp.eval, g.var t (by omega), g.var (t + 4) (by omega), hF.var_n, hF.one,
        Nat.mul_one]
      refine ⟨by omega, ?_⟩
      set τ₃ := τ₂.setVar (t + 220) n with hτ₃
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
      have g₂₃ := g.trans g₃
      have hu₄ := g₂₃.used
      have hout : Sec.output (hW.canonizerAt w) (Linear.work H)
          (tapeLabel w W (Linear.work H)) := by
        have := Sec.output_of_fails (hW.canonizerAt w) (Linear.work H) hsH
        rwa [hW.canonizerAt_canon hκW] at this
      refine (Driver.toPi_wp (tapeLabel w W (Linear.work H)) (k := k)
        (Q := fun c o => Q (K * (n + esX.length + 1) +
          K * (Sec.count A j (Linear.work G) + 1) + 1 +
          (tapeTime w W (Linear.work H) + Program.regBound W + 21 * n * n + 29 * n +
            10 * esX.length + 26) + c) o) (hQ.shift _)
        (by rw [g₂₃.var _ (by omega), hF.var_n]) (by rw [g₂₃.var _ (by omega), hF.one])
        (by rw [hD.perm, permWords_eq_tab]) (by omega)
        (g₂₃.not_live (by omega) (hB.not_live fun h => by have := hS _ h; omega)) (by omega)
        (by omega) fun τ hτ g' => ?_).mono fun c τ' h => ?_
      · refine (hk hne τ ⟨⟨_, Or.inr ⟨hnacc, hout⟩, hτ⟩,
          (g₂₃.trans g').mono (fun x hx => by omega) (fun B hB' => by omega) (by omega)⟩).mono
          fun c τ' h => hQ _ _ _ ?_ h
        beta_reduce
        rw [hmX, hmw]
        omega
      · simp only [HState.free_out]
        exact hQ _ _ _ (by omega) h

end LabelH

end GraphLinear.DriverV2
