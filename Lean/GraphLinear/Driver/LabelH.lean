import GraphLinear.Driver.Label

/-!
# The labelling phase on the second graph

`labelH R W tG aG t a br k` labels the working graph of the second graph in the comparison
mode, for the branch `br` that was taken on the first graph (whose block has the bases `tG`,
`aG`):

* after the first branch, the number of ambiguous kernel vertices of the first graph is copied
  and `R.kernelCmp` runs: the second graph is rejected unless the kernel procedure accepts it
  with the same number;
* after the other two branches, `R.kernelTest` rejects the second graph if the kernel procedure
  accepts it, and `R.second` runs in the comparison mode against the recorded data of the first
  graph; then the labelling of the second procedure is used, or the whole working graph is
  canonized, as on the first graph.

`labelH_runs`: the second graph is rejected only when the two graphs are not isomorphic;
otherwise the array `a + 4` holds an admissible numbering of its working graph. In both cases
the cost is at most `labelCost K A' j G`, a bound in terms of the first graph only.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Scales Pilot Linear Routines.Tape
open scoped Classical

variable {w : ℕ}

/-- Isomorphic graphs have isomorphic working graphs. -/
theorem work_iso {n : ℕ} {G H : Graph n} (h : Nonempty (G ≃g H)) :
    Nonempty (work G ≃g work H) := by
  obtain ⟨σ, rfl⟩ := (nonempty_iso_iff G H).1 h
  rw [work_smul]
  exact ⟨smulIso σ (work G)⟩

/-- A frame from a state with one variable of the frame assigned. -/
theorem grows_of_setVar {V As : ℕ → Prop} {c x v : ℕ} {σ τ : HState}
    (g : Grows V As c (σ.setVar x v) τ) (hx : V x) : Grows V As c σ τ where
  var y hy := by
    rw [g.var y hy, HState.setVar_apply, ite_eq_right_iff]
    intro h
    exact absurd (h ▸ hx) hy
  arr := g.arr
  live := g.live
  used := g.used
  inp := g.inp
  out := g.out
  tape := g.tape
  head := g.head

/-- Copying a labelling into the new array `a + 4` costs at most `6 n + 4` operations. -/
theorem toPi_wp {t a src n : ℕ} (π : Equiv.Perm (Fin n)) {k : Stmt} {Q : ℕ → List ℕ → Prop}
    (hQ : CostAntitone Q) {ρ : HState} (h0 : ρ.var t = n) (h1 : ρ.var (t + 4) = 1)
    (hsrc : ρ.arr src = permWords π) (hne : src ≠ a + 4) (hl : a + 4 ∉ ρ.live)
    (hcap : ρ.used + n < 2 ^ w) (hw : n + 1 < 2 ^ w)
    (hk : ∀ τ, τ.arr (a + 4) = permWords π →
      Grows (fun x => t + 60 ≤ x ∧ x ≤ t + 62) (· = a + 4) n ρ τ →
      WP w k (fun c τ' => Q (6 * n + 4 + c) τ'.out) τ) :
    WP w (toPi t a src k) (fun c τ' => Q c τ'.out) ρ := by
  refine copyTo_runs (t + 60) t (t + 4) src (a + 4) (permWords π) (by omega) (by omega) hne
    k Q ρ hQ ⟨by rw [h0, length_permWords], h1, hsrc, hl, by rw [length_permWords]; exact hcap,
      by rw [length_permWords]; exact hw⟩ (fun h => h.elim) fun _ τ ⟨hτ, g'⟩ => ?_
  rw [length_permWords] at g'
  refine (hk τ hτ g').mono fun c τ' h => ?_
  simpa [length_permWords] using h

/-- **The labelling phase on the second graph.** -/
def labelH (R : Procs) (W : Program) (tG aG t a : ℕ) : Branch → Stmt → Stmt
  | .kernel, k =>
    .seq (.alu .mul (t + 200 + 998) (tG + 200 + 1500) (t + 4))
      (R.kernelCmp (t + 200) (a + 100) (toPi t a (a + 100 + 1037) k))
  | .second, k =>
    R.kernelTest (t + 200) (a + 100)
      (R.second (t + 200) (a + 100) (t + 3300) (a + 2200) (tG + 3300) (aG + 2200)
        (toPi t a (a + 2200 + 9) k))
  | .whole, k =>
    R.kernelTest (t + 200) (a + 100)
      (R.second (t + 200) (a + 100) (t + 3300) (a + 2200) (tG + 3300) (aG + 2200)
        (.seq (.alu .mul (t + 220) t (t + 4))
          (canonize W (t + 220) (a + 100) (toPi t a (a + 100 + 4) k))))

variable {R : Procs} {Log : LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
  {F : ∀ u, Graph u → Graph u} {C : ℕ → Relations.GraphCanonizer}

/-- **The tests of the kernel procedure and the second procedure in the comparison mode**,
after a first graph that the kernel procedure declined. The second graph is rejected only when
the graphs are not isomorphic; otherwise the kernel procedure declines it, the selection
succeeds on it exactly when it succeeds on the first graph, and the continuation starts with
the success flag and the labelling of the second procedure. -/
theorem declineH_runs (hR : Contracts R C Log A j K κ₀ e₀) {tG aG t a n : ℕ} {G H : Graph n}
    {S : ℕ → Prop} {u : ℕ} (hκ : κ₀ * b n ≤ w) (hcap : u + 2 * (n + 2) ^ e₀ < 2 ^ w)
    (hS : ∀ B, S B → B < a ∨ B = a ∨ B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (ht : tG + 4000 ≤ t) (ha : aG + 4000 ≤ a) (hm : edgeCount H = edgeCount G)
    (hd : ¬ Kernel.KernelAccepts (work G) (ℓ n)) :
    ∃ D : Prop, (D → ¬ Nonempty (G ≃g H)) ∧
      (¬ D → ¬ Kernel.KernelAccepts (work H) (ℓ n) ∧
        ((Refine.selection (work H)).isSome ↔ (Refine.selection (work G)).isSome)) ∧
      ∀ es : List (Fin n × Fin n), IsEdgeList (work H) es →
      Runs w (fun k => R.kernelTest (t + 200) (a + 100)
          (R.second (t + 200) (a + 100) (t + 3300) (a + 2200) (tG + 3300) (aG + 2200) k))
        (fun σ => HasRows (t + 200) (a + 100) n (vals es) σ ∧ Base S u σ ∧
          Log w (tG + 3300) (aG + 2200) n (work G) σ)
        (fun _ => D)
        (fun σ τ => τ.var (t + 3300 + 4) = (if (Refine.selection (work H)).isSome then 1 else 0) ∧
          ((Refine.selection (work H)).isSome → ∃ π : Equiv.Perm (Fin n),
            Propagation.SecondOutput (C w) (work H) π ∧ τ.arr (a + 2200 + 9) = permWords π) ∧
          Grows (fun x => t + 1190 ≤ x ∧ x < t + 3500) (fun B => a + 1100 ≤ B ∧ B < a + 2300)
            (2 * (n + 2) ^ e₀) σ τ)
        (fun _ => K * (n + es.length + 1) + K * (Components.denseCount A j (work G) + 1)) := by
  obtain ⟨D₂, hD1, hD2, hRun⟩ := hR.secondCmp n (work G) (work H)
  refine ⟨Kernel.KernelAccepts (work H) (ℓ n) ∨ D₂, ?_, ?_, fun es hX => ?_⟩
  · rintro (h | h) ⟨φ⟩
    · obtain ⟨ψ⟩ := work_iso ⟨φ⟩
      exact hd ((kernelSide.accepts_iso ψ).1 h)
    · exact hD1 h (work_iso ⟨φ⟩)
  · intro h
    exact ⟨fun h' => h (Or.inl h'), hD2 fun h' => h (Or.inr h')⟩
  · rintro k Q σ hQ ⟨hrows, hB, hlog⟩ hex hk
    have huse := hB.used
    refine hR.kernelTest w (t + 200) (a + 100) n (work H) es hX hκ _ Q σ hQ
      ⟨hrows, fun B hB' => hB.fresh B fun h => by have := hS B h; omega, by omega, hB.tape,
        hB.head⟩ (fun he => hQ _ _ _ (by beta_reduce; omega) (hex (Or.inl he)))
      fun hne τ₁ g₁ => ?_
    have B₁ := hB.grow g₁
    have hu₁ := B₁.used
    have rows₁ : HasRows (t + 200) (a + 100) n (vals es) τ₁ :=
      hasRows_grows hrows g₁ (by simp [win]) (by simp [win]) (by simp [win]) (by omega)
        (by omega) (by omega)
    refine hRun w (t + 200) (a + 100) (t + 3300) (a + 2200) (tG + 3300) (aG + 2200) es hX
      (edgeCount_work_eq hm) hκ (by omega) (by omega) (by omega) (by omega) k _ τ₁ (hQ.shift _)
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

/-- **The labelling phase on the second graph**, for the branch `br` taken on the first graph
`G`. The second graph `H`, with as many edges as `G`, is rejected only when the graphs are not
isomorphic; otherwise the array `a + 4` holds an admissible numbering of the working graph of
`H`. The cost is at most `labelCost K A' j G`. -/
theorem labelH_runs (hW : WiebkingSpec A₀ j W κW F)
    (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    {tG aG t a n : ℕ} {G H : Graph n} {S : ℕ → Prop} {u : ℕ} (hκ : κ₀ * b n ≤ w)
    (hκW : κW * b n ≤ w) (hw : 4 * (n * n + n + 1) < 2 ^ w)
    (hcap : u + 2 * (n + 2) ^ e₀ + 2 * n < 2 ^ w)
    (hS : ∀ B, S B → B < a ∨ B = a ∨ B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (ht : tG + 4000 ≤ t) (ha : aG + 4000 ≤ a) (hm : edgeCount H = edgeCount G)
    (br : Branch) (hbr : branch kernelSide (work G) = br) :
    ∃ D : Prop, (D → ¬ Nonempty (G ≃g H)) ∧
      Runs w (labelH R W tG aG t a br)
        (fun σ => Fronted t a n H σ ∧ Base S u σ ∧
          (br = .kernel → σ.var (tG + 200 + 1500) = Kernel.numAmbiguous (work G) (ℓ n)) ∧
          (br ≠ .kernel → Log w (tG + 3300) (aG + 2200) n (work G) σ))
        (fun _ => D)
        (fun σ τ => (∃ π : Equiv.Perm (Fin n),
            branchRel kernelSide denseSide (hW.canonizerAt w) (work H) π ∧
            τ.arr (a + 4) = permWords π) ∧
          Grows (fun x => t + 60 ≤ x ∧ x < t + 3500)
            (fun B => B = a + 4 ∨ (a + 104 ≤ B ∧ B < a + 2300)) (2 * (n + 2) ^ e₀ + 2 * n) σ τ)
        (fun _ => labelCost K A' j G) := by
  have hmw : edgeCount (work H) = edgeCount (work G) := edgeCount_work_eq hm
  have hmn := two_mul_edgeCount_add_le (work H)
  rcases br with _ | _ | _
  · -- the first graph was accepted by the kernel procedure
    have hacc : Kernel.KernelAccepts (work G) (ℓ n) :=
      (branch_eq_kernel_iff kernelSide _).1 hbr
    refine ⟨¬ Kernel.KernelAccepts (work H) (ℓ n) ∨
      Kernel.numAmbiguous (work H) (ℓ n) ≠ Kernel.numAmbiguous (work G) (ℓ n), ?_, ?_⟩
    · rintro hD ⟨φ⟩
      obtain ⟨ψ⟩ := work_iso ⟨φ⟩
      rcases hD with h | h
      · exact h ((kernelSide.accepts_iso ψ).2 hacc)
      · exact h (kernelSide.ambig_iso ψ)
    · rintro k Q σ hQ ⟨hF, hB, hU, -⟩ hex hk
      obtain ⟨esX, hX, hrows⟩ := hF.rows
      have hmX : esX.length = edgeCount (work H) := hX.length_eq
      have huse := hB.used
      have hUn : Kernel.numAmbiguous (work G) (ℓ n) ≤ n := kernelSide.ambig_le (work G)
      have hcost := cost_kernel (K := K) (j := j) hA hacc
      simp only [labelH]
      rw [wp_seq, wp_alu]
      simp only [AluOp.eval, hU rfl, hF.one, Nat.mul_one]
      refine ⟨by omega, ?_⟩
      set σ₁ := σ.setVar (t + 200 + 998) (Kernel.numAmbiguous (work G) (ℓ n)) with hσ₁
      have sv : ∀ x, x ≠ t + 200 + 998 → σ₁.var x = σ.var x := fun x hx => by simp [hσ₁, hx]
      refine hR.kernelCmp w (t + 200) (a + 100) n (work H) esX _ hX hκ _ _ σ₁ (hQ.shift 1)
        ⟨⟨hrows.congr (sv _ (by omega)) (sv _ (by omega)) (sv _ (by omega)) rfl rfl rfl,
          fun B hB' => hB.fresh B fun h => by have := hS B h; omega,
          by simp only [hσ₁, HState.used_setVar]; omega, hB.tape, hB.head⟩, by simp [hσ₁]⟩
        (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₁ p₁ => ?_
      · beta_reduce
        rw [hmX, hmw]
        omega
      · obtain ⟨hne1, -⟩ := not_or.1 hne
        obtain ⟨π, hπ, hπa⟩ := p₁.out
        have g₁ := grows_of_setVar p₁.grows (by simp only [win]; omega)
        have hu₁ := g₁.used
        refine toPi_wp π ((hQ.shift 1).shift _)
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
    have hd : ¬ Kernel.KernelAccepts (work G) (ℓ n) := fun h => by
      rw [(branch_eq_kernel_iff kernelSide _).2 h] at hbr
      cases hbr
    have hs : (Refine.selection (work G)).isSome := by
      by_contra hs
      simp [branch, hd, hs] at hbr
    obtain ⟨D, hD1, hD2, hRun⟩ := declineH_runs (w := w) (H := H) (S := S) (u := u) hR hκ
      (by omega) hS ht ha hm hd
    refine ⟨D, hD1, ?_⟩
    rintro k Q σ hQ ⟨hF, hB, -, hlog⟩ hex hk
    obtain ⟨esX, hX, hrows⟩ := hF.rows
    have hmX : esX.length = edgeCount (work H) := hX.length_eq
    have huse := hB.used
    have hcost := cost_second (K := K) (j := j) hA hd
    simp only [labelH]
    refine hRun esX hX _ Q σ hQ ⟨hrows, hB, hlog (by simp)⟩
      (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₂ ⟨_, hout, g⟩ => ?_
    · beta_reduce
      rw [hmX, hmw]
      omega
    · obtain ⟨hnacc, hiff⟩ := hD2 hne
      obtain ⟨π, hπ, hπa⟩ := hout (hiff.2 hs)
      have hu₂ := g.used
      refine toPi_wp π (hQ.shift _) (by rw [g.var _ (by omega), hF.var_n])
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
    obtain ⟨hd, hnone⟩ := (branch_eq_whole_iff kernelSide _).1 hbr
    have hs : ¬ (Refine.selection (work G)).isSome := by simp [hnone]
    obtain ⟨D, hD1, hD2, hRun⟩ := declineH_runs (w := w) (H := H) (S := S) (u := u) hR hκ
      (by omega) hS ht ha hm hd
    refine ⟨D, hD1, ?_⟩
    rintro k Q σ hQ ⟨hF, hB, -, hlog⟩ hex hk
    obtain ⟨esX, hX, hrows⟩ := hF.rows
    have hmX : esX.length = edgeCount (work H) := hX.length_eq
    have huse := hB.used
    obtain ⟨-, hTime, -⟩ := hW.writes hκW (work H)
    have hcost := cost_whole (K := K) hA hfb hd hs hTime
    simp only [labelH]
    refine hRun esX hX _ Q σ hQ ⟨hrows, hB, hlog (by simp)⟩
      (fun he => hQ _ _ _ ?_ (hex he)) fun hne τ₂ ⟨_, _, g⟩ => ?_
    · beta_reduce
      rw [hmX, hmw]
      omega
    · obtain ⟨hnacc, hiff⟩ := hD2 hne
      have hsH : ¬ (Refine.selection (work H)).isSome := fun h => hs (hiff.1 h)
      have B₂ := hB.grow g
      have hu₂ := B₂.used
      have rows₂ : HasRows (t + 200) (a + 100) n (vals esX) τ₂ :=
        hasRows_grows hrows g (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
      have g₃ : Grows (fun x => t + 220 ≤ x ∧ x ≤ t + 230) (· = a + 100 + 4) n τ₂ τ₄ :=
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
      refine (toPi_wp (tapeLabel w W (work H)) (k := k)
        (Q := fun c o => Q (K * (n + esX.length + 1) +
          K * (Components.denseCount A j (work G) + 1) + 1 +
          (tapeTime w W (work H) + Program.regBound W + 21 * n * n + 29 * n +
            10 * esX.length + 26) + c) o) (hQ.shift _)
        (by rw [g₂₃.var _ (by omega), hF.var_n]) (by rw [g₂₃.var _ (by omega), hF.one])
        (by rw [hD.perm, permWords_eq_tab]) (by omega)
        (g₂₃.not_live (by omega) (hB.not_live fun h => by have := hS _ h; omega)) (by omega)
        (by omega) fun τ hτ g' => ?_).mono fun c τ' h => ?_
      · refine (hk hne τ ⟨⟨_, Or.inr ⟨hnacc, Or.inr ⟨hsH, by
            rw [hW.canonizerAt_canon hκW]⟩⟩, hτ⟩,
          (g₂₃.trans g').mono (fun x hx => by omega) (fun B hB' => by omega) (by omega)⟩).mono
          fun c τ' h => hQ _ _ _ ?_ h
        beta_reduce
        rw [hmX, hmw]
        omega
      · simp only [HState.free_out]
        exact hQ _ _ _ (by omega) h

end GraphLinear.Driver
