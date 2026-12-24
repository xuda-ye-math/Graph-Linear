import GraphLinear.Driver.Cost
import GraphLinear.Driver.Front
import GraphLinear.Routines.LocalSpec

/-!
# The labelling phase on the first graph

`labelG R W t a k` labels the working graph `X` of the first graph, whose incidence lists are
at the bases `t + 200`, `a + 100`, and leaves the words of the labelling in the new array
`a + 4`:

* the kernel procedure `R.kernel` runs first; when it accepts, its labelling is copied and
  `k .kernel` runs;
* when it declines, the second procedure `R.second` runs on the block `t + 3300`, `a + 2200`;
  when the selection succeeds, its labelling is copied and `k .second` runs;
* when the selection fails, the whole working graph is canonized by the tape program `W`
  (`Routines.Tape.canonize`), its labelling is copied and `k .whole` runs.

`labelG_wp`: the continuation of the branch taken (`Linear.branch`) starts in a state described
by `Labelled`: the array `a + 4` holds an admissible numbering of the working graph
(`Linear.branchRel`), and the data that the comparison on the second graph needs are in place,
the number of ambiguous kernel vertices in the variable `t + 1700` after the first branch and
the recorded data of the second procedure otherwise. The cost is at most `labelCost K A' j G`.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Scales Pilot Linear Routines.Tape
open scoped Classical

variable {w : ℕ}

/-! ### Copying into a new array -/

/-- Allocate the array `dst` with the length in the variable `lim`, copy the array `src` into
it and run `k`. -/
def copyTo (s lim one src dst : ℕ) (k : Stmt) : Stmt :=
  .scope dst lim (.seq (copyArr s lim one src dst) k)

/-- Copying an array of `N` words into a new array costs at most `6 N + 4` operations. -/
theorem copyTo_runs (s lim one src dst : ℕ) (E : List ℕ) (hl : lim < s ∨ s + 2 < lim)
    (ho : one < s ∨ s + 2 < one) (hne : src ≠ dst) :
    Runs w (copyTo s lim one src dst)
      (fun σ => σ.var lim = E.length ∧ σ.var one = 1 ∧ σ.arr src = E ∧ dst ∉ σ.live ∧
        σ.used + E.length < 2 ^ w ∧ E.length + 1 < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr dst = E ∧ Grows (fun x => s ≤ x ∧ x ≤ s + 2) (· = dst) E.length σ τ)
      (fun _ => 6 * E.length + 4) := by
  rintro k Q σ hQ ⟨hN, h1, hE, hlv, hcap, hw⟩ - hk
  have hk' := hk not_false
  rw [copyTo, wp_scope, hN]
  refine ⟨hlv, hcap, ?_⟩
  set σ₂ := σ.alloc dst E.length with hσ₂
  rw [wp_seq]
  refine (((copyArr_wp (σ := σ₂) (N := E.length) hl ho (by simp [hσ₂, hN])
    (by simp [hσ₂, h1]) (by simp [hσ₂, hE, hne]) (by simp [hσ₂]) hne hw).frame').used_frame
    (fun B _ => copyArr_quiet.1 B)).mono fun c₁ τ ⟨⟨⟨hc₁, hcopy⟩, hf⟩, hu⟩ => ?_
  have g : Grows (fun x => s ≤ x ∧ x ≤ s + 2) (· = dst) E.length σ τ :=
    { var := fun x hx => by
        rw [hf.var x fun h => hx (copyArr_assigns h)]
        simp [hσ₂]
      arr := fun B hB => by
        rw [hf.arr B fun h => hB (copyArr_writes h)]
        simp [hσ₂, show B ≠ dst from hB]
      live := fun B hB hl' => by
        rw [hf.live] at hl'
        simpa [hσ₂, show B ≠ dst from hB] using hl'
      used := le_of_eq (by rw [hu, hσ₂, HState.used_alloc _ hlv])
      inp := by rw [hf.inp copyArr_quiet.2.1]; simp [hσ₂]
      out := by rw [hf.out copyArr_quiet.2.2.1]; simp [hσ₂]
      tape := by rw [(hf.tape copyArr_quiet.2.2.2).1]; simp [hσ₂]
      head := by rw [(hf.tape copyArr_quiet.2.2.2).2]; simp [hσ₂] }
  refine (hk' τ ⟨by rw [hcopy]; simp [hσ₂, hE, hne], g⟩).mono fun c τ' h => ?_
  simp only [HState.free_out]
  exact hQ _ _ _ (by beta_reduce; omega) h

/-- The incidence lists are kept by a routine whose frame avoids them. -/
theorem hasRows_grows {t a n c : ℕ} {es : List (ℕ × ℕ)} {σ τ : HState} {V As : ℕ → Prop}
    (h : HasRows t a n es σ) (g : Grows V As c σ τ) (h0 : ¬ V t) (h1 : ¬ V (t + 1))
    (h4 : ¬ V (t + 4)) (a1 : ¬ As (a + 1)) (a2 : ¬ As (a + 2)) (a3 : ¬ As (a + 3)) :
    HasRows t a n es τ :=
  h.congr (g.var _ h0) (g.var _ h1) (g.var _ h4) (g.arr _ a1) (g.arr _ a2) (g.arr _ a3)

/-! ### The labelling phase -/

/-- Allocate the numbering `Π` (array `a + 4`, `n` cells), copy the labelling in the array
`src` into it and run `k`. -/
def toPi (t a src : ℕ) (k : Stmt) : Stmt := copyTo (t + 60) t (t + 4) src (a + 4) k

/-- **The labelling phase on the first graph.** -/
def labelG (R : Procs) (W : Program) (t a : ℕ) (k : Branch → Stmt) : Stmt :=
  R.kernel (t + 200) (a + 100) (toPi t a (a + 100 + 1037) (k .kernel))
    (R.second (t + 200) (a + 100) (t + 3300) (a + 2200) (t + 3300) (a + 2200)
      (.ite (t + 3300 + 4) (toPi t a (a + 2200 + 9) (k .second))
        (.seq (.alu .mul (t + 220) t (t + 4))
          (canonize W (t + 220) (a + 100) (toPi t a (a + 100 + 4) (k .whole))))))

/-- The state after the labelling of the working graph `X` by the branch `br`: the words of an
admissible numbering in the array `a + 4`; after the first branch the number of ambiguous
kernel vertices in the variable `t + 1700`, otherwise the recorded data of the second procedure
in the block `t + 3300`, `a + 2200`; the phase changes only the variables
`t + 60, …, t + 3499` and the arrays `a + 4` and `a + 104, …, a + 2299`. -/
structure Labelled (C : Relations.GraphCanonizer) (Log : LogPred) (w t a n : ℕ) (X : Graph n)
    (br : Branch) (c : ℕ) (σ τ : HState) : Prop where
  pi : ∃ π : Equiv.Perm (Fin n),
    branchRel kernelSide denseSide C X π ∧ τ.arr (a + 4) = permWords π
  ambig : br = .kernel → τ.var (t + 200 + 1500) = Kernel.numAmbiguous X (ℓ n)
  log : br ≠ .kernel → Log w (t + 3300) (a + 2200) n X τ
  grows : Grows (fun x => t + 60 ≤ x ∧ x < t + 3500)
    (fun B => B = a + 4 ∨ (a + 104 ≤ B ∧ B < a + 2300)) c σ τ

/-- **The labelling phase on the first graph.** From the state after the first phase, the
continuation of the branch taken on the working graph starts in a state described by
`Labelled`, after at most `labelCost K A' j G` operations, for every constant `A'` that is at
least the constant of the routines and absorbs the canonization of the whole graph. -/
theorem labelG_wp {R : Procs} {Log : LogPred} {A A' A₀ j K κ₀ e₀ κW : ℕ} {W : Program}
    {F : ∀ u, Graph u → Graph u} (hW : WiebkingSpec A₀ j W κW F)
    (hR : Contracts R hW.canonizerAt Log A j K κ₀ e₀) (hA : A ≤ A')
    (hfb : ∀ u, 50 * (u + 1) ^ 2 + f A₀ j u + Program.regBound W ≤ f A' j u)
    {t a n : ℕ} {G : Graph n} {S : ℕ → Prop} {u : ℕ} (hκ : κ₀ * b n ≤ w)
    (hκW : κW * b n ≤ w) (hw : 4 * (n * n + n + 1) < 2 ^ w)
    (hcap : u + 2 * (n + 2) ^ e₀ + 2 * n < 2 ^ w)
    (hS : ∀ B, S B → B < a ∨ B = a ∨ B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
    (k : Branch → Stmt) (Q : ℕ → List ℕ → Prop) (hQ : CostAntitone Q) {σ : HState}
    (hF : Fronted t a n G σ) (hB : Base S u σ)
    (hk : ∀ br τ, branch kernelSide (work G) = br →
      Labelled (hW.canonizerAt w) Log w t a n (work G) br (2 * (n + 2) ^ e₀ + 2 * n) σ τ →
      WP w (k br) (fun c τ' => Q (labelCost K A' j G + c) τ'.out) τ) :
    WP w (labelG R W t a k) (fun c τ' => Q c τ'.out) σ := by
  obtain ⟨esX, hX, hrows⟩ := hF.rows
  have hmX : esX.length = edgeCount (work G) := hX.length_eq
  have hlen : (vals esX).length = esX.length := by simp [vals]
  have hmn := two_mul_edgeCount_add_le (work G)
  have huse := hB.used
  -- the common ending: copy the labelling and continue
  have fin : ∀ (br : Branch) (src c₀ : ℕ) (ρ : HState) (π : Equiv.Perm (Fin n)),
      branch kernelSide (work G) = br →
      branchRel kernelSide denseSide (hW.canonizerAt w) (work G) π →
      ρ.arr src = permWords π → src ≠ a + 4 →
      (br = .kernel → ρ.var (t + 200 + 1500) = Kernel.numAmbiguous (work G) (ℓ n)) →
      (br ≠ .kernel → Log w (t + 3300) (a + 2200) n (work G) ρ) →
      Grows (fun x => t + 63 ≤ x ∧ x < t + 3500) (fun B => a + 104 ≤ B ∧ B < a + 2300)
        (2 * (n + 2) ^ e₀ + n) σ ρ →
      c₀ + 6 * n + 4 ≤ labelCost K A' j G →
      WP w (toPi t a src (k br)) (fun c τ' => Q (c₀ + c) τ'.out) ρ := by
    intro br src c₀ ρ π hbr hπ hsrc hne ha hlog g hc
    have hu := g.used
    refine copyTo_runs (t + 60) t (t + 4) src (a + 4) (permWords π) (by omega) (by omega) hne
      (k br) (fun c o => Q (c₀ + c) o) ρ (hQ.shift _)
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
  refine hR.kernel w (t + 200) (a + 100) n (work G) esX hX hκ _ _ Q σ hQ
    ⟨hrows, fun B hB' => hB.fresh B fun h => by have := hS B h; omega, by omega, hB.tape,
      hB.head⟩ (fun hd τ₁ g₁ => ?_) (fun hacc τ₁ p₁ => ?_)
  · -- the kernel procedure declines: the second procedure
    have hkw := kernelWork_of_declines A j hd
    have rows₁ : HasRows (t + 200) (a + 100) n (vals esX) τ₁ :=
      hasRows_grows hrows g₁ (by simp [win]) (by simp [win]) (by simp [win]) (by omega)
        (by omega) (by omega)
    have B₁ := hB.grow g₁
    have hu₁ := B₁.used
    refine hR.second w (t + 200) (a + 100) (t + 3300) (a + 2200) n (work G) esX hX hκ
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
    by_cases hsel : (Refine.selection (work G)).isSome
    · -- the selection succeeds
      have hfl : τ₂.var (t + 3300 + 4) ≠ 0 := by rw [p₂.flag]; simp [hsel]
      simp only [hfl, ↓reduceIte]
      obtain ⟨π, hπ, hπa⟩ := p₂.out hsel
      refine (fin .second (a + 2200 + 9) (K * (n + esX.length + 1 + kernelWork A j (work G)) +
        K * (Components.denseCount A j (work G) + 1) + 1) τ₂ π (by simp [branch, hd, hsel])
        (Or.inr ⟨hd, hπ⟩) hπa (by omega) (fun h => by cases h) (fun _ => p₂.log)
        (g₁₂.mono (fun x hx => by simp only [win] at hx; omega) (fun B hB' => by omega)
          (by omega)) ?_).mono fun c τ' h => hQ _ _ _ (by omega) h
      have := cost_second (K := K) (j := j) hA hd
      simp only [hkw, hmX, Nat.add_zero]
      omega
    · -- the selection fails: the canonization of the whole working graph
      have hfl : τ₂.var (t + 3300 + 4) = 0 := by rw [p₂.flag]; simp [hsel]
      simp only [hfl, ↓reduceIte]
      rw [wp_seq, wp_alu]
      simp only [AluOp.eval, v₂ t (by omega), v₂ (t + 4) (by omega), hF.var_n, hF.one,
        Nat.mul_one]
      refine ⟨by omega, ?_⟩
      set τ₃ := τ₂.setVar (t + 220) n with hτ₃
      have rows₂ : HasRows (t + 200) (a + 100) n (vals esX) τ₂ :=
        hasRows_grows hrows g₁₂ (by simp [win]) (by simp [win]) (by simp [win]) (by omega)
          (by omega) (by omega)
      have fr₂ : ∀ B, a + 104 ≤ B → B < a + 1100 → B ∉ τ₂.live ∧ τ₂.arr B = [] :=
        fun B h1 h2 => B₂.fresh B fun h => by
          rcases h with h | h | h
          · have := hS B h; omega
          · omega
          · omega
      obtain ⟨-, hTime, -⟩ := hW.writes hκW (work G)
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
      refine (fin .whole (a + 100 + 4) (K * (n + esX.length + 1 + kernelWork A j (work G)) +
        K * (Components.denseCount A j (work G) + 1) + 2 +
        (tapeTime w W (work G) + Program.regBound W + 21 * n * n + 29 * n + 10 * esX.length +
          26)) τ₄ (tapeLabel w W (work G))
        ((branch_eq_whole_iff kernelSide _).2 ⟨hd, Option.not_isSome_iff_eq_none.1 hsel⟩)
        (Or.inr ⟨hd, Or.inr ⟨hsel, by rw [hW.canonizerAt_canon hκW]⟩⟩)
        (by rw [hD.perm, permWords_eq_tab]) (by omega) (fun h => by cases h)
        (fun _ => hR.log_congr _ _ _ _ _ τ₂ τ₄ p₂.log (fun x _ _ => g₃.var x (by omega))
          (fun B _ _ => g₃.arr B (by omega)))
        ((g₁₂.trans g₃).mono (fun x hx => by simp only [win] at hx; omega)
          (fun B hB' => by omega) (by omega)) ?_).mono fun c τ' h => ?_
      · have := cost_whole (K := K) hA hfb hd hsel hTime
        simp only [hkw, hmX, Nat.add_zero]
        omega
      · simp only [HState.free_out]
        exact hQ _ _ _ (by omega) h
  · -- the kernel procedure accepts
    have hacc' : Kernel.KernelAccepts (work G) (ℓ n) := not_not.1 hacc
    obtain ⟨π, hπ, hπa⟩ := p₁.out
    refine fin .kernel (a + 100 + 1037) _ τ₁ π ((branch_eq_kernel_iff kernelSide _).2 hacc')
      (Or.inl ⟨hacc', hπ⟩) hπa (by omega) (fun _ => p₁.ambig) (fun h => absurd rfl h)
      (p₁.grows.mono (fun x hx => by simp only [win] at hx; omega) (fun B hB => by omega)
        (by omega)) ?_
    have := cost_kernel (K := K) (j := j) hA hacc'
    beta_reduce
    rw [kernelWork_of_accepts A j hacc', hmX]
    omega

end GraphLinear.Driver
