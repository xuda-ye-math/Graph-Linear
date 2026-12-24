import GraphLinear.PhasesMachine.HistKeys

/-!
# The component order histogram on the word RAM: the routine and its contract

`histCode v d dref` puts the key bound `u + 1` into `v + 1230`, allocates the keys (`nc` cells,
the scoped array `d + 300`), fills them with the orders of the components (`fill_wp`), sorts the
indices `0, …, nc - 1` by key (`Routines.sortIdxProg` with the scratch arrays `d + 301`,
`d + 302`, `d + 303`), and writes the count and the keys in the sorted order into the log,
comparing each word with the reference log (`emit_wp`). `histImpl_spec`: the contract
`HistSpec`, in at most `43 nc + 7 u + 40 ≤ 100 (u + 1)` operations.
-/

namespace GraphLinear.PhasesMachine

namespace HistRun

open Finset Blocks Structured Routines BlocksMachine
open scoped Classical

/-- The histogram routine: the key bound, the scope of the keys, the keys, the sort and the
words. -/
def histCode (v d dref : ℕ) : Stmt :=
  .seq (.alu .add (v + 1230) (v + 1000) (v + 204)) <|
  .scope (d + 300) (v + 214) <|
  .seq (forLoop (v + 1231) (v + 214) (v + 1232) (v + 204) (fillBody v d)) <|
  sortIdxProg (v + 1220) (v + 214) (v + 1230) (d + 300) (d + 301) (d + 302) (d + 303)
    (emit v d dref)

/-- Nothing is written in a state with the same position, flag and logs. -/
theorem emitAt_of {v d dref : ℕ} {W : List ℕ} {σ τ : HState}
    (h200 : τ.var (v + 200) = σ.var (v + 200)) (h5 : τ.var (v + 5) = σ.var (v + 5))
    (hL : τ.arr (d + 100) = σ.arr (d + 100)) (hR : τ.arr (dref + 100) = σ.arr (dref + 100)) :
    EmitAt v d dref σ (σ.var (v + 200)) W 0 τ :=
  ⟨by simp [h200], by simp [hL], fun _ => hR, by simp [h5, At]⟩

end HistRun

open Finset Blocks Structured Routines BlocksMachine HistRun
open scoped Classical

/-- **The routine `hist`**: the sorted component orders, written into the log and compared. -/
def histImpl : ℕ → ℕ → ℕ → Stmt := histCode

/-- **The contract of `hist`.** -/
theorem histImpl_spec : HistSpec histImpl := by
  intro w v d dref u E σ hu h1 hcomps hdr hl hlr hdead hcap
  obtain ⟨Ts, hTs, hnc, -, hCOFF, -⟩ := hcomps
  have hncu : Ts.length ≤ u := length_le_of_isCompList hTs
  have hkeyu : ∀ i, len (famOf Ts) i ≤ u := len_famOf_le hTs
  have hWeq := histWords_eq hTs
  have hkl : ∀ i < Ts.length, len (famOf Ts) i < u + 1 := fun i _ =>
    Nat.lt_succ_of_le (hkeyu i)
  have hol : (sortIdx (len (famOf Ts)) (u + 1) Ts.length).length = Ts.length :=
    length_sortIdx hkl
  have ho : ∀ i ∈ sortIdx (len (famOf Ts)) (u + 1) Ts.length, i < Ts.length := fun i hi =>
    List.mem_range.1 ((sortIdx_perm hkl).subset hi)
  have hWl : (histWords E).length = Ts.length + 1 := by rw [hWeq]; simp [hol]
  have hemitW : ((sortIdx (len (famOf Ts)) (u + 1) Ts.length).length ::
      (sortIdx (len (famOf Ts)) (u + 1) Ts.length).map
        fun i => (tab Ts.length (len (famOf Ts)))[i]?.getD 0) = histWords E := by
    rw [hWeq, hol]
    congr 1
    exact List.map_congr_left fun i hi => getD_tab _ (ho i hi)
  have hd : ∀ i, i < 4 → d + 300 + i ∉ σ.live ∧ σ.arr (d + 300 + i) = [] := fun i hi =>
    hdead i (by omega)
  have hd0 := hd 0 (by omega)
  have hd1 := hd 1 (by omega)
  have hd2 := hd 2 (by omega)
  have hd3 := hd 3 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at hd0 hd1 hd2 hd3
  have hsepR : ∀ i, i < 4 → dref + 100 ≠ d + 300 + i := fun i hi => by omega
  unfold histImpl histCode
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, hu, h1]
  refine ⟨by omega, ?_⟩
  set σ₁ := σ.setVar (v + 1230) (u + 1) with hσ₁
  refine (wp_scope_fr (A := d + 300) (x := v + 214) (N := Ts.length)
    (Q := fun k τ => 1 + k ≤ 100 * (u + 1) ∧
      Wrote σ τ d (σ.var (v + 200)) (histWords E) ∧
      τ.var (v + 200) = σ.var (v + 200) + (histWords E).length ∧
      τ.var (v + 5) = σ.var (v + 5) *
        (if At (τ.arr (dref + 100)) (σ.var (v + 200)) (histWords E) then 1 else 0))
    (W := fun x => x = v + 5 ∨ x = v + 200 ∨ win v 1200 1400 x)
    (B := fun B => B = d + 100 ∨ d + 300 ≤ B ∧ B < d + 400)
    (by simpa [hσ₁] using hd0.1) (by simpa [hσ₁] using hd0.2) (by simp [hσ₁, hnc])
    (by simp only [hσ₁, HState.used_setVar]; omega) ?_).mono fun k τ ⟨⟨a, b, c, e⟩, f⟩ =>
      ⟨a, b, c, e, (Fr.setVar σ (by simp [win]) _).trans f⟩
  set σ₂ := σ₁.alloc (d + 300) Ts.length with hσ₂
  rw [wp_seq]
  refine (fill_wp (ls := famOf Ts) (nc := Ts.length) (by simp) (by simpa [hσ₂, hσ₁] using hCOFF)
    (by simp [hσ₂, hσ₁, hnc]) (by simp [hσ₂, hσ₁, h1]) (by simp [hσ₂]) (by omega)
    (fun i => by have := hkeyu i; omega)).mono fun c₁ ρ ⟨hc₁, hKEY, hf₁⟩ => ?_
  have hlive : ρ.live = (d + 300) :: σ.live := by rw [hf₁.live]; simp [hσ₂, hσ₁]
  have hused : ρ.used = σ.used + Ts.length := by
    rw [hf₁.used, hσ₂, HState.used_alloc _ (by simpa [hσ₁] using hd0.1)]; simp [hσ₁]
  have vρ : ∀ x, ¬ WK v x → x ≠ v + 1230 → ρ.var x = σ.var x := fun x hx hx' => by
    rw [hf₁.var x hx]; simp [hσ₂, hσ₁, hx']
  have aρ : ∀ A, A ≠ d + 300 → ρ.arr A = σ.arr A := fun A hA => by
    rw [hf₁.arr A hA]; simp [hσ₂, hσ₁, hA]
  refine sortIdxProg_wp (t := v + 1220) (nv := v + 214) (kv := v + 1230) (KEY := d + 300)
    (IN := d + 301) (C := d + 302) (OUT := d + 303) (m := Ts.length) (N := Ts.length)
    (K := u + 1) (key := len (famOf Ts)) (fun i hi => ⟨hi, hkl i hi⟩) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hused]; omega) (by rw [hlive]; simp [hd1.1])
    (by rw [hlive]; simp [hd3.1]) (by rw [hlive]; simp [hd2.1])
    (by rw [vρ _ (by simp [WK]) (by omega), hnc])
    (by rw [hf₁.var _ (by simp [WK])]; simp [hσ₂, hσ₁]) hKEY fun τ hτ => ?_
  have vτ : ∀ x, ¬ WK v x → x ≠ v + 1230 → (x < v + 1220 ∨ v + 1225 < x) →
      τ.var x = σ.var x := fun x hx hx' hx'' => by
    rw [hτ.keeps.var x (by unfold Scratch; omega), vρ x hx hx']
  have aτ : ∀ A, A ≠ d + 300 → A ≠ d + 301 → A ≠ d + 302 → A ≠ d + 303 →
      τ.arr A = σ.arr A := fun A h0 h1' h2 h3 => by
    rw [hτ.keeps.arr A (by simp only [not_or]; exact ⟨h1', h2, h3⟩), aρ A h0]
  have hE0 := emitAt_of (v := v) (d := d) (dref := dref)
    (W := ((sortIdx (len (famOf Ts)) (u + 1) Ts.length).length ::
      (sortIdx (len (famOf Ts)) (u + 1) Ts.length).map
        fun i => (tab Ts.length (len (famOf Ts)))[i]?.getD 0))
    (σ := σ) (τ := τ) (vτ _ (by simp [WK]) (by omega) (by omega))
    (vτ _ (by simp [WK]) (by omega) (by omega)) (aτ _ (by omega) (by omega) (by omega) (by omega))
    (aτ _ (hsepR 0 (by omega)) (hsepR 1 (by omega)) (hsepR 2 (by omega)) (hsepR 3 (by omega)))
  refine (emit_wp (v := v) (d := d) (dref := dref) (o := sortIdx (len (famOf Ts)) (u + 1)
    Ts.length) (K := tab Ts.length (len (famOf Ts))) hτ.out
    (by rw [hτ.keeps.arr _ (by simp)]; exact hKEY)
    (fun i hi => by rw [length_tab]; exact ho i hi)
    (by rw [vτ _ (by simp [WK]) (by omega) (by omega), hnc, hol])
    (by rw [vτ _ (by simp [WK]) (by omega) (by omega), h1]) hE0 hdr
    (by rw [hol]; rw [hWl] at hl; omega) (by rw [hol]; rw [hWl] at hlr; omega)
    (by rw [hol]; omega)).mono fun c τ' ⟨hc, hE, hf⟩ => ?_
  rw [hemitW] at hE
  rw [hol] at hc
  have hWt : (histWords E).take (Ts.length + 1) = histWords E :=
    List.take_of_length_le (by rw [hWl])
  have hL : ((((τ'.free (d + 302)).free (d + 303)).free (d + 301)).free (d + 300)).arr (d + 100) =
      τ'.arr (d + 100) := by simp
  have hR : ((((τ'.free (d + 302)).free (d + 303)).free (d + 301)).free (d + 300)).arr
      (dref + 100) = τ'.arr (dref + 100) := by
    have e : dref ≠ d + 200 ∧ dref ≠ d + 201 ∧ dref ≠ d + 202 ∧ dref ≠ d + 203 := by omega
    simp [e.1, e.2.1, e.2.2.1, e.2.2.2]
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro P hP hpre
    rw [hL, hE.log, hol, hWt]
    rw [List.prefix_iff_eq_take, hP] at hpre
    rw [hpre]
    exact List.prefix_append _ _
  · simp only [HState.free_var]
    rw [hE.cur, hol, hWl]
  · simp only [HState.free_var]
    rw [hR, hE.ok, hol, hWt]
  · refine (hf₁.mono (fun x hx => by simp only [WK, win] at hx ⊢; omega)
      fun B (hB : B = d + 300) => by omega).trans (fr_sorted hτ (hf.mono (fun x hx => by
        simp only [WE, win] at hx ⊢; omega) fun B (hB : B = d + 100) => by omega)
      (fun x hx => by simp only [Scratch, win] at hx ⊢; omega) (by simp) (by simp) (by simp)
      (by rw [aρ _ (by omega)]; exact hd1.2) (by rw [aρ _ (by omega)]; exact hd2.2)
      (by rw [aρ _ (by omega)]; exact hd3.2))

end GraphLinear.PhasesMachine
