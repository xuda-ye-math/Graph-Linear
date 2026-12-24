import GraphLinear.PhasesMachine.LocalEnv
import GraphLinear.PhasesMachine.LocalPlace
import GraphLinear.Dense.Instances

/-!
# The dense completion on the removed set and the placement

The inner part of the local run, in the allocated block of the dense branch at `vR = v + 2200`,
`dR = d + 500` on the incidence lists at `tR = v + 2000`, `aR = d + 400` (`localInner`): the
residual input with no names (`vR + 6 := 0`, the marks `1`, the colours `RCOL` copied into `dR`),
the components (`Dense.compStage`), the completion with one local call per component
(`Dense.complete`), and the placement. `localInner_wp`: from the environment `Dense.Env` of the
block at the order `r`, it gives an output `π` of the residual completion with no names and
writes `off + π b` at the position `pos b` of the labelling (`Placed`), in at most
`2100 (r + m + 1)` operations and the local calls; it changes only the variables of `runW` and
the arrays of `runB`.
-/

namespace GraphLinear.PhasesMachine.LocalDense

open Finset Input Structured Routines BlocksMachine Scales Pilot LocalSteps LocalEnv
open scoped Classical

variable {w : ℕ}

/-- The variables the local run may change. -/
def runW (v x : ℕ) : Prop := win v 1200 1400 x ∨ win v 2000 2400 x

/-- The arrays the local run may change. -/
def runB (d B : ℕ) : Prop := B = d + 9 ∨ d + 400 ≤ B ∧ B < d + 600

/-- The labelling after the local run: an output `π` of the residual completion on `(X, I)`
with the local canonization of `C`; the labelling `d + 9` holds `off + π b` at the position
`pos b` and agrees with `g` elsewhere. -/
def Placed (C : Relations.GraphCanonizer) {r : ℕ} (X : Graph r) (I : Residual.Input r)
    (d off : ℕ) (pos : Fin r → ℕ) (g : List ℕ) (τ : HState) : Prop :=
  ∃ π : Equiv.Perm (Fin r), Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X I π ∧
    (∀ b, (τ.arr (d + 9))[pos b]? = some (off + (π b : ℕ))) ∧
    ∀ x, (∀ b, x ≠ pos b) → (τ.arr (d + 9))[x]? = g[x]?

theorem Placed.of_arr {C : Relations.GraphCanonizer} {r : ℕ} {X : Graph r}
    {I : Residual.Input r} {d off : ℕ} {pos : Fin r → ℕ} {g : List ℕ} {τ τ' : HState}
    (h : Placed C X I d off pos g τ) (e : τ'.arr (d + 9) = τ.arr (d + 9)) :
    Placed C X I d off pos g τ' := by
  rw [Placed, e]; exact h

/-- A function on `Fin r` extended by `0` to all numbers. -/
def ext0 {r : ℕ} (f : Fin r → ℕ) (b : ℕ) : ℕ := if h : b < r then f ⟨b, h⟩ else 0

theorem ext0_of_lt {r : ℕ} (f : Fin r → ℕ) {b : ℕ} (h : b < r) : ext0 f b = f ⟨b, h⟩ := by
  simp [ext0, h]

/-- The inner part of the local run (after the allocation of the block). -/
def localInner (loc : ℕ → ℕ → Stmt) (v d : ℕ) : Stmt :=
  .seq (.const (v + 2206) 0) <|
  .seq (Dense.fillArr (v + 2000) (v + 2200) (d + 504) 1) <|
  .seq (Dense.copyArr (v + 2000) (v + 2200) (d + 112) (d + 500)) <|
  .seq (Dense.compStage (v + 2000) (d + 400) (v + 2200) (d + 500)) <|
  .seq (Dense.complete loc (v + 2000) (d + 400) (v + 2200) (d + 500)) <|
  place v d

/-- The frame of the block of the dense branch on the removed set. -/
def blkW (v x : ℕ) : Prop := win (v + 2200) 6 200 x

/-- The arrays of the block of the dense branch on the removed set, except the sizes. -/
def blkB (d B : ℕ) : Prop := d + 500 ≤ B ∧ B < d + 600 ∧ B ≠ d + 507

/-- **The inner part of the local run.** -/
theorem localInner_wp {loc : ℕ → ℕ → Stmt} {M v d r off : ℕ} {C : Relations.GraphCanonizer}
    {Fl : ℕ → ℕ} {X : Graph r} {es : List (Fin r × Fin r)} {rcol rl pos : Fin r → ℕ}
    {σ : HState} (hL : Dense.LocalSpec w r C Fl M loc) (hes : IsEdgeList X es)
    (hE : Dense.Env w M (v + 2000) (d + 400) (v + 2200) (d + 500) r (Incidence.vals es) σ)
    (hcl : ∀ b, rcol b < r) (hrc : List.ofFn rcol <+: σ.arr (d + 112))
    (hr : σ.var (v + 208) = r) (h1 : σ.var (v + 204) = 1) (hoff : σ.var (v + 202) = off)
    (hrl : ∀ b : Fin r, (σ.arr (d + 111))[b.val]? = some (rl b))
    (horig : ∀ b, (σ.arr (d + 101))[rl b]? = some (pos b))
    (hpos : ∀ b, pos b < (σ.arr (d + 9)).length) (hinj : Function.Injective pos)
    (hoffw : off + r ≤ 2 ^ w) :
    WP w (localInner loc v d) (fun c τ =>
      c ≤ 2100 * (r + es.length + 1) +
        Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ ∧
      Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) τ ∧ Fr (runW v) (runB d) σ τ) σ := by
  have hcap := hE.cap
  have hn := hE.rows.var_n
  have hone := hE.rows.var_one
  unfold localInner
  -- the number of names
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  set σa := σ.setVar (v + 2206) 0 with hσa
  -- the marks
  rw [wp_seq]
  refine (Dense.fillArr_spec w (v + 2000) (v + 2200) (d + 504) 1 r σa
    (by simp [hσa, hn]) (by simp [hσa, hone]) (Or.inl (by omega))
    (by simp [hσa]; exact hE.len 4 (by omega) (by omega) (by omega)) (by nlinarith)).mono
    fun c₁ σb ⟨hc₁, hfill, hib, heb⟩ => ?_
  have Fb : Fr (blkW v) (blkB d) σ σb :=
    (Fr.setVar σ (by simp only [blkW, win]; omega) 0).trans
      (fr_of_ext heb hib (fun A hA => by
          subst hA; rw [hfill, List.length_replicate]
          simp; exact (hE.len 4 (by omega) (by omega) (by omega)).symm)
        (fun x hx => by simp only [blkW, win] at hx ⊢; omega)
        (fun A hA => by simp only [blkB]; omega))
  have vb : ∀ x, ¬ win (v + 2200) 20 30 x → σb.var x = σa.var x := fun x hx => heb.var x hx
  have ab : ∀ A, A ≠ d + 504 → σb.arr A = σ.arr A := fun A hA => heb.arr A hA
  -- the colours
  rw [wp_seq]
  unfold Dense.copyArr
  refine (copyLoop_wp (i := v + 2200 + 21) (lim := v + 2000) (f := v + 2200 + 22)
    (one := v + 2000 + 4) (x := v + 2200 + 20) (A := d + 112) (B := d + 500) (n := r)
    (l := List.ofFn rcol)
    (W := fun y => y = v + 2200 + 21 ∨ y = v + 2200 + 22 ∨ y = v + 2200 + 20)
    (Bs := (· = d + 500))
    (by rw [vb _ (by simp only [win]; omega)]; simp [hσa, hn])
    (by rw [vb _ (by simp only [win]; omega)]; simp [hσa, hone])
    List.length_ofFn (by rw [ab _ (by omega)]; exact hrc)
    (by rw [ab _ (by omega)]; exact (hE.len 0 (by omega) (by omega) (by omega)).ge)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) rfl
    (by nlinarith)).mono fun c₂ σc ⟨hc₂, hpre, Fc⟩ => ?_
  have hdR : σc.arr (d + 500) = List.ofFn rcol := by
    refine (hpre.eq_of_length ?_).symm
    rw [List.length_ofFn, Fc.len, ab _ (by omega)]
    exact (hE.len 0 (by omega) (by omega) (by omega)).symm
  have Fc' : Fr (blkW v) (blkB d) σ σc :=
    Fb.trans (Fc.mono (fun x hx => by simp only [blkW, win]; omega)
      (fun A hA => by simp only [blkB]; omega))
  have hEc : Dense.Env w M (v + 2000) (d + 400) (v + 2200) (d + 500) r (Incidence.vals es) σc :=
    hE.of_fr (denseFr_of_fr (L := False) Fc' (fun x hx => hx)
      (fun A hA => ⟨hA.1, hA.2.1, Or.inr hA.2.2⟩)) (by omega)
  have hNm : Dense.Named (v + 2200) (d + 500) (⟨[], rcol⟩ : Residual.Input r) σc :=
    { nn := by
        rw [Fc.var _ (by omega), vb _ (by simp only [win]; omega)]
        simp [hσa]
      names := by simp
      marks := by
        rw [Fc.arr _ (by omega), hfill]
        simp [Residual.rest, List.ofFn_const]
      cols := fun x _ => by rw [hdR]; simp }
  -- the components
  rw [wp_seq]
  refine (Dense.compStage_spec w M (v + 2000) (d + 400) (v + 2200) (d + 500) r X es ⟨[], rcol⟩
    σc hes List.nodup_nil (fun x _ => hcl x) hEc hNm).mono fun c₃ σd ⟨hc₃, hCo, Fd⟩ => ?_
  -- the completion
  rw [wp_seq]
  refine (Dense.complete_spec w M (v + 2000) (d + 400) (v + 2200) (d + 500) r X es C Fl loc
    ⟨[], rcol⟩ σd hL hes List.nodup_nil (hEc.of_fr Fd (by omega)) hCo).mono
    fun c₄ σe ⟨hc₄, ⟨π, hπ, hPI⟩, _, Fe⟩ => ?_
  have Fe' : Fr (blkW v) (blkB d) σ σe :=
    Fc'.trans ((fr_of_denseFr Fd (fun x hx => hx) (fun A h1 h2 h3 => ⟨h1, h2, by
        rcases h3 with h3 | h3
        · exact h3.elim
        · exact h3⟩)).trans
      (fr_of_denseFr Fe (fun x hx => hx) (fun A h1 h2 h3 => ⟨h1, h2, by
        rcases h3 with h3 | h3
        · exact h3.elim
        · exact h3⟩)))
  have far : ∀ A, A < d + 500 → σe.arr A = σ.arr A := fun A hA =>
    Fe'.arr A fun h => by simp only [blkB] at h; omega
  have farv : ∀ x, x < v + 2206 → σe.var x = σ.var x := fun x hx =>
    Fe'.var x fun h => by simp only [blkW, win] at h; omega
  -- the placement
  refine (LocalPlace.place_wp (w := w) (v := v) (d := d) (r := r) (off := off)
    (rl := ext0 rl) (pi := ext0 fun b => (π b : ℕ)) (pos := ext0 pos)
    (by rw [farv _ (by omega)]; exact hr) (by rw [farv _ (by omega)]; exact h1)
    (by rw [farv _ (by omega)]; exact hoff)
    (fun b hb => by rw [far _ (by omega), ext0_of_lt _ hb]; exact hrl ⟨b, hb⟩)
    (fun b hb => by
      rw [show d + 509 = d + 500 + 9 from rfl, hPI, ext0_of_lt _ hb]
      simp [permWords, hb])
    (fun b hb => by rw [far _ (by omega), ext0_of_lt _ hb, ext0_of_lt _ hb]; exact horig _)
    (fun b hb => by rw [far _ (by omega), ext0_of_lt _ hb]; exact hpos _)
    (fun b b' hb hb' e => by
      rw [ext0_of_lt _ hb, ext0_of_lt _ hb'] at e
      exact congrArg Fin.val (hinj e))
    (fun b hb => by
      rw [ext0_of_lt _ hb]
      have := (π ⟨b, hb⟩).isLt
      omega)
    (by omega)).mono fun c₅ τ ⟨hc₅, hP, hK, Ff⟩ => ?_
  refine ⟨by omega, ⟨π, hπ, fun b => ?_, fun x hx => ?_⟩, ?_⟩
  · have := hP b.val b.isLt
    rwa [ext0_of_lt _ b.isLt, ext0_of_lt _ b.isLt] at this
  · rw [hK x fun b hb => by have := hx ⟨b, hb⟩; rwa [ext0_of_lt _ hb], far _ (by omega)]
  · refine (Fe'.mono (fun x hx => ?_) (fun A hA => ?_)).trans (Ff.mono (fun x hx => ?_)
      (fun A hA => ?_))
    · simp only [blkW, win] at hx; simp only [runW, win]; omega
    · simp only [blkB] at hA; simp only [runB]; omega
    · simp only [win] at hx; simp only [runW, win]; omega
    · simp only [runB]; omega

end GraphLinear.PhasesMachine.LocalDense
