import GraphLinear.PhasesMachine.LocalDense
import GraphLinear.Dense.Final

/-!
# The block of the dense branch on the removed set

`localBlock_wp`: on the incidence lists of the removed set (order `r` at `tR = v + 2000`, the
lists at `aR = d + 400`), the scales of the dense branch at `vR = v + 2200`
(`Dense.denseInit`), the allocation of its block at `dR = d + 500` over dead arrays
(`Dense.denseAlloc`) and the inner part of the local run inside it (`localInner`) give the
labelling of `Placed`, in at most `2200 (r + m + 1)` operations and the local calls; the block
is released again, and only the variables of `runW` and the arrays of `runB` change.
-/

namespace GraphLinear.PhasesMachine.LocalBlock

open Finset Input Structured Routines BlocksMachine Scales Pilot LocalSteps LocalEnv LocalDense
open scoped Classical

variable {w : ℕ}

/-- **The block of the dense branch on the removed set.** -/
theorem localBlock_wp {loc : ℕ → ℕ → Stmt} {M v d r off : ℕ} {C : Relations.GraphCanonizer}
    {Fl : ℕ → ℕ} {X : Graph r} {es : List (Fin r × Fin r)} {rcol rl pos : Fin r → ℕ}
    {σ : HState} (hL : Dense.LocalSpec w r C Fl M loc) (hes : IsEdgeList X es)
    (hR : HasRows (v + 2000) (d + 400) r (Incidence.vals es) σ) (hdead : Dead (d + 500) 100 σ)
    (hT : σ.tape = fun _ => false) (hh : σ.head = 0)
    (hcap : σ.used + (13 * r + b r + 3) + 200 * (r + es.length + 1) + r * r + M < 2 ^ w)
    (hcl : ∀ b, rcol b < r) (hrc : List.ofFn rcol <+: σ.arr (d + 112))
    (hr : σ.var (v + 208) = r) (h1 : σ.var (v + 204) = 1) (hoff : σ.var (v + 202) = off)
    (hrl : ∀ b : Fin r, (σ.arr (d + 111))[b.val]? = some (rl b))
    (horig : ∀ b, (σ.arr (d + 101))[rl b]? = some (pos b))
    (hpos : ∀ b, pos b < (σ.arr (d + 9)).length) (hinj : Function.Injective pos)
    (hoffw : off + r ≤ 2 ^ w) :
    WP w (.seq (Dense.denseInit (v + 2000) (v + 2200))
      (Dense.denseAlloc (v + 2000) (v + 2200) (d + 500) (localInner loc v d))) (fun c τ =>
      c ≤ 2200 * (r + es.length + 1) +
        Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ ∧
      Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) τ ∧ Fr (runW v) (runB d) σ τ) σ := by
  have hbr := Dense.b_le_succ r
  rw [wp_seq]
  refine (Dense.denseInit_spec w (v + 2000) (v + 2200) r σ hR.var_n hR.var_one
    (Or.inl (by omega)) (by omega)).mono fun c₀ σ₀ ⟨hc₀, hvb, hvl, hvb1, hvn1, hi₀, he₀⟩ => ?_
  have F₀ : Fr (win (v + 2200) 0 20) (fun _ => False) σ σ₀ :=
    fr_of_ext he₀ hi₀ (fun _ h => h.elim) (fun _ h => h) (fun _ h => h)
  have hv₀ : ∀ x, x < v + 2200 → σ₀.var x = σ.var x := fun x hx =>
    F₀.var x fun h => by simp only [win] at h; omega
  have ha₀ : ∀ A, σ₀.arr A = σ.arr A := fun A => F₀.arr A not_false
  have hR₀ : HasRows (v + 2000) (d + 400) r (Incidence.vals es) σ₀ :=
    hR.congr (hv₀ _ (by omega)) (hv₀ _ (by omega)) (hv₀ _ (by omega)) (ha₀ _) (ha₀ _) (ha₀ _)
  have hdead₀ : Dead (d + 500) 100 σ₀ := hdead.of_fr F₀
  set L := Dense.blockSizes (v + 2000) (v + 2200) (d + 500) with hL'
  have hin : ∀ A, A < d + 500 → (allocs σ₀ L).arr A = σ.arr A := fun A hA => by
    rw [allocs_arr_of_not_mem _ _ _ (by
      simp only [hL', Dense.blockSizes, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      omega), ha₀]
  have hvin : ∀ x, x < v + 2200 → (allocs σ₀ L).var x = σ.var x := fun x hx => by
    rw [allocs_var, hv₀ x hx]
  rw [Dense.denseAlloc_eq]
  refine (wp_scopes_fr (W := runW v) (B := runB d) L σ₀ (fun c τ =>
      c ≤ 2100 * (r + es.length + 1) + Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ +
        (13 * r + b r + 17) ∧ Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) τ)
    (nodup_blockSizes _ _ _) (blockSizes_dead hdead₀)
    (by rw [sum_blockSizes hR₀.var_n hvb1 hvn1, F₀.used]; omega) ?_).mono
    fun c τ ⟨⟨hc, hP⟩, hF⟩ => ⟨by omega, hP, (F₀.mono (fun x hx => by
      simp only [win] at hx; simp only [runW, win]; omega) (fun _ h => h.elim)).trans hF⟩
  rw [sum_blockSizes_succ hR₀.var_n hvb1 hvn1]
  refine (localInner_wp (pos := pos) (rl := rl) hL hes
    (env_allocs hR₀ ⟨Or.inl (by omega), Or.inl (by omega)⟩ hvb hvl hvb1 hvn1 hdead₀
      (by rw [F₀.tape]; exact hT) (by rw [F₀.head]; exact hh)
      (by rw [F₀.used, Dense.length_vals]; exact hcap)) hcl
    (by rw [hin _ (by omega)]; exact hrc) (by rw [hvin _ (by omega)]; exact hr)
    (by rw [hvin _ (by omega)]; exact h1) (by rw [hvin _ (by omega)]; exact hoff)
    (fun b => by rw [hin _ (by omega)]; exact hrl b)
    (fun b => by rw [hin _ (by omega)]; exact horig b)
    (fun b => by rw [hin _ (by omega)]; exact hpos b) hinj hoffw).mono
    fun c τ ⟨hc, hP, hF⟩ => ⟨⟨by omega, ?_⟩, hF⟩
  rw [hin _ (by omega)] at hP
  refine hP.of_arr (freesOf_arr L τ (d + 9) ?_)
  simp only [hL', Dense.blockSizes, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  omega

end GraphLinear.PhasesMachine.LocalBlock
