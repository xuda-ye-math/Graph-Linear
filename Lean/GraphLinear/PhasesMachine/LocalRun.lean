import GraphLinear.PhasesMachine.LocalBlock
import GraphLinear.PhasesMachine.Local
import GraphLinear.PhasesMachine.Contracts
import GraphLinear.Structured.ExampleWP

/-!
# The local run on the removed set

`localRun_wp_of_labels`: the contract of the written routine `localRun` (components
def::phases, records lem::pieces on the machine). On the local instance
`(compressMat E K, compressCol q K)` of the removed set `K = smallSet E t` (order `r` in
`v + 208`, `2 m_R` in `v + 209`, the edge list in `EDG = d + 113`, the colours in
`RCOL = d + 112`, the points in `RL = d + 111`, the active set `o` in `ORIG = d + 101`), the
incidence lists, the dense completion with the local routine and the placement give an output
`π` of the residual completion with no names and write `off + π b` at the vertex `o[K_b]` of
the labelling for every `b < r`, leaving the other cells, in at most `3000 (r + m_R + 1)`
operations and the local calls.

Two hypotheses of the field of `LocalRunSpec` come from the labelling of the phases
(`origL_nodup`, `off_add_card_smallSet_le`): the active set `o` lists distinct vertices
(otherwise two removed vertices share a cell of the labelling and the first label is
overwritten), and the labels fit, `off + r ≤ n` (otherwise the addition `off + π b` of the
placement is not a word and the machine faults).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Input Structured Routines BlocksMachine Phases Scales Pilot
open LocalSteps LocalEnv LocalDense LocalBlock
open scoped Classical

variable {w : ℕ}

namespace LocalRun

/-- An entry of a prefix is an entry of the list. -/
theorem getElem?_of_prefix {l L : List ℕ} (h : l <+: L) {i : ℕ} (hi : i < l.length) :
    L[i]? = l[i]? := by
  obtain ⟨s, rfl⟩ := h
  exact List.getElem?_append_left hi

theorem vals_lt {r : ℕ} (es : List (Fin r × Fin r)) :
    ∀ e ∈ Incidence.vals es, e.1 < r ∧ e.2 < r := by
  intro e he
  simp only [Incidence.vals, List.mem_map] at he
  obtain ⟨f, -, rfl⟩ := he
  exact ⟨f.1.2, f.2.2⟩

/-- **The local run on a local instance** `(X, ⟨[], rcol⟩)` of order `r` with the edge list
`es`, the points `rl` and the positions `pos` in the labelling. -/
theorem localRun_wp_gen {loc : ℕ → ℕ → Stmt} {M v d r off : ℕ} {C : Relations.GraphCanonizer}
    {Fl : ℕ → ℕ} {X : Graph r} {es : List (Fin r × Fin r)} {rcol rl pos : Fin r → ℕ}
    {σ : HState} (hL : Dense.LocalSpec w r C Fl M loc) (hes : IsEdgeList X es)
    (hr : σ.var (v + 208) = r) (hm : σ.var (v + 209) = 2 * es.length)
    (h1 : σ.var (v + 204) = 1) (hoff : σ.var (v + 202) = off)
    (hedg : flat (Incidence.vals es) <+: σ.arr (d + 113))
    (hcl : ∀ b, rcol b < r) (hrc : List.ofFn rcol <+: σ.arr (d + 112))
    (hrl : ∀ b : Fin r, (σ.arr (d + 111))[b.val]? = some (rl b))
    (horig : ∀ b, (σ.arr (d + 101))[rl b]? = some (pos b))
    (hpos : ∀ b, pos b < (σ.arr (d + 9)).length) (hinj : Function.Injective pos)
    (hoffw : off + r ≤ 2 ^ w) (hdead : Dead (d + 400) 200 σ)
    (htape : σ.tape = fun _ => false) (hhead : σ.head = 0)
    (hcap : σ.used + 300 * (r + es.length + 1) + r * r + M < 2 ^ w) :
    WP w (localRun loc v d) (fun c τ =>
      c ≤ 3000 * (r + es.length + 1) + Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ ∧
      Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) τ ∧ Fr (runW v) (runB d) σ τ) σ := by
  have hbr := Dense.b_le_succ r
  -- the sizes of the local instance
  unfold localRun
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, hr, h1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, HState.setVar_var, Function.update_of_ne
    (show v + 209 ≠ v + 2000 by omega), Function.update_of_ne (show v + 204 ≠ v + 2000 by omega),
    hm, h1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  set σ₃ := ((σ.setVar (v + 2000) r).setVar (v + 2001) (2 * es.length)).setVar (v + 2004) 1
    with hσ₃
  have F₃ : Fr (runW v) (runB d) σ σ₃ :=
    ((Fr.setVar σ (by simp only [runW, win]; omega) _).trans
      (Fr.setVar _ (by simp only [runW, win]; omega) _)).trans
      (Fr.setVar _ (by simp only [runW, win]; omega) _)
  have v₃ : ∀ x, x < v + 2000 → σ₃.var x = σ.var x := fun x hx => by
    simp only [hσ₃, HState.setVar_var]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have a₃ : ∀ A, σ₃.arr A = σ.arr A := fun _ => rfl
  have hd₀ := hdead 0 (by omega)
  simp only [Nat.add_zero] at hd₀
  -- the scope of the edges
  refine (wp_scope_fr (W := runW v) (B := runB d) (N := 2 * es.length)
    (Q := fun c τ => c + 3 ≤ 3000 * (r + es.length + 1) +
      Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ ∧
      Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) τ)
    (by rw [F₃.live]; exact hd₀.1) (by rw [a₃]; exact hd₀.2) (by simp [hσ₃])
    (by rw [F₃.used]; omega) ?_).mono fun c τ ⟨⟨hc, hP⟩, hF⟩ => ⟨by omega, hP, F₃.trans hF⟩
  set σa := σ₃.alloc (d + 400) (2 * es.length) with hσa
  have hla : σa.live = (d + 400) :: σ.live := by simp [hσa, F₃.live]
  have hua : σa.used = σ.used + 2 * es.length := by
    rw [hσa, HState.used_alloc _ (by rw [F₃.live]; exact hd₀.1), F₃.used]
  rw [wp_seq]
  refine (copyLoop_wp (i := v + 1220) (lim := v + 2001) (f := v + 1221) (one := v + 204)
    (x := v + 1222) (A := d + 113) (B := d + 400) (n := 2 * es.length)
    (l := flat (Incidence.vals es))
    (W := fun y => y = v + 1220 ∨ y = v + 1221 ∨ y = v + 1222) (Bs := (· = d + 400))
    (by simp [hσa, hσ₃]) (by simp only [hσa, HState.alloc_var]; rw [v₃ _ (by omega)]; exact h1)
    (by rw [length_flat, Dense.length_vals])
    (by simp only [hσa, HState.alloc_arr, show d + 113 ≠ d + 400 by omega, ↓reduceIte]
        exact hedg)
    (by simp [hσa]) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    rfl (by omega)).mono fun c₁ σ₄ ⟨hc₁, hpre, F₄⟩ => ?_
  have hE₄ : σ₄.arr (d + 400) = flat (Incidence.vals es) := by
    refine (hpre.eq_of_length ?_).symm
    rw [F₄.len, length_flat, Dense.length_vals]
    simp [hσa]
  have v₄ : ∀ x, x < v + 1220 ∨ v + 1222 < x → σ₄.var x = σa.var x := fun x hx =>
    F₄.var x (by omega)
  have a₄ : ∀ A, A ≠ d + 400 → σ₄.arr A = σ.arr A := fun A hA => by
    rw [F₄.arr A hA]; simp [hσa, hA, a₃]
  have F₄' : Fr (runW v) (runB d) σa σ₄ :=
    F₄.mono (fun x hx => by simp only [runW, win]; omega) (fun A hA => by
      simp only [runB]; omega)
  -- the incidence lists
  refine (build_fr (t := v + 2000) (a := d + 400) (n := r) (es := Incidence.vals es)
    (W := runW v) (B := runB d) (σ := σ₄)
    (Q := fun c τ => c₁ + c + 2 * es.length + 1 + 3 ≤ 3000 * (r + es.length + 1) +
      Residual.componentCost (Dense.compCost Fl) X ⟨[], rcol⟩ ∧
      Placed C X ⟨[], rcol⟩ d off pos (σ.arr (d + 9)) (τ.free (d + 400)))
    (vals_lt es) (by rw [F₄.used, hua, Dense.length_vals]; omega)
    (by rw [v₄ _ (by omega)]; simp [hσa, hσ₃])
    (by rw [v₄ _ (by omega), Dense.length_vals]; simp [hσa, hσ₃]) hE₄
    (fun i h1 h2 => by
      refine ⟨?_, by rw [a₄ _ (by omega)]; exact (hdead i (by omega)).2⟩
      rw [F₄.live, hla]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, (hdead i (by omega)).1⟩)
    (fun x h1 h2 => by simp only [runW, win]; omega) (fun i h1 h2 => by simp only [runB]; omega)
    ?_).mono fun c τ ⟨hq, hF⟩ => ⟨hq, F₄'.trans hF⟩
  intro σ₅ hb
  have hR₅ := hb.hasRows (by rw [v₄ _ (by omega)]; simp [hσa, hσ₃])
    (by rw [v₄ _ (by omega), Dense.length_vals]; simp [hσa, hσ₃])
  have a₅ : ∀ A, A < d + 400 → σ₅.arr A = σ.arr A := fun A hA => by
    rw [hb.arr A (by omega) (by omega) (by omega), a₄ A (by omega)]
  have v₅ : ∀ x, x < v + 1220 → σ₅.var x = σ.var x := fun x hx => by
    rw [hb.var x (by omega), v₄ x (Or.inl hx)]
    simp only [hσa, HState.alloc_var]
    exact v₃ x (by omega)
  have hdead₅ : Dead (d + 500) 100 σ₅ := fun i hi => by
    have h := hdead (100 + i) (by omega)
    rw [show d + 400 + (100 + i) = d + 500 + i by omega] at h
    refine ⟨?_, by
      rw [hb.arr _ (by omega) (by omega) (by omega), a₄ _ (by omega)]; exact h.2⟩
    rw [hb.live, F₄.live, hla]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, h.1⟩
  have ht₅ : σ₅.tape = σ.tape := by rw [hb.tape, F₄.tape]; rfl
  have hh₅ : σ₅.head = σ.head := by rw [hb.head, F₄.head]; rfl
  have hu₅ : σ₅.used = σ.used + 2 * es.length + 2 * r + 2 * es.length + 1 := by
    rw [hb.used, F₄.used, hua, Dense.length_vals]
  refine (localBlock_wp (loc := loc) hL hes hR₅ hdead₅ (by rw [ht₅]; exact htape)
    (by rw [hh₅]; exact hhead) (by rw [hu₅]; nlinarith) hcl
    (by rw [a₅ _ (by omega)]; exact hrc) (by rw [v₅ _ (by omega)]; exact hr)
    (by rw [v₅ _ (by omega)]; exact h1) (by rw [v₅ _ (by omega)]; exact hoff)
    (fun b => by rw [a₅ _ (by omega)]; exact hrl b)
    (fun b => by rw [a₅ _ (by omega)]; exact horig b)
    (fun b => by rw [a₅ _ (by omega)]; exact hpos b) hinj hoffw).mono
    fun c τ ⟨hc, hP, hF⟩ => ⟨⟨by rw [Dense.length_vals]; omega, ?_⟩, hF⟩
  rw [a₅ _ (by omega)] at hP
  exact hP.of_arr (by simp)

end LocalRun

open LocalRun

/-- **The contract of the local run** (the field of `LocalRunSpec` with the two facts on the
labelling: distinct active vertices and `off + r ≤ n`). -/
theorem localRun_wp_of_labels {loc : ℕ → ℕ → Stmt} {M v d n u t off : ℕ}
    {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ} (hL : Dense.LocalSpec w n C Fl M loc)
    (E : Mat u) (q : Fin u → ℕ) (o : List ℕ) (hu : u ≤ n)
    (esR : List (Fin #(smallSet E t) × Fin #(smallSet E t)))
    (hes : IsEdgeList (Pieces.graph (compressMat E (smallSet E t) rfl) univ) esR)
    {σ : HState} (hr : σ.var (v + 208) = #(smallSet E t)) (hm : σ.var (v + 209) = 2 * esR.length)
    (h1 : σ.var (v + 204) = 1) (hoff : σ.var (v + 202) = off)
    (hedg : flat (Incidence.vals esR) <+: σ.arr (d + 113))
    (hcol : List.ofFn (rcolOf (compressMat E (smallSet E t) rfl)
      (compressCol q (smallSet E t) rfl)) <+: σ.arr (d + 112))
    (hrl : List.ofFn (fun b : Fin #(smallSet E t) =>
      ((smallSet E t).orderEmbOfFin rfl b).val) <+: σ.arr (d + 111))
    (ho : o.length = u) (horig : o <+: σ.arr (d + 101)) (ho' : ∀ x ∈ o, x < n)
    (hout : (σ.arr (d + 9)).length = n) (hdead : Dead (d + 400) 200 σ)
    (htape : σ.tape = fun _ => false) (hhead : σ.head = 0) (hw : Dense.Words w n)
    (hcap : σ.used + 300 * (u + esR.length + 1) + u * u + M < 2 ^ w)
    (hond : o.Nodup) (hoffn : off + #(smallSet E t) ≤ n) :
    WP w (localRun loc v d) (fun c τ =>
      c ≤ 3000 * (#(smallSet E t) + esR.length + 1) +
        Residual.componentCost (Dense.compCost Fl)
          (Pieces.graph (compressMat E (smallSet E t) rfl) univ)
          ⟨[], rcolOf (compressMat E (smallSet E t) rfl) (compressCol q (smallSet E t) rfl)⟩ ∧
      (∃ π : Equiv.Perm (Fin #(smallSet E t)),
        Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y)
          (Pieces.graph (compressMat E (smallSet E t) rfl) univ)
          ⟨[], rcolOf (compressMat E (smallSet E t) rfl) (compressCol q (smallSet E t) rfl)⟩
          π ∧
        (∀ b, (τ.arr (d + 9))[o.getD ((smallSet E t).orderEmbOfFin rfl b).val 0]? =
          some (off + (π b : ℕ))) ∧
        ∀ x, (∀ b, x ≠ o.getD ((smallSet E t).orderEmbOfFin rfl b).val 0) →
          (τ.arr (d + 9))[x]? = (σ.arr (d + 9))[x]?) ∧
      τ.tape = σ.tape ∧ τ.head = σ.head ∧
      Fr (fun x => win v 1200 1400 x ∨ win v 2000 2400 x)
        (fun B => B = d + 9 ∨ d + 400 ≤ B ∧ B < d + 600) σ τ) σ := by
  have hru : #(smallSet E t) ≤ u := by
    have := card_le_univ (smallSet E t)
    rwa [Fintype.card_fin] at this
  have hn2 : n < 2 ^ w := by have := hw.2.1; nlinarith
  have hrr : #(smallSet E t) * #(smallSet E t) ≤ u * u := Nat.mul_le_mul hru hru
  have hlt : ∀ b : Fin #(smallSet E t), ((smallSet E t).orderEmbOfFin rfl b).val < o.length :=
    fun b => ho ▸ ((smallSet E t).orderEmbOfFin rfl b).isLt
  refine (localRun_wp_gen (loc := loc) (rl := fun b => ((smallSet E t).orderEmbOfFin rfl b).val)
    (pos := fun b => o.getD ((smallSet E t).orderEmbOfFin rfl b).val 0)
    (localSpec_mono hL (hru.trans hu)) hes hr hm h1 hoff hedg (rcolOf_lt _ _) hcol
    (fun b => by rw [getElem?_of_prefix hrl (by simp)]; simp)
    (fun b => by
      rw [getElem?_of_prefix horig (hlt b), List.getElem?_eq_getElem (hlt b),
        List.getD_eq_getElem _ _ (hlt b)])
    (fun b => by
      rw [hout, List.getD_eq_getElem _ _ (hlt b)]
      exact ho' _ (List.getElem_mem _))
    (fun b b' e => by
      simp only at e
      rw [List.getD_eq_getElem _ _ (hlt b), List.getD_eq_getElem _ _ (hlt b')] at e
      exact ((smallSet E t).orderEmbOfFin rfl).injective (Fin.ext ((hond.getElem_inj_iff).1 e)))
    (by omega) hdead htape hhead (by nlinarith)).mono
    fun c τ ⟨hc, hP, hF⟩ => ⟨hc, hP, hF.tape, hF.head, hF⟩

end GraphLinear.PhasesMachine
