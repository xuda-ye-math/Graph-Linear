import GraphLinear.Dense.Body

/-!
# The dense branch on the word RAM

The contract of the branch `Procs.dense` from the contracts of its stage routines and of the
local canonization routine.

* `dense_runs`: in either mode, against the compared data `R`, the branch rejects exactly when
  the run differs from `R`; otherwise it runs its continuation with the result of the branch
  (`BranchOut`); in both cases it costs at most `refCost (compCost Fl) R n m` operations.
* `denseG_runs`: on the first graph the branch records its own data and never rejects.
* `denseH_runs`: on the second graph, compared with the block of the first, it rejects exactly
  when the run differs from the data of the first graph, and every operation is charged to the
  first graph: the cost is at most `refCost (compCost Fl) (refOf G) n (edgeCount G)`.

A rejection is sound (`not_iso_of_differ`), and the decision of isomorphism does not depend on
the compared data: it is made on the labelling arrays of the two results.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

variable {n : ℕ} {w M t a v d vref dref : ℕ}

/-- The precondition of the branch on `X`: the incidence lists of `X`, a block separated from
them whose arrays are dead and empty, a blank tape, and `300 (n + m + 1) + n² + M` free
cells. -/
def DensePre (w M t a v d : ℕ) (es : List (Fin n × Fin n)) (σ : HState) : Prop :=
  HasRows t a n (Incidence.vals es) σ ∧ Sep t a v d ∧
    (∀ i, i < 100 → d + i ∉ σ.live ∧ σ.arr (d + i) = []) ∧
    (σ.tape = fun _ => false) ∧ σ.head = 0 ∧
    σ.used + 300 * (n + es.length + 1) + n * n + M < 2 ^ w

/-- The state in which the branch runs its continuation: the result of the branch, the
environment of the allocated block, and the frame of the branch. -/
def DensePost (w M t a v d : ℕ) (C : Relations.GraphCanonizer) (X : Graph n)
    (es : List (Fin n × Fin n)) (σ τ : HState) : Prop :=
  BranchOut v d C X τ ∧ Env w M t a v d n (Incidence.vals es) τ ∧ τ.inp = σ.inp ∧
    Ext (win v 0 200) (fun B => d ≤ B ∧ B < d + 100) (blockArrays d) (13 * n + b n + 3) σ τ

/-- **The contract of the branch**, in either mode, against the compared data `R`: the branch
rejects exactly when the run on `X` differs from `R`; otherwise it runs its continuation with
the result of the branch; in both cases it costs at most `refCost (compCost Fl) R n m`. -/
theorem dense_runs {Pr : Procs} (hC : Contracts Pr) {X : Graph n}
    {es : List (Fin n × Fin n)} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} (R : RefData) (hL : LocalSpec w n C Fl M loc)
    (hes : IsEdgeList X es) (hW : Words w n) :
    Runs w (Pr.dense loc t a v d vref dref)
      (fun σ => DensePre w M t a v d es σ ∧ RefMode v d vref dref X R σ)
      (fun _ => Differ X R)
      (fun σ τ => DensePost w M t a v d C X es σ τ)
      (fun _ => refCost (compCost Fl) R n es.length) := by
  rintro k Q σ hQ ⟨⟨hR, hsep, hlive, hT, hh, hcap⟩, hM⟩ hex hk
  obtain ⟨hs1, hs2⟩ := hsep
  have hbn := b_le_succ n
  rw [Procs.dense, wp_seq]
  refine (hC.denseInit w t v n _ hR.var_n hR.var_one hs1 (by omega)).mono
    fun c₀ σ₀ ⟨hc₀, hvb, hvl, hvb1, hvn1, hi₀, he₀⟩ => ?_
  have hlive₀ : σ₀.live = σ.live := he₀.live
  have hused₀ : σ₀.used = σ.used := he₀.used
  have hR₀ : HasRows t a n (Incidence.vals es) σ₀ :=
    hR.congr (he₀.var _ (by simp only [win]; omega)) (he₀.var _ (by simp only [win]; omega))
      (he₀.var _ (by simp only [win]; omega)) (he₀.arr _ not_false) (he₀.arr _ not_false)
      (he₀.arr _ not_false)
  refine (denseAlloc_runs (w := w) t v d n (b n) _ (fun c o => Q (c₀ + c) o) σ₀ (hQ.shift c₀)
    ⟨hR₀.var_n, hvb1, hvn1, fun i hi => by rw [hlive₀]; exact (hlive i (by omega)).1,
      by rw [hused₀]; omega⟩ (fun h => h.elim)
    fun _ σ₁ ⟨hlen, hl7, hl8, hl13, hi₁, he₁⟩ => ?_).mono fun c τ h => h
  have hv₁ : ∀ x, σ₁.var x = σ₀.var x := fun x => he₁.var x not_false
  have hE₁ : Env w M t a v d n (Incidence.vals es) σ₁ :=
    { rows := hR₀.congr (hv₁ _) (hv₁ _) (hv₁ _) (he₁.arr _ (by omega)) (he₁.arr _ (by omega))
        (he₁.arr _ (by omega))
      sep := ⟨hs1, hs2⟩
      vb := (hv₁ _).trans hvb
      vl := (hv₁ _).trans hvl
      vb1 := (hv₁ _).trans hvb1
      vn1 := (hv₁ _).trans hvn1
      len := hlen
      lenLog := hl7
      lenHist := hl8
      lenOff := hl13
      scratch := fun i h1 h2 hmem => by
        rw [he₁.live, hlive₀] at hmem
        rcases List.mem_append.1 hmem with h | h
        · simp only [blockArrays, List.mem_cons, List.not_mem_nil, or_false] at h
          omega
        · exact (hlive i (by omega)).1 h
      dead := fun i h1 h2 => by
        rw [he₁.arr _ (by omega), he₀.arr _ not_false]
        exact (hlive i h2).2
      tape := he₁.tape.trans (he₀.tape.trans hT)
      head := he₁.head.trans (he₀.head.trans hh)
      cap := by rw [he₁.used, hused₀, length_vals]; omega }
  have hM₁ : RefMode v d vref dref X R σ₁ :=
    (hM.of_ext he₀ (fun x hx => by simp only [win] at *; omega) (fun B hB => hB.elim)).of_ext he₁
      (fun x hx => hx.elim) (fun B hB => by omega)
  rw [wp_seq]
  refine (denseBody_wp hC hL hes hW hE₁ hM₁).mono fun c₂ σ₂ ⟨hc₂, hf₂, hD, hN⟩ => ?_
  have hout : σ₂.out = σ.out := hf₂.ext.out.trans (he₁.out.trans he₀.out)
  have hcost : c₀ + (13 * n + b n + 17 + (c₂ + 3)) ≤ refCost (compCost Fl) R n es.length := by
    have hnl : n ≤ n * ℓ n := Nat.le_mul_of_pos_right n (by have := two_le_ℓ n; omega)
    unfold refCost refCostK
    unfold refCostK at hc₂
    omega
  by_cases hdiff : Differ X R
  · refine wp_ite_of_eq (hD hdiff) ?_
    refine wp_reject_of (Q := fun c o => Q (c₀ + (13 * n + b n + 17 + (c₂ + (c + 1)))) o) ?_
    rw [hout]
    exact hQ _ _ _ hcost (hex hdiff)
  · obtain ⟨hok, hB⟩ := hN hdiff
    refine wp_ite_of_ne (by rw [hok]; exact one_ne_zero) ?_
    have hext : Ext (win v 0 200) (fun B => d ≤ B ∧ B < d + 100) (blockArrays d)
        (13 * n + b n + 3) σ σ₂ := by
      have h := ((he₀.trans he₁).trans hf₂.ext).mono (V' := win v 0 200)
        (As' := fun B => d ≤ B ∧ B < d + 100)
        (fun x hx => by
          rcases hx with (hx | hx) | hx
          · simp only [win] at *; omega
          · exact hx.elim
          · simp only [win] at *; omega)
        (fun B hB => by
          rcases hB with (hB | hB) | hB
          · exact hB.elim
          · omega
          · exact ⟨hB.1, hB.2.1⟩)
      simpa using h
    refine (hk hdiff σ₂ ⟨hB, hE₁.of_fr hf₂ le_rfl, hf₂.inp.trans (hi₁.trans hi₀), hext⟩).mono
      fun c τ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    omega

/-- **The branch on the first graph.** It never rejects; its continuation runs with the result
of the branch on `G`, which stores the compared data of `G`; the cost is at most
`refCost (compCost Fl) (refOf G) n m`. -/
theorem denseG_runs {Pr : Procs} (hC : Contracts Pr) {G : Graph n}
    {es : List (Fin n × Fin n)} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} (hL : LocalSpec w n C Fl M loc)
    (hes : IsEdgeList G es) (hW : Words w n) :
    Runs w (Pr.dense loc t a v d v d) (DensePre w M t a v d es) (fun _ => False)
      (fun σ τ => DensePost w M t a v d C G es σ τ)
      (fun _ => refCost (compCost Fl) (refOf G) n es.length) :=
  (dense_runs hC (refOf G) hL hes hW).mono (fun _ h => ⟨h, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    (fun _ _ => ⟨fun h => h.elim, fun h => not_differ_refOf G h⟩) (fun _ _ _ _ h => h)
    (fun _ _ => le_rfl)

/-- **The branch on the second graph**, in comparison mode against the result of the branch on
`G` stored in the block `vG`, `dG`: it rejects exactly when the run on `H` differs from the
data of `G` (then `G` and `H` are not isomorphic, `not_iso_of_differ`); otherwise its
continuation runs with the result of the branch on `H`. With equal edge counts every operation
is charged to `G`: the cost is at most `refCost (compCost Fl) (refOf G) n (edgeCount G)`. -/
theorem denseH_runs {Pr : Procs} (hC : Contracts Pr) {vG dG : ℕ} {G H : Graph n}
    {es : List (Fin n × Fin n)} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} (hL : LocalSpec w n C Fl M loc) (hes : IsEdgeList H es) (hW : Words w n)
    (hm : es.length = edgeCount G) (hsv : vG + 200 ≤ v ∨ v + 200 ≤ vG)
    (hsd : dG + 100 ≤ d ∨ d + 100 ≤ dG) :
    Runs w (Pr.dense loc t a v d vG dG)
      (fun σ => DensePre w M t a v d es σ ∧ BranchOut vG dG C G σ)
      (fun _ => Differ H (refOf G))
      (fun σ τ => DensePost w M t a v d C H es σ τ)
      (fun _ => refCost (compCost Fl) (refOf G) n (edgeCount G)) :=
  (dense_runs hC (refOf G) hL hes hW).mono (fun _ h => ⟨h.1, Or.inr ⟨hsv, hsd, h.2.refIn⟩⟩)
    (fun _ _ => Iff.rfl) (fun _ _ _ _ h => h) (fun _ _ => by rw [hm])

end GraphLinear.Dense
