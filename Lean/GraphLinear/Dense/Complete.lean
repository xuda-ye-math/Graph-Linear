import GraphLinear.Dense.CompleteComps
import GraphLinear.Dense.CompleteRank

/-!
# The completion meets its contract

`complete_spec`: the completion `complete` (records prop::residual, steps 2 and 3) meets
`CompleteSpec`. It sets the sizes (`compSetup_wp`), allocates the array of the records and the
array of their offsets, runs the loop over the components (`compLoop_wp`) and then the ranks,
the order and the labelling (`rankOut_wp`). The cost is at most `1200 (n + m + 1)` plus the cost
`Fl |T| + 50 (|T|² + 1)` of the local instance and the local call of every component `T`.
-/

namespace GraphLinear.Dense

open Finset Input Residual Routines Routines.Tape Structured Structured.Incidence Pilot Complete
open scoped Classical

variable {w : ℕ}

namespace Complete

/-- **The sizes**: `v + 20 := 3 n + 2 m`, `v + 21 := N + 2` and `p := 0`. -/
theorem compSetup_wp {t v n m2 N : ℕ} {σ : HState} (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (h0 : σ.var t = n) (hm : σ.var (t + 1) = m2) (h1 : σ.var (t + 4) = 1)
    (hN : σ.var (v + 9) = N) (hw : 3 * n + m2 + N + 2 < 2 ^ w) :
    WP w (compSetup t v) (fun c τ => (c ≤ 6 ∧ τ.var (v + 20) = 3 * n + m2 ∧
      τ.var (v + 21) = N + 2 ∧ τ.var (v + 22) = 0) ∧
      Keeps (win v 20 23) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  refine wp_plain (s := compSetup t v) (win v 20 23) (fun _ => False) ?_
    (fun x hx => by simp only [compSetup, Stmt.Assigns] at hx; simp only [win]; omega)
    (fun B hB => by simp [compSetup, Stmt.Writes] at hB)
    (by simp [compSetup, Stmt.Pushes]) (by simp [compSetup, Stmt.Reads])
    (by simp [compSetup, Stmt.Prints]) (by simp [compSetup, Stmt.Moves])
  wp_simp [compSetup, h0, hm, h1, hN, show t ≠ v + 20 by omega, show t ≠ v + 19 by omega,
    show t ≠ v + 16 by omega, show t ≠ v + 17 by omega]
  exact ⟨by omega, by omega, by omega, by omega, by omega, le_rfl, by ring⟩

end Complete

/-- **The completion** meets its contract. -/
theorem complete_spec : CompleteSpec complete := by
  intro w M t a v d n X es C Fl loc I σ hL hes hI hE hC
  obtain ⟨Ts, hT1, hT2, hT3, hN9, h12, h13⟩ := hC.comps
  have hTs : Listing X I Ts := ⟨hT1, hT2, hT3⟩
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hR := hE.rows
  have h0 : σ.var t = n := hR.var_n
  have hm : σ.var (t + 1) = 2 * es.length := by rw [hR.var_m2]; simp [vals]
  have h1 : σ.var (t + 4) = 1 := hR.var_one
  have hcap := hE.cap
  have hvl : (vals es).length = es.length := by simp [vals]
  rw [hvl] at hcap
  have hNn : Ts.length ≤ n := hTs.length_le
  set N := Ts.length with hNdef
  set B := 3 * n + 2 * es.length with hBdef
  suffices key : WP w (complete loc t a v d) (fun c τ =>
      c ≤ 1200 * (n + es.length + 1) + componentCost (compCost Fl) X I ∧
      (∃ π : Equiv.Perm (Fin n), IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X I π ∧
        τ.arr (d + 9) = permWords π) ∧
      Keeps (win v 20 200) (fun A => A = d + 5 ∨ A = d + 9 ∨ A = d + 11 ∨
        (d + 20 ≤ A ∧ A < d + 100)) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used ∧
      (τ.arr (d + 5)).length = n ∧ (τ.arr (d + 11)).length = n) σ by
    refine key.dead_nil.mono fun c τ ⟨⟨hc, hout, hK, hl, hu, h5, h11⟩, hD⟩ => ?_
    have h9 : (τ.arr (d + 9)).length = n := by
      obtain ⟨π, -, hπ⟩ := hout
      rw [hπ]; simp [permWords]
    refine ⟨hc, hout, hK.arr _ (by omega), ?_, hK.inp, fun A => ?_⟩
    · exact ((hK.ext (new := []) (by simpa using hl) (by simpa using hu)).mono
        (fun x hx => by simp only [win] at hx ⊢; omega) fun A hA => by omega)
    · by_cases e5 : A = d + 5
      · rw [e5, h5, hE.len 5 (by omega) (by omega) (by omega)]
      by_cases e9 : A = d + 9
      · rw [e9, h9, hE.len 9 (by omega) (by omega) (by omega)]
      by_cases e11 : A = d + 11
      · rw [e11, h11, hE.len 11 (by omega) (by omega) (by omega)]
      by_cases eS : d + 20 ≤ A ∧ A < d + 100
      · have hA := hE.scratch (A - d) (by omega) (by omega)
        have hA' := hE.dead (A - d) (by omega) (by omega)
        rw [show d + (A - d) = A by omega] at hA hA'
        rw [hD A hA hA', hA']
      · rw [hK.arr A (by omega)]
  rw [complete, wp_seq]
  refine (compSetup_wp hs1 h0 hm h1 hN9 (by omega)).mono
    fun c₀ σs ⟨⟨hc₀, h20, h21, h22⟩, hK₀, hl₀, hu₀⟩ => ?_
  have hvs : ∀ x, ¬ win v 20 23 x → σs.var x = σ.var x := hK₀.var
  have has : ∀ A, σs.arr A = σ.arr A := fun A => hK₀.arr A id
  have hnl : ∀ i, 20 ≤ i → i < 100 → d + i ∉ σs.live := fun i h₁ h₂ => by
    rw [hl₀]; exact hE.scratch i h₁ h₂
  rw [wp_scope, h20]
  refine ⟨hnl 20 (by omega) (by omega), by rw [hu₀]; omega, ?_⟩
  rw [wp_scope, HState.alloc_var, h21]
  have hl21 : d + 21 ∉ (σs.alloc (d + 20) B).live := by
    simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hnl 21 (by omega) (by omega)⟩
  refine ⟨hl21, by rw [HState.used_alloc _ (hnl 20 (by omega) (by omega)), hu₀]; omega, ?_⟩
  rw [wp_seq]
  set σ₀ := (σs.alloc (d + 20) B).alloc (d + 21) (N + 2) with hσ₀
  have hl0 : σ₀.live = (d + 21) :: (d + 20) :: σ.live := by
    rw [hσ₀, HState.alloc_live, HState.alloc_live, hl₀]
  have hu0 : σ₀.used = σ.used + B + (N + 2) := by
    rw [hσ₀, HState.used_alloc _ hl21, HState.used_alloc _ (hnl 20 (by omega) (by omega)), hu₀]
  have hv0 : ∀ x, ¬ win v 20 23 x → σ₀.var x = σ.var x := fun x hx => by
    rw [hσ₀, HState.alloc_var, HState.alloc_var]; exact hvs x hx
  have ha0 : ∀ A, A ≠ d + 20 → A ≠ d + 21 → σ₀.arr A = σ.arr A := fun A h₁ h₂ => by
    simp only [hσ₀, HState.alloc_arr, h₁, h₂, ↓reduceIte]; exact has A
  have hctx : Ctx w M t a v d n X es I Ts σ₀ :=
    { rows := hR.congr (hv0 _ (by simp only [win]; omega)) (hv0 _ (by simp only [win]; omega))
        (hv0 _ (by simp only [win]; omega)) (ha0 _ (by omega) (by omega))
        (ha0 _ (by omega) (by omega)) (ha0 _ (by omega) (by omega))
      sep := ⟨hs1, hs2⟩
      nv := by rw [hv0 _ (by simp only [win]; omega), hN9]
      bv := by rw [hσ₀, HState.alloc_var, HState.alloc_var, h20]
      fa := fun j hj i hi => by
        have hjl : j < (valsOf Ts).length := by simpa using hj
        have hil : i < len (valsOf Ts) j := by
          rw [len, valsOf_getD, List.length_map]; exact hi
        have hx : offs (valsOf Ts) j + i < Ts.flatten.length := by
          have := offs_le_length (valsOf Ts) (j + 1)
          rw [offs_succ hjl, ← List.map_flatten, List.length_map] at this
          omega
        rw [ha0 _ (by omega) (by omega), ← List.getElem?_take_of_lt hx, h12, List.map_flatten,
          getElem?_flatten hjl hil, valsOf_getD, List.getD_eq_getElem _ _ (by simpa using hi),
          List.getElem_map]
      oc := fun j hj => by
        have e := congrArg (fun l : List ℕ => l[j]?) h13
        rw [List.getElem?_take_of_lt (by omega), getElem?_tab _ (by omega)] at e
        rw [ha0 _ (by omega) (by omega)]
        exact e
      sr := fun x hx => by rw [ha0 _ (by omega) (by omega)]; exact hC.sr x hx
      marks := by rw [ha0 _ (by omega) (by omega)]; exact hC.named.marks
      live := ⟨σ.live, hl0, hE.scratch⟩
      roffLen := by simp [hσ₀, hNdef]
      tape := by rw [hσ₀, HState.alloc_tape, HState.alloc_tape, hK₀.tape]; exact hE.tape
      head := by rw [hσ₀, HState.alloc_head, HState.alloc_head, hK₀.head]; exact hE.head
      cap := by rw [hu0]; omega }
  have hinv0 : LoopInv v d n X I C Ts B σ₀ σ₀ 0 :=
    { p := by rw [hσ₀, HState.alloc_var, HState.alloc_var, h22]; simp [recLen]
      recs := by simp [hσ₀, padArr, recFlat]
      roff := by simp [hσ₀, replicate_eq_tab, hNdef]
      lab := fun j' hj' => absurd hj' (Nat.not_lt_zero _)
      labLen := by rw [ha0 _ (by omega) (by omega)]; exact hE.len 5 (by omega) (by omega) (by omega)
      locLen := by
        rw [ha0 _ (by omega) (by omega)]; exact hE.len 11 (by omega) (by omega) (by omega)
      keeps := Keeps.refl σ₀
      live := rfl
      used := rfl
      dead := fun i h₁ h₂ => by rw [ha0 _ (by omega) (by omega)]; exact hE.dead i (by omega) h₂ }
  refine (compLoop_wp hL hes hTs hctx hinv0).mono fun c₁ ρ ⟨hc₁, hP⟩ => ?_
  have hv : ∀ x, ¬ win v 22 200 x → ρ.var x = σ₀.var x := hP.keeps.var
  have ha : ∀ A, ¬ Complete.LoopArrs d A → ρ.arr A = σ₀.arr A := hP.keeps.arr
  refine (rankOut_wp hes hI hTs hctx hP
    (by rw [hv _ (by simp only [win]; omega), hv0 _ (by simp only [win]; omega)]
        exact hC.named.nn)
    (by rw [ha _ (by simp only [Complete.LoopArrs]; omega), ha0 _ (by omega) (by omega)]
        exact hC.named.names)
    (by rw [ha _ (by simp only [Complete.LoopArrs]; omega), ha0 _ (by omega) (by omega)]
        exact hE.len 9 (by omega) (by omega) (by omega))).mono
    fun c₂ τ ⟨hc₂, hout, hK, hl, hu⟩ => ?_
  set τf := (τ.free (d + 21)).free (d + 20) with hτf
  have hKf : Keeps (win v 20 200) (fun A => A = d + 5 ∨ A = d + 9 ∨ A = d + 11 ∨
      (d + 20 ≤ A ∧ A < d + 100)) σ τf :=
    (hK₀.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun A h => h.elim).trans
      ((((Keeps.refl σs).alloc (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) B).alloc
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) (N + 2)).trans
        ((hP.keeps.mono (fun x hx => by simp only [win] at hx ⊢; omega)
          fun A h => by simp only [Complete.LoopArrs] at h; omega).trans
          ((hK.mono (fun x hx => by simp only [win] at hx ⊢; omega) fun A h => by omega).trans
            (((Keeps.refl τ).free (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))).free
              (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))
  have hlf : τf.live = σ.live := by
    simp only [hτf, HState.free_live, hl, hP.live, hl0, List.tail_cons]
  have h5 : (τf.arr (d + 5)).length = n := by
    rw [show τf.arr (d + 5) = τ.arr (d + 5) by simp [hτf], hK.arr _ (by omega)]
    exact hP.labLen
  have h11 : (τf.arr (d + 11)).length = n := by
    rw [show τf.arr (d + 11) = τ.arr (d + 11) by simp [hτf], hK.arr _ (by omega)]
    exact hP.locLen
  have h9 : τf.arr (d + 9) = τ.arr (d + 9) := by simp [hτf]
  have hcost := sum_bodyCost_le hTs Fl es
  refine ⟨by omega, by rw [h9]; exact hout, hKf, hlf, ?_, h5, h11⟩
  simp only [HState.used]
  rw [hlf]
  refine usedOf_congr fun A hA => ?_
  have hA' : ¬ (d + 20 ≤ A ∧ A < d + 100) := by
    rintro ⟨h₁, h₂⟩
    have := hE.scratch (A - d) (by omega) (by omega)
    rw [show d + (A - d) = A by omega] at this
    exact this hA
  by_cases e5 : A = d + 5
  · rw [e5, h5, hE.len 5 (by omega) (by omega) (by omega)]
  by_cases e9 : A = d + 9
  · obtain ⟨π, -, hπ⟩ := hout
    rw [e9, h9, hπ, hE.len 9 (by omega) (by omega) (by omega)]
    simp [permWords]
  by_cases e11 : A = d + 11
  · rw [e11, h11, hE.len 11 (by omega) (by omega) (by omega)]
  rw [hKf.arr A (by omega)]

end GraphLinear.Dense
