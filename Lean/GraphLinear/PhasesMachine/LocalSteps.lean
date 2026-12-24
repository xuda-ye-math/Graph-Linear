import GraphLinear.BlocksMachine.Code
import GraphLinear.Dense.Contracts
import GraphLinear.Structured.Incidence

/-!
# Frames of the steps of the local run

Rules for the steps of the local run on the removed set in the frame `Fr` of the block
operations: nested scopes over dead arrays (`wp_scopes_fr`), the copy of a prefix by a counting
loop (`copyLoop_wp`), the incidence lists `Incidence.build` (`build_fr`), the frames of the
dense branch and of the routine contracts as frames `Fr` (`fr_of_denseFr`, `fr_of_ext`), and
the contract of the local canonization at a smaller order (`localSpec_mono`).
-/

namespace GraphLinear.PhasesMachine.LocalSteps

open Structured Routines BlocksMachine

variable {w : ℕ}

/-- The state after the releases of the arrays of nested scopes, the innermost first. -/
def freesOf (τ : HState) (L : List (ℕ × ℕ)) : HState := L.foldr (fun p ρ => ρ.free p.1) τ

/-- **Nested scopes inside a frame.** Scopes over dead, empty arrays: the frame of the body from
the state after the allocations gives the frame of the scopes. -/
theorem wp_scopes_fr {k : Stmt} {W B : ℕ → Prop} : ∀ (L : List (ℕ × ℕ)) (σ : HState)
    (Q : ℕ → HState → Prop), (L.map Prod.fst).Nodup →
    (∀ p ∈ L, p.1 ∉ σ.live ∧ σ.arr p.1 = []) →
    σ.used + (L.map fun p => σ.var p.2).sum < 2 ^ w →
    WP w k (fun c τ => Q (c + (L.map fun p => σ.var p.2 + 1).sum) (freesOf τ L) ∧
      Fr W B (allocs σ L) τ) (allocs σ L) →
    WP w (scopes L k) (fun c τ => Q c τ ∧ Fr W B σ τ) σ
  | [], σ, Q, _, _, _, h => by simpa [scopes, allocs, freesOf] using h
  | p :: L, σ, Q, hnd, hl, hcap, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hl p (by simp)
    simp only [List.map_cons, List.sum_cons] at hcap h
    show WP w (.scope p.1 p.2 (scopes L k)) _ σ
    refine wp_scope_fr hp.1 hp.2 rfl (by omega) ?_
    refine wp_scopes_fr L (σ.alloc p.1 (σ.var p.2))
      (fun c τ => Q (c + σ.var p.2 + 1) (τ.free p.1)) hnd.2 ?_ ?_ ?_
    · intro q hq
      have hq' := hl q (by simp [hq])
      have hne : q.1 ≠ p.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem hq)
      simp only [HState.alloc_live, List.mem_cons, hne, false_or, HState.alloc_arr,
        ↓reduceIte]
      exact hq'
    · rw [HState.used_alloc _ hp.1]
      simp only [HState.alloc_var]
      omega
    · rw [allocs_cons] at h
      refine h.mono fun c τ ⟨hq, hf⟩ => ⟨?_, hf⟩
      simp only [HState.alloc_var]
      have e : c + (σ.var p.2 + 1 + (L.map fun p => σ.var p.2 + 1).sum) =
          c + (L.map fun p => σ.var p.2 + 1).sum + σ.var p.2 + 1 := by omega
      rw [e] at hq
      exact hq

/-- **The copy of a prefix** by a counting loop: the `n` cells of `l`, a prefix of `A` (`n` in
the variable `lim`), into the first `n` cells of `B`, in `5 n + 3` operations; only the counter,
the flag, the temporary and the array `B` change. -/
theorem copyLoop_wp {i lim f one x A B n : ℕ} {l : List ℕ} {W Bs : ℕ → Prop} {σ : HState}
    (hlim : σ.var lim = n) (hone : σ.var one = 1) (hl : l.length = n) (hA : l <+: σ.arr A)
    (hB : n ≤ (σ.arr B).length) (hAB : A ≠ B) (hil : i ≠ lim) (hif : i ≠ f) (hio : i ≠ one)
    (hfl : f ≠ lim) (hfo : f ≠ one) (hxi : x ≠ i) (hxl : x ≠ lim) (hxo : x ≠ one)
    (hWi : W i) (hWf : W f) (hWx : W x) (hBs : Bs B) (hw : n + 1 < 2 ^ w) :
    WP w (forLoop i lim f one (.seq (.load x A i) (.store B i x))) (fun k τ =>
      k ≤ 5 * n + 3 ∧ l <+: τ.arr B ∧ Fr W Bs σ τ) σ := by
  obtain ⟨r, hr⟩ := hA
  have hlenA : n ≤ (σ.arr A).length := by rw [← hr, List.length_append, hl]; omega
  have hgetA : ∀ k, k < n → (σ.arr A)[k]?.getD 0 = l[k]?.getD 0 := fun k hk => by
    rw [← hr, List.getElem?_append_left (by omega)]
  refine forLoop_wp_const n (fun k ρ => ρ.arr A = σ.arr A ∧ (ρ.arr B).take k = l.take k ∧
      Fr W Bs σ ρ) 2
    hil hif hio hfl hfo (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]; omega) hlim hone hw ?_ ?_ ⟨rfl, by simp, Fr.refl σ⟩ ?_ ?_
  · rintro k ρ y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.trans (Fr.setVar _ hWi _)⟩
  · rintro k ρ y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.trans (Fr.setVar _ hWf _)⟩
  · rintro k ρ hk ⟨hAρ, h1, h2⟩ hi hlim' hone'
    have hBl : (ρ.arr B).length = (σ.arr B).length := h2.len B
    rw [wp_seq, wp_load]
    refine ⟨by rw [hi, hAρ]; omega, ?_⟩
    rw [wp_store]
    simp only [HState.setVar_var, HState.setVar_arr, Function.update_self,
      Function.update_of_ne hxi.symm, hi]
    refine ⟨by rw [hBl]; omega, by omega, ?_, ?_, ?_⟩
    · simp only [HState.setArr_arr, hAB, ↓reduceIte]
      exact hAρ
    · simp only [HState.setArr_arr, ite_true]
      rw [hAρ, hgetA k hk, List.take_add_one, List.take_add_one, List.take_set, h1,
        List.getElem?_set_self (by omega)]
      rw [List.set_eq_of_length_le (by simp), List.getElem?_eq_getElem (by omega)]
      rfl
    · exact BlocksMachine.Code.fr_set (h2.trans (Fr.setVar _ hWx _)) hBs _ _
  · rintro c ρ hc ⟨-, h1, h2⟩ - - - -
    refine ⟨by omega, ?_, h2⟩
    rw [List.prefix_iff_eq_take, hl, h1, List.take_of_length_le (by omega)]

/-- **The incidence lists inside a frame.** `Incidence.build` over dead, empty arrays
`a + 1, a + 2, a + 3` with its scratch variables `t + 2, …, t + 8` in the window: the frame of
the continuation from the state of `Built` gives the frame of `build`. -/
theorem build_fr {t a n : ℕ} {es : List (ℕ × ℕ)} {k : Stmt} {W B : ℕ → Prop}
    {Q : ℕ → HState → Prop} {σ : HState} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hcap : σ.used + 2 * n + 2 * es.length + 1 < 2 ^ w)
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = 2 * es.length) (hE : σ.arr a = flat es)
    (hd : ∀ i, 1 ≤ i → i ≤ 3 → a + i ∉ σ.live ∧ σ.arr (a + i) = [])
    (hW : ∀ x, t + 2 ≤ x → x ≤ t + 8 → W x) (hB : ∀ i, 1 ≤ i → i ≤ 3 → B (a + i))
    (hk : ∀ τ, Incidence.Built t a n es σ τ → WP w k (fun c τ' =>
      Q (c + (12 * n + 30 * es.length + 19)) (((τ'.free (a + 3)).free (a + 2)).free (a + 1)) ∧
        Fr W B τ τ') τ) :
    WP w (Incidence.build t a k) (fun c τ => Q c τ ∧ Fr W B σ τ) σ := by
  refine Incidence.build_wp hes hcap h0 h1 hE (hd 1 le_rfl (by omega)).1
    (hd 2 (by omega) (by omega)).1 (hd 3 (by omega) le_rfl).1 fun τ hb => ?_
  refine (hk τ hb).mono fun c τ' ⟨hq, hf⟩ => ⟨hq, ?_⟩
  have harr : ∀ A, A ≠ a + 1 → A ≠ a + 2 → A ≠ a + 3 → ¬ B A →
      (((τ'.free (a + 3)).free (a + 2)).free (a + 1)).arr A = σ.arr A := fun A h1 h2 h3 hA => by
    simp only [HState.free_arr, h1, h2, h3, ↓reduceIte]
    rw [hf.arr A hA, hb.arr A h1 h2 h3]
  refine ⟨fun x hx => ?_, fun A hA => ?_, fun A => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [HState.free_var]
    rw [hf.var x hx, hb.var x (by by_contra hc; exact hx (hW x (by omega) (by omega)))]
  · exact harr A (fun e => hA (e ▸ hB 1 le_rfl (by omega)))
      (fun e => hA (e ▸ hB 2 (by omega) (by omega))) (fun e => hA (e ▸ hB 3 (by omega) le_rfl)) hA
  · simp only [HState.free_arr]
    by_cases e1 : A = a + 1
    · subst e1; simp [(hd 1 le_rfl (by omega)).2]
    by_cases e2 : A = a + 2
    · subst e2; simp [(hd 2 (by omega) (by omega)).2]
    by_cases e3 : A = a + 3
    · subst e3; simp [(hd 3 (by omega) le_rfl).2]
    simp only [e1, e2, e3, ↓reduceIte]
    rw [hf.len A, hb.arr A e1 e2 e3]
  · simp [hf.live, hb.live]
  · simp [hf.inp, hb.inp]
  · simp [hf.out, hb.out]
  · simp [hf.tape, hb.tape]
  · simp [hf.head, hb.head]

/-- The frame of a stage of the dense branch is a frame `Fr`. -/
theorem fr_of_denseFr {lo v d : ℕ} {L : Prop} {W B : ℕ → Prop} {σ τ : HState}
    (h : Dense.Fr lo L v d σ τ) (hW : ∀ x, win v lo 200 x → W x)
    (hB : ∀ A, d ≤ A → A < d + 100 → (L ∨ A ≠ d + 7) → B A) : Fr W B σ τ where
  var x hx := h.ext.var x fun h' => hx (hW x h')
  arr A hA := h.ext.arr A fun h' => hA (hB A h'.1 h'.2.1 h'.2.2)
  len := h.len
  live := by rw [h.ext.live, List.nil_append]
  inp := h.inp
  out := h.ext.out
  tape := h.ext.tape
  head := h.ext.head

/-- The frame of a routine contract that allocates nothing and keeps the lengths of the
written arrays is a frame `Fr`. -/
theorem fr_of_ext {V As W B : ℕ → Prop} {e : ℕ} {σ τ : HState} (h : Ext V As [] e σ τ)
    (hi : τ.inp = σ.inp) (hlen : ∀ A, As A → (τ.arr A).length = (σ.arr A).length)
    (hW : ∀ x, V x → W x) (hB : ∀ A, As A → B A) : Fr W B σ τ where
  var x hx := h.var x fun h' => hx (hW x h')
  arr A hA := h.arr A fun h' => hA (hB A h')
  len A := by
    by_cases hA : As A
    · exact hlen A hA
    · rw [h.arr A hA]
  live := by rw [h.live, List.nil_append]
  inp := hi
  out := h.out
  tape := h.tape
  head := h.head

/-- The contract of the local canonization at the order `n` gives it at every order `r ≤ n`
(structures of order at most `r` with colours below `r`). -/
theorem localSpec_mono {n r M : ℕ} {C : Relations.GraphCanonizer} {Fl : ℕ → ℕ}
    {loc : ℕ → ℕ → Stmt} (h : Dense.LocalSpec w n C Fl M loc) (hr : r ≤ n) :
    Dense.LocalSpec w r C Fl M loc :=
  fun x e k Y σ hk hvc hpc h1 h2 h3 h4 h5 h6 h7 h8 =>
    h x e k Y σ (hk.trans hr) (fun i => (hvc i).trans_le hr) hpc h1 h2 h3 h4 h5 h6 h7 h8

end GraphLinear.PhasesMachine.LocalSteps
