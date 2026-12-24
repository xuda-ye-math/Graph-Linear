import GraphLinear.PhasesMachine.LocalSteps
import GraphLinear.Dense.Alloc

/-!
# The environment of the dense branch on the removed set

The local run allocates the block of the dense branch on the removed set inside its own frame.
`env_allocs`: after the scales, the allocation of the fourteen arrays of the block over dead
arrays gives the environment `Dense.Env` of the stages at the order `r`. `denseFr_of_fr` turns a
frame `Fr` inside the block into the frame of a stage, and the releases of nested scopes keep
the other arrays (`freesOf_arr`).
-/

namespace GraphLinear.PhasesMachine.LocalEnv

open Structured Routines BlocksMachine Scales Pilot LocalSteps

variable {w : ℕ}

/-- The releases of nested scopes keep the arrays outside the scopes. -/
theorem freesOf_arr : ∀ (L : List (ℕ × ℕ)) (τ : HState) (A : ℕ), A ∉ L.map Prod.fst →
    (freesOf τ L).arr A = τ.arr A
  | [], _, _, _ => rfl
  | p :: L, τ, A, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    show ((freesOf τ L).free p.1).arr A = τ.arr A
    simp only [HState.free_arr, h.1, ↓reduceIte]
    exact freesOf_arr L τ A h.2

/-- A frame `Fr` inside the block of the dense branch is a frame of a stage. -/
theorem denseFr_of_fr {lo v d : ℕ} {L : Prop} {W B : ℕ → Prop} {σ τ : HState}
    (h : Fr W B σ τ) (hW : ∀ x, W x → win v lo 200 x)
    (hB : ∀ A, B A → d ≤ A ∧ A < d + 100 ∧ (L ∨ A ≠ d + 7)) : Dense.Fr lo L v d σ τ :=
  ⟨⟨fun x hx => h.var x fun h' => hx (hW x h'), fun A hA => h.arr A fun h' => hA (hB A h'),
    by rw [h.live, List.nil_append], by rw [h.used, Nat.add_zero], h.out, h.tape, h.head⟩,
    h.inp, h.len⟩

/-- The arrays of the block with their sizes are distinct. -/
theorem nodup_blockSizes (t v d : ℕ) : ((Dense.blockSizes t v d).map Prod.fst).Nodup := by
  simp [Dense.blockSizes]

/-- The cells of the arrays of the block. -/
theorem sum_blockSizes {t v d r B : ℕ} {σ : HState} (hn : σ.var t = r)
    (hb1 : σ.var (v + 2) = B + 1) (hn1 : σ.var (v + 3) = r + 1) :
    ((Dense.blockSizes t v d).map fun p => σ.var p.2).sum = 13 * r + B + 3 := by
  simp only [Dense.blockSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn,
    hb1, hn1]
  omega

/-- The cost of the allocation of the block. -/
theorem sum_blockSizes_succ {t v d r B : ℕ} {σ : HState} (hn : σ.var t = r)
    (hb1 : σ.var (v + 2) = B + 1) (hn1 : σ.var (v + 3) = r + 1) :
    ((Dense.blockSizes t v d).map fun p => σ.var p.2 + 1).sum = 13 * r + B + 17 := by
  simp only [Dense.blockSizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn,
    hb1, hn1]
  omega

/-- The arrays of the block are dead and empty before the allocation. -/
theorem blockSizes_dead {t v d : ℕ} {σ : HState} (hd : Dead d 100 σ) :
    ∀ p ∈ Dense.blockSizes t v d, p.1 ∉ σ.live ∧ σ.arr p.1 = [] := by
  intro p hp
  simp only [Dense.blockSizes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · simpa using hd 0 (by omega)
  all_goals exact hd _ (by omega)

/-- **The environment after the allocation of the block.** -/
theorem env_allocs {M t a v d r : ℕ} {es : List (ℕ × ℕ)} {σ : HState}
    (hR : HasRows t a r es σ) (hsep : Dense.Sep t a v d) (hvb : σ.var v = b r)
    (hvl : σ.var (v + 1) = ℓ r) (hvb1 : σ.var (v + 2) = b r + 1)
    (hvn1 : σ.var (v + 3) = r + 1) (hd : Dead d 100 σ) (hT : σ.tape = fun _ => false)
    (hh : σ.head = 0)
    (hcap : σ.used + (13 * r + b r + 3) + 200 * (r + es.length + 1) + r * r + M < 2 ^ w) :
    Dense.Env w M t a v d r es (allocs σ (Dense.blockSizes t v d)) := by
  obtain ⟨hs1, hs2⟩ := hsep
  have hnd := nodup_blockSizes t v d
  have hv : ∀ x, (allocs σ (Dense.blockSizes t v d)).var x = σ.var x := fun x => by
    rw [allocs_var]
  have hout : ∀ A, (A < d ∨ d + 14 ≤ A) → (allocs σ (Dense.blockSizes t v d)).arr A = σ.arr A :=
    fun A hA => allocs_arr_of_not_mem _ _ _ (by
      simp only [Dense.blockSizes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false]
      omega)
  have hlen : ∀ p ∈ Dense.blockSizes t v d,
      ((allocs σ (Dense.blockSizes t v d)).arr p.1).length = σ.var p.2 :=
    allocs_length _ σ hnd
  have hn := hR.var_n
  exact
    { rows := hR.congr (hv _) (hv _) (hv _) (hout _ (by omega)) (hout _ (by omega))
        (hout _ (by omega))
      sep := ⟨hs1, hs2⟩
      vb := (hv _).trans hvb
      vl := (hv _).trans hvl
      vb1 := (hv _).trans hvb1
      vn1 := (hv _).trans hvn1
      len := fun i h1 h2 h3 => by
        interval_cases i <;>
          first
          | omega
          | exact (hlen (_, t) (by simp [Dense.blockSizes])).trans hn
      lenLog := (hlen (d + 7, v + 2) (by simp [Dense.blockSizes])).trans hvb1
      lenHist := (hlen (d + 8, v + 3) (by simp [Dense.blockSizes])).trans hvn1
      lenOff := (hlen (d + 13, v + 3) (by simp [Dense.blockSizes])).trans hvn1
      scratch := fun i h1 h2 hmem => by
        rw [allocs_live] at hmem
        rcases List.mem_append.1 hmem with h | h
        · simp only [Dense.blockSizes, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at h
          omega
        · exact (hd i h2).1 h
      dead := fun i h1 h2 => by
        rw [hout _ (by omega)]
        exact (hd i h2).2
      tape := by rw [allocs_tape]; exact hT
      head := by rw [allocs_head]; exact hh
      cap := by
        rw [allocs_used _ _ hnd (fun p hp => (blockSizes_dead hd p hp).1),
          sum_blockSizes hn hvb1 hvn1]
        omega }

end GraphLinear.PhasesMachine.LocalEnv
