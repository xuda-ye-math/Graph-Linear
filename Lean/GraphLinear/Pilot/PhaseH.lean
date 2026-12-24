import GraphLinear.Pilot.PhaseG

/-!
# The comparison of the pilot on the second graph

`phaseH fmt W R` runs on the second graph `H` the same computation as `phaseG` on `G`, with the
variable base `200` and the array base `100`, under the check discipline of
`model lem::exact_comparison`: the parser cuts `H` off at the edge count of `G` and rejects
unless `H` has exactly as many edges, the check logs are compared before the numbering (so the
fallback runs on `H` only when it ran on `G`), and the decision compares the canonical edge
lists and writes `1` with the images of `σ = π_G π_H⁻¹` (`Compare.witness`) or `0`.

`phaseH_wp`: from a state described by `GDone`, the run writes a decision `d` with
`Decision G H d` after at most `costH = 2500 (n + m + 1) + fallbackCost` operations, a bound
in terms of `G` alone.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine Routines.Tape

variable {A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}

/-- The comparison on `H`: the same computation under the check discipline. -/
def phaseH (fmt : Format) (W : Program) (R : Procs) : Stmt :=
  readH fmt 200 100 1 <| build 200 100 <| colours R 200 100 <| logCells 200 100 <|
    checkLogs 0 200 100 <| number W 200 100 <| R.sortEdges 200 100 <| decide 0 200 100

/-- The cost of the comparison, in terms of `G` only (the check discipline). -/
noncomputable def costH (A j R n : ℕ) (G : Graph n) : ℕ :=
  2500 * (n + edgeCount G + 1) + fallbackCost A j R n G

/-- **The comparison on `H`.** Every step is paid by a bound in `n`, `m(G)` and the
discreteness of `G`: the parser cuts `H` off at `m(G)` edges, and the log check stops `H` before
the fallback unless `G` takes it too. -/
theorem phaseH_wp {R : Procs} (hR : Contracts R) (hW : WiebkingSpec A j W κW F)
    (fmt : Format) {w n : ℕ} {G H : Graph n} {y : List ℕ} (hy : Presents fmt n H y)
    {πG : Equiv.Perm (Fin n)} {σ : HState} (hσ : GDone F n G πG σ) (hinp : σ.inp = y)
    (hw : 4096 * (n + n * n + 1) < 2 ^ w) (hκW : κW * Scales.b n ≤ w) :
    WP w (phaseH fmt W R) (fun c τ => c ≤ costH A j (Program.regBound W) n G ∧
      ∃ d, Decision G H d ∧ τ.out = σ.out ++ d) σ := by
  set m := edgeCount G with hm
  set R' := Program.regBound W
  set Q : ℕ → List ℕ → Prop := fun c o => c ≤ costH A j R' n G ∧
    ∃ d, Decision G H d ∧ o = σ.out ++ d with hQdef
  have hQ : CostAntitone Q := fun c c' o h hq => ⟨h.trans hq.1, hq.2⟩
  have hmn : m ≤ n * n := edgeCount_le_sq G
  have hwl : 4096 * (n + m + 1) < 2 ^ w := by nlinarith
  have uσ := hσ.used
  have lσ := hσ.live
  unfold phaseH
  -- 1. the parser, with the cutoff at `m` edges
  refine readH_runs fmt 200 100 1 hy [] m (by omega) _ Q σ hQ
    ⟨by simp [hinp], hσ.var_m2, hmn, by simp [lσ], by rw [uσ]; nlinarith, by omega⟩
    (fun hne => ⟨by beta_reduce; unfold costH; omega, _,
      decision_reject fun ⟨φ⟩ => hne (edgeCount_iso φ).symm, rfl⟩)
    fun hmH τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁0⟩, e₁⟩ => ?_
  have hmH' : edgeCount H = m := not_not.1 hmH
  have hesl : es.length = m := by rw [hes.length_eq, hmH']
  have hlen : (vals es).length = m := by rw [length_vals, hesl]
  have l₁ : τ₁.live = 100 :: σ.live := by simpa using e₁.live
  have u₁ : τ₁.used = σ.used + 2 * m := e₁.used
  -- 2. the incidence lists
  refine build_runs 200 100 (Parse.vals_lt es) _ _ τ₁ (hQ.shift _)
    ⟨by rw [u₁, hlen, uσ]; omega, v₁0, by rw [v₁1, hlen], a₁0, by simp [l₁, lσ],
      by simp [l₁, lσ], by simp [l₁, lσ]⟩ (fun h => h.elim) fun _ τ₂ b₂ => ?_
  have r₂ : HasRows 200 100 n (vals es) τ₂ := b₂.hasRows v₁0 (by rw [v₁1, hlen])
  have l₂ : τ₂.live = 103 :: 102 :: 101 :: 100 :: σ.live := by rw [b₂.live, l₁]
  have u₂ : τ₂.used = σ.used + 2 * n + 4 * m + 1 := by rw [b₂.used, u₁, hlen]; ring
  -- 3. two rounds of refinement
  refine colours_runs hR.nbrLists hR.rankSigs 200 100 hes _ _ τ₂ ((hQ.shift _).shift _)
    ⟨r₂, fun i h1 h2 => by simp [l₂, lσ]; omega, fun i h1 h2 => by simp [l₂, lσ]; omega,
      by rw [u₂, hesl, uσ]; omega, by rw [hesl]; omega⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃8, a₃9, i₃, e₃⟩ => ?_
  have l₃ : τ₃.live = 109 :: 108 :: 107 :: 103 :: 102 :: 101 :: 100 :: σ.live := by
    rw [e₃.live, l₂]; rfl
  have u₃ : τ₃.used = σ.used + 5 * n + 4 * m + 1 := by rw [e₃.used, u₂]; ring
  have r₃ : HasRows 200 100 n (vals es) τ₃ := r₂.ext e₃ (by simp [win]) (by simp [win])
    (by simp [win]) (by frame_tac) (by frame_tac) (by frame_tac)
  -- 4. the check log of `H`
  refine hR.logCells w 200 100 n H _ _ τ₃ (((hQ.shift _).shift _).shift _)
    ⟨r₃.var_n, r₃.var_one, a₃8, a₃9, by simp [l₃, lσ], by rw [u₃, uσ]; omega, by omega⟩
    (fun h => h.elim) fun _ τ₄ ⟨a₄110, v₄209, i₄, e₄⟩ => ?_
  have l₄ : τ₄.live = 110 :: 109 :: 108 :: 107 :: 103 :: 102 :: 101 :: 100 :: σ.live := by
    rw [e₄.live, l₃]; rfl
  have u₄ : τ₄.used = σ.used + 7 * n + 4 * m + 2 := by rw [e₄.used, u₃]; ring
  have r₄ : HasRows 200 100 n (vals es) τ₄ := r₃.ext e₄ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  -- the data of `G` is kept by the routines on `H`
  have keepA : ∀ B, B < 100 ∨ B = 106 → τ₄.arr B = σ.arr B := fun B hB => by
    rw [e₄.arr B (by frame_tac), e₃.arr B (by frame_tac), b₂.arr B (by omega) (by omega)
      (by omega), e₁.arr B (by frame_tac)]
  have keepV : ∀ z, z < 200 → τ₄.var z = σ.var z := fun z hz => by
    rw [e₄.var z (by frame_tac), e₃.var z (by frame_tac),
      b₂.var z (by omega), e₁.var z (by frame_tac)]
  -- 5. the check against the log of `G`
  refine hR.checkLogs w 0 200 100 n _ _ τ₄ ((((hQ.shift _).shift _).shift _).shift _)
    ⟨r₄.var_n, r₄.var_one, by rw [keepA 10 (by omega), hσ.log, length_cellLog],
      by rw [a₄110, length_cellLog], by omega⟩ ?_ fun hlog τ₅ ⟨i₅, e₅⟩ => ?_
  · intro hne
    refine ⟨?_, _, decision_reject fun ⟨φ⟩ => hne ?_, ?_⟩
    · beta_reduce
      unfold costH
      rw [hlen, hesl] at *
      omega
    · rw [keepA 10 (by omega), hσ.log, a₄110, cellLog_iso φ]
    · rw [e₄.out, e₃.out, b₂.out, e₁.out]
  have hcl : cellLog G = cellLog H := by
    have := not_not.1 hlog
    rw [keepA 10 (by omega), hσ.log, a₄110] at this
    exact this
  have hfb : fallbackCost A j R' n H = fallbackCost A j R' n G :=
    fallbackCost_eq_of_discBit (discBit_eq_of_cellLog hcl).symm
  have l₅ : τ₅.live = τ₄.live := by simpa using e₅.live
  have u₅ : τ₅.used = σ.used + 7 * n + 4 * m + 2 := by rw [e₅.used, u₄]
  have r₅ : HasRows 200 100 n (vals es) τ₅ := r₄.ext e₅ (by simp [win]) (by simp [win])
    (by simp [win]) id id id
  have tape₅ : τ₅.tape = fun _ => false := by
    rw [e₅.tape, e₄.tape, e₃.tape, b₂.tape, e₁.tape]; exact hσ.tape
  have head₅ : τ₅.head = 0 := by
    rw [e₅.head, e₄.head, e₃.head, b₂.head, e₁.head]; exact hσ.head
  -- 6. the numbering of `H`, by the same branch as for `G`
  have v₅209 : τ₅.var 209 = discBit H := by rw [e₅.var _ (by frame_tac)]; exact v₄209
  have a₅109 : τ₅.arr 109 = List.ofFn (mrounds H 2) := by
    rw [e₅.arr _ id, e₄.arr _ (by frame_tac)]; exact a₃9
  refine number_runs hW 200 100 hes _ _ τ₅ (((((hQ.shift _).shift _).shift _).shift _).shift _)
    ⟨r₅, v₅209, a₅109, by simp [l₅, l₄, lσ], by simp [l₅, l₄, lσ],
      by rw [e₅.arr _ id, keepA 106 (by omega)]; exact hσ.marks, by rw [u₅, uσ]; omega,
      by omega, hκW, tape₅, head₅⟩ (fun h => h.elim) fun _ τ₆ ⟨⟨πH, hπH, a₆104⟩, i₆, e₆⟩ => ?_
  have l₆ : τ₆.live = 104 :: τ₄.live := by rw [e₆.live, l₅]; rfl
  have u₆ : τ₆.used = σ.used + 8 * n + 4 * m + 2 := by rw [e₆.used, u₅]; ring
  have r₆ : HasRows 200 100 n (vals es) τ₆ := r₅.ext e₆ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  have a₆100 : τ₆.arr 100 = flat (vals es) := by
    rw [e₆.arr _ (by frame_tac), e₅.arr _ id, e₄.arr _ (by frame_tac), e₃.arr _ (by frame_tac),
      b₂.arr _ (by omega) (by omega) (by omega)]
    exact a₁0
  -- 7. the canonical edge list of `H`
  refine hR.sortEdges w 200 100 n (vals es) (Parse.vals_lt es) _ _ τ₆
    ((((((hQ.shift _).shift _).shift _).shift _).shift _).shift _)
    ⟨r₆.var_n, r₆.var_m2, r₆.var_one, a₆100, by rw [a₆104, length_permWords],
      fun x hx => lt_of_mem_permWords (by rwa [a₆104] at hx),
      by simp [l₆, l₄, lσ], fun i h1 h2 => by simp [l₆, l₄, lσ]; omega,
      by rw [u₆, hlen, uσ]; omega, by rw [hlen]; omega⟩ (fun h => h.elim)
    fun _ τ₇ ⟨a₇111, i₇, e₇⟩ => ?_
  have keep₇ : ∀ B, B < 100 → τ₇.arr B = σ.arr B := fun B hB => by
    rw [e₇.arr _ (by frame_tac), e₆.arr _ (by frame_tac), e₅.arr _ id, keepA B (by omega)]
  have v₇201 : τ₇.var 201 = 2 * m := by rw [e₇.var _ (by frame_tac), r₆.var_m2, hlen]
  have hLG : τ₇.arr 11 ++ [n] = edgeWords (canonPilot F n G) := by
    rw [keep₇ 11 (by norm_num)]; exact hσ.L
  have hLH : τ₇.arr 111 ++ [n] = edgeWords (canonPilot F n H) := by
    rw [a₇111, a₆104, flat_canonPairs hes πH, hπH]
  have hlen111 : (τ₇.arr 111).length = 2 * m := by
    rw [a₇111, length_flat, length_canonPairs, hlen]
  have hlen11 : (τ₇.arr 11).length = 2 * m := by rw [keep₇ 11 (by norm_num)]; exact hσ.lenL
  -- 8. the decision
  refine (hR.decide w 0 200 100 n πG πH τ₇ (by omega)
    (by rw [e₇.var _ (by frame_tac)]; exact r₆.var_n) (by rw [v₇201, hlen11])
    (by rw [e₇.var _ (by frame_tac)]; exact r₆.var_one) (by rw [hlen111, hlen11])
    (by rw [keep₇ 4 (by norm_num)]; exact hσ.pi) (by rw [e₇.arr _ (by frame_tac)]; exact a₆104)
    (by rw [e₇.live, l₆, l₄, lσ]; simp) (by rw [e₇.used, u₆, hlen, uσ]; omega)
    (by rw [v₇201]; omega)).mono fun c τ' ⟨hc, hout⟩ => ?_
  have hout7 : τ₇.out = σ.out := by
    rw [e₇.out, e₆.out, e₅.out, e₄.out, e₃.out, b₂.out, e₁.out]
  refine ⟨?_, _, decision_of_lists hW.isCanonForm hσ.numbers hπH hLG hLH, ?_⟩
  · rw [v₇201] at hc
    beta_reduce
    unfold costH
    rw [hfb, hlen, hesl] at *
    omega
  · rw [hout, hout7]

end GraphLinear.Pilot
