import GraphLinear.Pilot.Colours
import GraphLinear.Pilot.Decision
import GraphLinear.Pilot.Number
import GraphLinear.Pilot.Output
import GraphLinear.Pilot.Read

/-!
# The canonical part of the pilot on the first graph

`phaseG fmt W R k` reads the first graph `G`, builds its incidence lists, runs two rounds of
refinement, writes its check log, numbers it onto its canonical form `canonPilot F`, sorts its
canonical edge list, writes the canonical part of the output (the sorted edge list of the
canonical form and the numbering) and runs the comparison `k`, all with the variable base `0`
and the array base `0`.

`phaseG_runs`: from the start state, the comparison starts in a state described by `GDone`
(the data of `G` that the comparison reads: `n`, `2 m`, the check log, the numbering, the
canonical edge words, the output so far, the live arrays and the used cells), after at most
`costG = 2500 (n + m + 1) + fallbackCost` operations.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine Routines.Tape

variable {A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}

/-- The canonical part on `G`: read, build the incidence lists, refine twice, log, number, sort
the canonical edge list, output it with the numbering, and run `k` (the comparison). -/
def phaseG (fmt : Format) (W : Program) (R : Procs) (k : Stmt) : Stmt :=
  readG fmt 0 0 <| build 0 0 <| colours R 0 0 <| logCells 0 0 <| number W 0 0 <|
    R.sortEdges 0 0 <| .seq (outCanon 0 0) k

/-- The state after the canonical part on `G`, from which the comparison starts. -/
structure GDone (F : ∀ u, Graph u → Graph u) (n : ℕ) (G : Graph n) (πG : Equiv.Perm (Fin n))
    (σ : HState) : Prop where
  numbers : πG • G = canonPilot F n G
  var_n : σ.var 0 = n
  var_m2 : σ.var 1 = 2 * edgeCount G
  var_one : σ.var 4 = 1
  log : σ.arr 10 = cellLog G
  pi : σ.arr 4 = permWords πG
  L : σ.arr 11 ++ [n] = edgeWords (canonPilot F n G)
  lenL : (σ.arr 11).length = 2 * edgeCount G
  out : σ.out = edgeWords (canonPilot F n G) ++ permWords πG
  live : σ.live = [11, 4, 10, 9, 8, 7, 3, 2, 1, 0]
  used : σ.used = 8 * n + 6 * edgeCount G + 2
  marks : σ.arr 106 = []
  tape : σ.tape = fun _ => false
  head : σ.head = 0

/-- The cost of the canonical part on `G`. -/
noncomputable def costG (A j R n : ℕ) (G : Graph n) : ℕ :=
  2500 * (n + edgeCount G + 1) + fallbackCost A j R n G

/-- **The canonical part on `G`.** -/
theorem phaseG_runs {R : Procs} (hR : Contracts R) (hW : WiebkingSpec A j W κW F)
    (fmt : Format) {w n : ℕ} {G : Graph n} {x : List ℕ} (hx : Presents fmt n G x)
    (y : List ℕ) (hw : 4096 * (n + n * n + 1) < 2 ^ w) (hκW : κW * Scales.b n ≤ w) :
    Runs w (phaseG fmt W R) (fun σ => σ = HState.start (x ++ y)) (fun _ => False)
      (fun _ τ => τ.inp = y ∧ ∃ πG, GDone F n G πG τ)
      (fun _ => costG A j (Program.regBound W) n G) := by
  rintro k Q σ hQ rfl - hk
  have hk' := hk not_false
  set m := edgeCount G with hm
  have hmn : m ≤ n * n := edgeCount_le_sq G
  have hwl : 4096 * (n + m + 1) < 2 ^ w := by nlinarith
  unfold phaseG
  -- 1. the parser
  refine readG_runs fmt 0 0 hx y _ Q _ hQ ⟨by simp, by simp, by simp; omega, by omega⟩
    (fun h => h.elim) fun _ τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁0⟩, e₁⟩ => ?_
  have hlen : (vals es).length = m := by rw [length_vals, hes.length_eq]
  have hesl : es.length = m := hes.length_eq
  have l₁ : τ₁.live = [0] := by simpa using e₁.live
  have u₁ : τ₁.used = 2 * m := by simpa using e₁.used
  -- 2. the incidence lists
  refine build_runs 0 0 (Parse.vals_lt es) _ _ τ₁ (hQ.shift _)
    ⟨by rw [u₁, hlen]; omega, v₁0, by rw [v₁1, hlen], a₁0, by simp [l₁], by simp [l₁],
      by simp [l₁]⟩ (fun h => h.elim) fun _ τ₂ b₂ => ?_
  have r₂ : HasRows 0 0 n (vals es) τ₂ := b₂.hasRows v₁0 (by rw [v₁1, hlen])
  have l₂ : τ₂.live = [3, 2, 1, 0] := by rw [b₂.live, l₁]
  have u₂ : τ₂.used = 2 * n + 4 * m + 1 := by rw [b₂.used, u₁, hlen]; ring
  -- 3. two rounds of refinement
  refine colours_runs hR.nbrLists hR.rankSigs 0 0 hes _ _ τ₂ ((hQ.shift _).shift _)
    ⟨r₂, fun i h1 h2 => by simp [l₂]; omega, fun i h1 h2 => by simp [l₂]; omega,
      by rw [u₂, hesl]; omega, by rw [hesl]; omega⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃8, a₃9, i₃, e₃⟩ => ?_
  have l₃ : τ₃.live = [9, 8, 7, 3, 2, 1, 0] := by rw [e₃.live, l₂]; rfl
  have u₃ : τ₃.used = 5 * n + 4 * m + 1 := by rw [e₃.used, u₂]; ring
  have r₃ : HasRows 0 0 n (vals es) τ₃ := r₂.ext e₃ (by simp [win]) (by simp [win])
    (by simp [win]) (by frame_tac) (by frame_tac) (by frame_tac)
  -- 4. the check log
  refine hR.logCells w 0 0 n G _ _ τ₃ (((hQ.shift _).shift _).shift _)
    ⟨r₃.var_n, r₃.var_one, a₃8, a₃9, by simp [l₃], by rw [u₃]; omega, by omega⟩
    (fun h => h.elim) fun _ τ₄ ⟨a₄10, v₄9, i₄, e₄⟩ => ?_
  have l₄ : τ₄.live = [10, 9, 8, 7, 3, 2, 1, 0] := by rw [e₄.live, l₃]; rfl
  have u₄ : τ₄.used = 7 * n + 4 * m + 2 := by rw [e₄.used, u₃]; ring
  have r₄ : HasRows 0 0 n (vals es) τ₄ := r₃.ext e₄ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  have keep₄ : ∀ B, B = 6 ∨ 100 ≤ B → τ₄.arr B = (HState.start (x ++ y)).arr B :=
    fun B hB => by
      rw [e₄.arr B (by frame_tac), e₃.arr B (by frame_tac),
        b₂.arr B (by omega) (by omega) (by omega), e₁.arr B (by frame_tac)]
  have tape₄ : τ₄.tape = fun _ => false := by
    rw [e₄.tape, e₃.tape, b₂.tape, e₁.tape]; rfl
  have head₄ : τ₄.head = 0 := by
    rw [e₄.head, e₃.head, b₂.head, e₁.head]; rfl
  -- 5. the numbering
  refine number_runs hW 0 0 hes _ _ τ₄ ((((hQ.shift _).shift _).shift _).shift _)
    ⟨r₄, v₄9, by rw [e₄.arr 9 (by simp)]; exact a₃9, by simp [l₄], by simp [l₄],
      by rw [keep₄ 6 (by simp)]; rfl, by rw [u₄]; omega, by omega, hκW, tape₄, head₄⟩
    (fun h => h.elim) fun _ τ₅ ⟨⟨πG, hπ, a₅4⟩, i₅, e₅⟩ => ?_
  have l₅ : τ₅.live = [4, 10, 9, 8, 7, 3, 2, 1, 0] := by rw [e₅.live, l₄]; rfl
  have u₅ : τ₅.used = 8 * n + 4 * m + 2 := by rw [e₅.used, u₄]; ring
  have r₅ : HasRows 0 0 n (vals es) τ₅ := r₄.ext e₅ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  have a₅0 : τ₅.arr 0 = flat (vals es) := by
    rw [e₅.arr 0 (by simp), e₄.arr 0 (by simp), e₃.arr 0 (by frame_tac),
      b₂.arr 0 (by simp) (by simp) (by simp)]
    exact a₁0
  -- 6. the canonical edge list
  refine hR.sortEdges w 0 0 n (vals es) (Parse.vals_lt es) _ _ τ₅
    (((((hQ.shift _).shift _).shift _).shift _).shift _)
    ⟨r₅.var_n, r₅.var_m2, r₅.var_one, a₅0, by rw [a₅4, length_permWords],
      fun x hx => lt_of_mem_permWords (by rwa [a₅4] at hx), by simp [l₅],
      fun i h1 h2 => by simp [l₅]; omega, by rw [u₅, hlen]; omega, by rw [hlen]; omega⟩
    (fun h => h.elim) fun _ τ₆ ⟨a₆11, i₆, e₆⟩ => ?_
  have v₆0 : τ₆.var 0 = n := by rw [e₆.var 0 (by simp [win])]; exact r₅.var_n
  have v₆1 : τ₆.var 1 = 2 * m := by rw [e₆.var 1 (by simp [win]), r₅.var_m2, hlen]
  have v₆4 : τ₆.var 4 = 1 := by rw [e₆.var 4 (by simp [win])]; exact r₅.var_one
  have a₆4 : τ₆.arr 4 = permWords πG := by rw [e₆.arr 4 (by frame_tac)]; exact a₅4
  have hL6 : (τ₆.arr 11).length = 2 * m := by
    rw [a₆11, length_flat, length_canonPairs, hlen]
  -- 7. the output of the canonical part
  rw [wp_seq]
  refine (outCanon_wp 0 0 n τ₆ v₆0 v₆4 (by rw [hL6, v₆1]) (by rw [a₆4, length_permWords])
    (by rw [v₆1]; omega)).mono fun c₇ τ₇ ⟨hc₇, hout, hinp, hvar, harr, hlive, htape, hhead⟩ => ?_
  have i₇ : τ₇.inp = y := by rw [hinp, i₆, i₅, i₄, i₃, b₂.inp, i₁]
  have hL : τ₆.arr 11 ++ [n] = edgeWords (canonPilot F n G) := by
    rw [a₆11, a₅4, flat_canonPairs hes πG, hπ]
  have g : GDone F n G πG τ₇ :=
    { numbers := hπ
      var_n := by rw [hvar 0 (by simp [win])]; exact v₆0
      var_m2 := by rw [hvar 1 (by simp [win])]; exact v₆1
      var_one := by rw [hvar 4 (by simp [win])]; exact v₆4
      log := by rw [harr, e₆.arr 10 (by frame_tac), e₅.arr 10 (by simp)]; exact a₄10
      pi := by rw [harr]; exact a₆4
      L := by rw [harr]; exact hL
      lenL := by rw [harr]; exact hL6
      out := by
        rw [hout, e₆.out, e₅.out, e₄.out, e₃.out, b₂.out, e₁.out, ← hL]
        simp [a₆4]
      live := by rw [hlive, e₆.live, l₅]; rfl
      used := by
        have : τ₇.used = τ₆.used := by simp only [HState.used, harr, hlive]
        rw [this, e₆.used, u₅, hlen]; ring
      marks := by
        rw [harr, e₆.arr 106 (by frame_tac), e₅.arr 106 (by simp), keep₄ 106 (by simp)]; rfl
      tape := by rw [htape, e₆.tape, e₅.tape]; exact tape₄
      head := by rw [hhead, e₆.head, e₅.head]; exact head₄ }
  refine (hk' τ₇ ⟨i₇, πG, g⟩).mono fun c τ' h => hQ _ _ _ ?_ h
  have hc₇' : c₇ ≤ 10 * (n + 2 * m + 1) := by simpa [v₆1] using hc₇
  beta_reduce
  unfold costG
  rw [← hm, hesl, hlen] at *
  omega

end GraphLinear.Pilot
