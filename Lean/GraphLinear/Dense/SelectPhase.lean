import GraphLinear.Dense.SelectRound
import GraphLinear.Refine.RoundsBy

/-!
# The selection phase on the word RAM

`selectPhase_spec`: from the contracts of the refinement by a marked set, the size test and the
choice of the cells, the selection phase `Procs.selectPhase` computes the outcome
`selection X` of the selection loop (refinement def::select) in at most
`10000 (n ℓ + m + 1)` operations on every input. The two full rounds are refinements by the
whole vertex set (`rounds_succ_eq_refineBy`); the loop performs at most `ℓ` restricted rounds
(`length_selectionSteps_le`), the restricted round `j` costs at most
`707 (n + 1) + 600 ∑_{x ∈ A_j} deg x` operations, and the degree sums add up to at most `8 m`
(`sum_selectionSteps_degSum_le`).
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Pilot Routines Machine SelectRound
open scoped Classical

variable {n w M t a v d : ℕ}

namespace SelectPhase

/-- The degree sums of the first `j` restricted rounds. -/
noncomputable def pre (X : Graph n) (j : ℕ) : ℕ :=
  (((selectionSteps X).take j).map (stepDeg X)).sum

theorem pre_succ {X : Graph n} {j : ℕ} {s : ℕ × (Fin n → ℕ) × Finset (Fin n)}
    (hs : (selectionSteps X)[j]? = some s) : pre X (j + 1) = pre X j + stepDeg X s := by
  simp [pre, List.take_add_one, hs]

theorem pre_le (X : Graph n) (j : ℕ) : pre X j ≤ 8 * edgeCount X := by
  have h := sum_selectionSteps_degSum_le X
  have h2 := List.sum_take_add_sum_drop ((selectionSteps X).map (stepDeg X)) j
  rw [pre, List.map_take]
  exact le_trans (Nat.le_add_right _ _) (h2.trans_le h)

/-- The state of the loop: running after `j` restricted rounds, or finished with the outcome of
the selection phase; with the cost spent in the loop. -/
def Inv (v d : ℕ) (X : Graph n) (σ : HState) (k : ℕ) (ρ : HState) : Prop :=
  Fr 4 False v d σ ρ ∧
    ((∃ j c z, Running v d X j c z ρ ∧ k ≤ 707 * ((n + 1) * j) + 600 * pre X j) ∨
      (ρ.var (v + 12) = 0 ∧ Selected v d X ρ ∧
        k ≤ 707 * ((n + 1) * ℓ n) + 4800 * edgeCount X + 100 * (n + 1)))

/-- **The selection loop** from a running state with no restricted round done ends with the
outcome of the selection phase. -/
theorem loop_wp {R : Procs} (hrefine : RefineStageSpec R.refineStage)
    (htest : SizeTestSpec R.sizeTest) (hpick : PickCellsSpec R.pickCells)
    {X : Graph n} {es : List (Fin n × Fin n)} {σ ρ : HState} {c : Fin n → ℕ} {z : ℕ}
    (hes : IsEdgeList X es) (hW : Words w n) (hE : Env w M t a v d n (Incidence.vals es) σ)
    (hf : Fr 4 False v d σ ρ) (hR : Running v d X 0 c z ρ) :
    WP w (.loop (v + 12) (R.selectRound t a v d)) (fun k τ =>
      k ≤ 707 * ((n + 1) * ℓ n) + 4800 * edgeCount X + 100 * (n + 1) + 1 ∧
        Selected v d X τ ∧ Fr 4 False v d σ τ) ρ := by
  refine wp_loop (Inv v d X σ) (fun ρ => (n - ρ.var (v + 10)) + ρ.var (v + 12)) ?_ ?_
    ⟨hf, Or.inl ⟨0, c, z, hR, by simp [pre]⟩⟩
  · rintro k ρ ⟨hf, ⟨j, c, z, hR, hk⟩ | ⟨h12, -, -⟩⟩ h0
    swap
    · exact absurd h12 h0
    refine (selectRound_wp hrefine htest hpick hes hW hE hf hR).mono
      fun k' τ ⟨hf', h⟩ => ⟨⟨hf', ?_⟩, ?_⟩
    · rcases h with ⟨c', z', s, hR', hzz, hs, hk'⟩ | ⟨⟨h12, hS, -⟩, hk'⟩
      · refine Or.inl ⟨j + 1, c', z', hR', ?_⟩
        rw [pre_succ hs, show (n + 1) * (j + 1) = (n + 1) * j + (n + 1) by ring]
        omega
      · refine Or.inr ⟨h12, hS, ?_⟩
        have h1 := Nat.mul_le_mul_left (n + 1) (hR.jle.trans (length_selectionSteps_le X))
        have h2 := pre_le X j
        omega
    · rcases h with ⟨c', z', s, hR', hzz, hs, hk'⟩ | ⟨⟨h12, hS, h10⟩, hk'⟩
      · rw [hR'.scale, hR'.flag, hR.scale, hR.flag]
        have := hR'.zle
        omega
      · rw [h10, h12, hR.scale, hR.flag]
        omega
  · rintro k ρ ⟨hf, ⟨j, c, z, hR, hk⟩ | ⟨h12, hS, hk⟩⟩ h0
    · rw [hR.flag] at h0
      exact absurd h0 one_ne_zero
    · exact ⟨by omega, hS, hf⟩

/-- `ℓ n ≤ n + 2`. -/
theorem ℓ_le (n : ℕ) : ℓ n ≤ n + 2 := by
  have h1 : Nat.clog 2 (b n) ≤ b n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : b n ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  simp only [ℓ]
  omega

theorem ofFn_univ_one (n : ℕ) :
    List.ofFn (fun x : Fin n => if x ∈ (univ : Finset (Fin n)) then 1 else 0) =
      List.replicate n 1 := by
  simp [List.ofFn_const]

end SelectPhase

open SelectPhase in
/-- **The selection phase** computes the outcome of the selection loop in at most
`10000 (n ℓ + m + 1)` operations: two refinements by the whole vertex set, the start scale
`min(n, ℓ⁶)` and the loop. -/
theorem selectPhase_spec (R : Procs) (hrefine : RefineStageSpec R.refineStage)
    (htest : SizeTestSpec R.sizeTest) (hpick : PickCellsSpec R.pickCells) :
    SelectPhaseSpec R := by
  intro w M t a v d n X es σ hes hW hE
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hW' := hW
  obtain ⟨hW1, hW2, hW3⟩ := hW'
  have hm := length_vals_eq hes
  have hcap := hE.cap
  rw [hm] at hcap
  have hdeg : ∑ x ∈ (univ : Finset (Fin n)), deg X x = 2 * edgeCount X := sum_deg_eq X
  have hf₀ := Fr.refl 4 False v d σ
  -- fill the colouring with `0` and the marks with `1`
  rw [Procs.selectPhase, wp_seq]
  refine (fillArr_spec w t v d 0 n σ hE.rows.var_n hE.rows.var_one hs1
    (hE.len 0 (by omega) (by omega) (by omega)) (by omega)).mono
    fun k₁ σ₁ ⟨hk₁, hd₁, hi₁, he₁⟩ => ?_
  have hf₁ : Fr 4 False v d σ σ₁ := fr_call hE hf₀ he₁ hi₁
    (fun x hx => by simp only [win] at *; omega) (fun B hB => by rw [hB]; omega)
    (fun B hB _ => by
      rw [hB, hd₁, List.length_replicate]
      exact (hE.len 0 (by omega) (by omega) (by omega)).symm)
    (fun B hB h => by rw [hB] at h; omega)
  have hE₁ := hE.of_fr hf₁ le_rfl
  rw [wp_seq]
  refine (fillArr_spec w t v (d + 2) 1 n σ₁ hE₁.rows.var_n hE₁.rows.var_one hs1
    (hE₁.len 2 (by omega) (by omega) (by omega)) (by omega)).mono
    fun k₂ σ₂ ⟨hk₂, hd₂, hi₂, he₂⟩ => ?_
  have hf₂ : Fr 4 False v d σ σ₂ := fr_call hE hf₁ he₂ hi₂
    (fun x hx => by simp only [win] at *; omega) (fun B hB => by rw [hB]; omega)
    (fun B hB _ => by
      rw [hB, hd₂, List.length_replicate]
      exact (hE₁.len 2 (by omega) (by omega) (by omega)).symm)
    (fun B hB h => by rw [hB] at h; omega)
  have hE₂ := hE.of_fr hf₂ le_rfl
  have hcol₂ : σ₂.arr d = List.ofFn (fun _ : Fin n => 0) := by
    rw [he₂.arr d (by omega), hd₁, List.ofFn_const]
  have hmk₂ : σ₂.arr (d + 2) =
      List.ofFn (fun x : Fin n => if x ∈ (univ : Finset (Fin n)) then 1 else 0) := by
    rw [hd₂, ofFn_univ_one]
  -- the first full round
  have hcap₂ := hE₂.cap
  rw [hm] at hcap₂
  rw [wp_seq]
  refine (hrefine w t a v (d + 20) d (d + 2) (d + 1) n X es (fun _ => 0) univ σ₂ hes
    (fun x => x.pos) hE₂.rows hs1 hcol₂ hmk₂ (hE₂.len 1 (by omega) (by omega) (by omega)) ?_ ?_
    (by omega) ?_ (by omega) (by have := hes.length_eq; omega)).dead_nil.mono
    fun k₃ σ₃ ⟨⟨hk₃, ho₃, hi₃, he₃⟩, hd₃⟩ => ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega, not_false⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro i hi
    have := hE₂.scratch (20 + i) (by omega) (by omega)
    rwa [← Nat.add_assoc] at this
  have hr1 : refineBy X (fun _ => 0) univ = rounds X 1 := by
    rw [rounds_succ_eq_refineBy X 0, rounds_zero]
  rw [hr1] at ho₃
  have hf₃ : Fr 4 False v d σ σ₃ := fr_call hE hf₂ he₃ hi₃
    (fun x hx => by simp only [win] at *; omega)
    (fun B hB => by rcases hB with rfl | hB <;> omega)
    (fun B hB h => by
      rcases hB with rfl | hB
      · rw [ho₃, List.length_ofFn, hE₂.len 1 (by omega) (by omega) (by omega)]
      · omega)
    (fun B _ _ => hd₃ B)
  have hE₃ := hE.of_fr hf₃ le_rfl
  -- the second full round
  have hcap₃ := hE₃.cap
  rw [hm] at hcap₃
  have hmk₃ : σ₃.arr (d + 2) =
      List.ofFn (fun x : Fin n => if x ∈ (univ : Finset (Fin n)) then 1 else 0) :=
    (he₃.arr _ (by omega)).trans hmk₂
  rw [wp_seq]
  refine (hrefine w t a v (d + 20) (d + 1) (d + 2) d n X es (rounds X 1) univ σ₃ hes
    (fun x => by rw [hr1.symm]; exact refineBy_lt X _ univ x) hE₃.rows hs1 ho₃ hmk₃
    (hE₃.len 0 (by omega) (by omega) (by omega)) ?_ ?_ (by omega) ?_ (by omega)
    (by have := hes.length_eq; omega)).dead_nil.mono
    fun k₄ σ₄ ⟨⟨hk₄, ho₄, hi₄, he₄⟩, hd₄⟩ => ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega, not_false⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro i hi
    have := hE₃.scratch (20 + i) (by omega) (by omega)
    rwa [← Nat.add_assoc] at this
  rw [← rounds_succ_eq_refineBy] at ho₄
  have hf₄ : Fr 4 False v d σ σ₄ := fr_call hE hf₃ he₄ hi₄
    (fun x hx => by simp only [win] at *; omega)
    (fun B hB => by rcases hB with rfl | hB <;> omega)
    (fun B hB h => by
      rcases hB with hB | hB
      · have hl0 : (σ₃.arr d).length = n := hE₃.len 0 (by omega) (by omega) (by omega)
        rw [hB, ho₄, List.length_ofFn, hl0]
      · omega)
    (fun B _ _ => hd₄ B)
  have hE₄ := hE.of_fr hf₄ le_rfl
  -- the start scale `min(n, ℓ⁶)`
  have hl := two_le_ℓ n
  have hvl : σ₄.var (v + 1) = ℓ n := hE₄.vl
  have e6 : ℓ n ^ 6 = ℓ n * ℓ n * ℓ n * (ℓ n * ℓ n * ℓ n) := by ring
  have h23 : ℓ n * ℓ n ≤ ℓ n * ℓ n * ℓ n := Nat.le_mul_of_pos_right _ (by omega)
  have h36 : ℓ n * ℓ n * ℓ n ≤ ℓ n * ℓ n * ℓ n * (ℓ n * ℓ n * ℓ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hw1 : 1 < 2 ^ w := lt_of_le_of_lt (by norm_num) hW1
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hvl]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, ↓reduceIte, show v + 1 ≠ v + 13 by omega, hvl]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, ↓reduceIte]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine minStmt_wp (A := n) (B := ℓ n * ℓ n * ℓ n * (ℓ n * ℓ n * ℓ n)) (by omega) (by omega)
    (by omega) (by simp [show t ≠ v + 13 by omega, hE₄.rows.var_n]) (by simp)
    (by simp only [HState.setVar_apply]; split_ifs <;> first | omega | exact hE₄.rows.var_one)
    (by omega) (by omega) ?_
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨hw1, ?_⟩
  have hr2 : rounds X 2 = refineBy X (rounds X 1) univ := rounds_succ_eq_refineBy X 1
  refine (loop_wp (c := rounds X 2) (z := startScale n) hrefine htest hpick hes hW hE ?_
    ⟨by simp, by simp, ?_, min_le_left _ _,
    by simp [ho₄], fun x => by rw [hr2]; exact refineBy_lt X _ univ x,
    by rw [hr2]; exact refineBy_refines X _ univ, Nat.zero_le _, ?_⟩).mono
    fun k τ ⟨hk, hS, hf⟩ => ⟨?_, hS, hf⟩
  · iterate 7 refine fr_setVar ?_ (by omega) (by omega) _
    exact hf₄
  · simp [startScale, e6]
  · simp [selection, selectionSteps, selectRun]
  · have hnl : (n + 1) * ℓ n = n * ℓ n + ℓ n := by ring
    have hLn := ℓ_le n
    have h2n : n * 2 ≤ n * ℓ n := Nat.mul_le_mul_left n hl
    have hme := hes.length_eq
    rw [hnl] at hk
    omega

end GraphLinear.Dense
