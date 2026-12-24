import GraphLinear.Dense.Glue
import GraphLinear.Refine.Cost

/-!
# One round of the selection loop on the word RAM

`selectRound_wp`: from a running state of the selection loop (the colouring `c` in the array
`d`, the scale `z` in the variable `v + 10`, and `selectFrom X c z` equal to the outcome of the
selection phase with the restricted rounds from the `j`-th on), one round of `selectRound`
either performs the restricted round `j` (refinement def::select) and reaches the running state
`j + 1` at a larger scale, in at most `707 (n + 1) + 600 ∑_{x ∈ A_j} deg x` operations, or ends
the loop with the outcome of the selection phase, in at most `100 (n + 1)` operations. The
round changes only the variables `v + 4, …, v + 199` and the arrays of the block other than the
sizes, and keeps the lengths of all arrays.
-/

namespace GraphLinear.Dense.SelectRound

open Finset Scales Input Structured Refine Pilot Routines Machine
open scoped Classical

variable {n w M t a v d : ℕ}

/-- A call inside the block keeps the frame of a stage: its variables lie in `v + 4, …`, its
arrays in the block other than the sizes, the arrays below `d + 20` keep their lengths and the
scratch arrays, dead and empty before the call, are empty after it. -/
theorem fr_call {es : List (ℕ × ℕ)} {σ ρ τ : HState} {V As : ℕ → Prop}
    (hE : Env w M t a v d n es σ) (hf : Fr 4 False v d σ ρ) (he : Ext V As [] 0 ρ τ)
    (hi : τ.inp = ρ.inp) (hV : ∀ x, V x → win v 4 200 x)
    (hA : ∀ B, As B → d ≤ B ∧ B < d + 100 ∧ B ≠ d + 7)
    (hlen : ∀ B, As B → B < d + 20 → (τ.arr B).length = (ρ.arr B).length)
    (hdead : ∀ B, As B → d + 20 ≤ B → B ∉ ρ.live → ρ.arr B = [] → τ.arr B = []) :
    Fr 4 False v d σ τ := by
  have hEρ := hE.of_fr hf le_rfl
  refine hf.trans (Fr.of_ext he hV (fun B hB => ⟨(hA B hB).1, (hA B hB).2.1,
    Or.inr (hA B hB).2.2⟩) hi fun B => ?_)
  by_cases hB : As B
  · by_cases h20 : B < d + 20
    · exact hlen B hB h20
    · obtain ⟨i, rfl⟩ : ∃ i, B = d + i := ⟨B - d, by have := (hA B hB).1; omega⟩
      have h1 := hEρ.scratch i (by omega) (by have := (hA _ hB).2.1; omega)
      have h2 := hEρ.dead i (by omega) (by have := (hA _ hB).2.1; omega)
      rw [hdead _ hB (by omega) h1 h2, h2]
  · rw [he.arr B hB]

/-- An assignment of a variable of the window keeps the frame of a stage. -/
theorem fr_setVar {σ ρ : HState} (hf : Fr 4 False v d σ ρ) {i : ℕ} (hi : 4 ≤ i)
    (hi' : i < 200) (y : ℕ) : Fr 4 False v d σ (ρ.setVar (v + i) y) :=
  hf.setVar hi hi' y

/-- `x := min A B` by `minStmt`, in exactly three operations. -/
theorem minStmt_wp {x a b f one A B : ℕ} {Q : ℕ → HState → Prop} {ρ : HState}
    (hfa : f ≠ a) (hfb : f ≠ b) (hfo : f ≠ one) (ha : ρ.var a = A) (hb : ρ.var b = B)
    (h1 : ρ.var one = 1) (hA : A < 2 ^ w) (hB : B < 2 ^ w)
    (hQ : Q 3 ((ρ.setVar f (if A < B then 1 else 0)).setVar x (min A B))) :
    WP w (minStmt x a b f one) Q ρ := by
  have hw := Nat.two_pow_pos w
  rw [minStmt, wp_seq, wp_alu]
  simp only [AluOp.eval, ha, hb]
  refine ⟨by split_ifs <;> omega, ?_⟩
  by_cases hAB : A < B
  · simp only [hAB, ↓reduceIte] at hQ ⊢
    rw [wp_ite]
    simp only [HState.setVar_apply, ↓reduceIte, one_ne_zero, wp_alu, AluOp.eval, Ne.symm hfa,
      Ne.symm hfo, ha, h1, Nat.mul_one]
    exact ⟨hA, by rwa [min_eq_left hAB.le] at hQ⟩
  · simp only [hAB, ↓reduceIte] at hQ ⊢
    rw [wp_ite]
    simp only [HState.setVar_apply, ↓reduceIte, wp_alu, AluOp.eval, Ne.symm hfb,
      Ne.symm hfo, hb, h1, Nat.mul_one]
    exact ⟨hB, by rwa [min_eq_right (not_lt.1 hAB)] at hQ⟩

/-- The degree sum of the selected set of a restricted round. -/
noncomputable def stepDeg (X : Graph n) (s : ℕ × (Fin n → ℕ) × Finset (Fin n)) : ℕ :=
  ∑ x ∈ s.2.2, deg X x

/-- A running state of the selection loop after `j` restricted rounds: the loop flag is set and
the success flag is not, the colouring `c` (below `n`, refining one full round) is in the array
`d`, the scale `z ≤ n` in the variable `v + 10`, and the loop from `c` at `z` has the outcome of
the selection phase and performs its restricted rounds from the `j`-th on. -/
structure Running (v d : ℕ) (X : Graph n) (j : ℕ) (c : Fin n → ℕ) (z : ℕ) (ρ : HState) :
    Prop where
  flag : ρ.var (v + 12) = 1
  sel : ρ.var (v + 4) = 0
  scale : ρ.var (v + 10) = z
  zle : z ≤ n
  col : ρ.arr d = List.ofFn c
  lt : ∀ x, c x < n
  ref : Refines c (rounds X 1)
  jle : j ≤ (selectionSteps X).length
  eq : selectFrom X c z = (selection X, (selectionSteps X).drop j)

/-- The number of the edges of the incidence lists. -/
theorem length_vals_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) :
    (Incidence.vals es).length = edgeCount X := by
  rw [← hes.length_eq]
  simp [Incidence.vals]

/-- The degree sum of a set is at most `2 m`. -/
theorem sum_deg_le (X : Graph n) (A : Finset (Fin n)) : ∑ x ∈ A, deg X x ≤ 2 * edgeCount X :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ A)).trans_eq (sum_deg_eq X)

/-- An exit of the loop: the loop flag is cleared, the outcome of the selection phase is
stored and the scale is kept. -/
def Exit (v d : ℕ) (X : Graph n) (z : ℕ) (τ : HState) : Prop :=
  τ.var (v + 12) = 0 ∧ Selected v d X τ ∧ τ.var (v + 10) = z

/-- **One round of the selection loop**: the restricted round `j` to a running state at a
larger scale, or an exit with the outcome of the selection phase. -/
theorem selectRound_wp {R : Procs} (hrefine : RefineStageSpec R.refineStage)
    (htest : SizeTestSpec R.sizeTest) (hpick : PickCellsSpec R.pickCells)
    {X : Graph n} {es : List (Fin n × Fin n)} {σ ρ : HState} {j z : ℕ} {c : Fin n → ℕ}
    (hes : IsEdgeList X es) (hW : Words w n) (hE : Env w M t a v d n (Incidence.vals es) σ)
    (hf : Fr 4 False v d σ ρ) (hR : Running v d X j c z ρ) :
    WP w (R.selectRound t a v d) (fun k τ => Fr 4 False v d σ τ ∧
      ((∃ c' z' s, Running v d X (j + 1) c' z' τ ∧ z < z' ∧ (selectionSteps X)[j]? = some s ∧
          k + 1 ≤ 707 * (n + 1) + 600 * stepDeg X s) ∨
        (Exit v d X z τ ∧ k + 1 ≤ 100 * (n + 1)))) ρ := by
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hW' := hW
  obtain ⟨hW1, hW2, hW3⟩ := hW'
  have hm := length_vals_eq hes
  have hEρ := hE.of_fr hf le_rfl
  have hcap := hEρ.cap
  rw [hm] at hcap
  have hzz : z * z < 2 ^ w := by
    have := Nat.mul_le_mul hR.zle hR.zle
    have := Nat.mul_le_mul (Nat.le_add_right n 2) (Nat.le_add_right n 2)
    omega
  rw [Procs.selectRound, wp_seq]
  refine (htest w t v (d + 20) d (v + 10) (v + 11) n z c ρ hR.lt hEρ.rows.var_n
    hEρ.rows.var_one hs1 hR.col hR.scale hR.zle (Or.inl (by omega)) (Or.inl (by omega))
    (by omega) (hEρ.scratch 20 (by omega) (by omega)) (by omega) hW).dead_nil.mono
    fun k₁ ρ₁ ⟨⟨hk₁, hx₁, hi₁, he₁⟩, hd₁⟩ => ?_
  have hf₁ : Fr 4 False v d σ ρ₁ := fr_call hE hf he₁ hi₁
    (fun x hx => by rcases hx with rfl | hx <;> simp only [win] at * <;> omega)
    (fun B hB => by subst hB; omega) (fun B hB h => by subst hB; omega)
    (fun B _ _ => hd₁ B)
  have hcol₁ : ρ₁.arr d = List.ofFn c := (he₁.arr d (by omega)).trans hR.col
  have hz₁ : ρ₁.var (v + 10) = z := (he₁.var _ (by simp only [win]; omega)).trans hR.scale
  have hsel₁ : ρ₁.var (v + 4) = 0 := (he₁.var _ (by simp only [win]; omega)).trans hR.sel
  have hfl₁ : ρ₁.var (v + 12) = 1 := (he₁.var _ (by simp only [win]; omega)).trans hR.flag
  have hEρ₁ := hE.of_fr hf₁ le_rfl
  rw [wp_ite]
  by_cases hT : SizeTest c z
  swap
  · -- the size test fails
    simp only [hx₁, hT, ↓reduceIte, wp_const]
    have hsel : selection X = none := by
      have := hR.eq
      rw [selectFrom_of_not_sizeTest hT] at this
      exact (Prod.ext_iff.1 this).1.symm
    refine ⟨Nat.two_pow_pos w, fr_setVar hf₁ (by omega) (by omega) 0, Or.inr ⟨⟨by simp,
      ⟨by simp [hsel₁, hsel], fun c' h => by rw [hsel] at h; cases h⟩, by simp [hz₁]⟩,
      by omega⟩⟩
  have hw1 : 1 < 2 ^ w := lt_of_le_of_lt (by norm_num) hW1
  simp only [hx₁, hT, ↓reduceIte, one_ne_zero, wp_seq, wp_alu]
  simp only [AluOp.eval, hz₁, hEρ₁.rows.var_n]
  refine ⟨by split_ifs <;> omega, ?_⟩
  rw [wp_ite]
  simp only [HState.setVar_apply, ↓reduceIte]
  by_cases hzn : z < n
  swap
  · -- success at the scale `n`
    simp only [hzn, ↓reduceIte, wp_seq, wp_const]
    have hsel : selection X = some c := by
      have := hR.eq
      rw [selectFrom_of_le hT (not_lt.1 hzn)] at this
      exact (Prod.ext_iff.1 this).1.symm
    refine ⟨by omega, by omega, fr_setVar (fr_setVar (fr_setVar hf₁ (by omega) (by omega) _)
      (by omega) (by omega) _) (by omega) (by omega) _, Or.inr ⟨⟨by simp, ⟨by simp [hsel],
      fun c' h => ?_⟩, by simp [hz₁]⟩, by omega⟩⟩
    rw [hsel] at h
    cases h
    simpa using hcol₁
  have h41 := hEρ₁.rows.var_one
  by_cases hz1 : 1 < z
  swap
  · wp_simp [hzn, hz1, hz₁, h41, show t + 4 ≠ v + 13 by omega]
    have hsel : selection X = none := by
      have := hR.eq
      rw [selectFrom_of_le_one hT (by omega) (by omega)] at this
      exact (Prod.ext_iff.1 this).1.symm
    refine ⟨fr_setVar (fr_setVar (fr_setVar hf₁ (by omega) (by omega) _)
      (by omega) (by omega) _) (by omega) (by omega) _, Or.inr ⟨⟨by simp, ⟨by simp [hsel₁, hsel],
      fun c' h => by rw [hsel] at h; cases h⟩, by simp [hz₁]⟩, by omega⟩⟩
  wp_simp [hzn, hz1, hz₁, h41, show t + 4 ≠ v + 13 by omega]
  refine ⟨hw1, ?_⟩
  set ρ₂ := (ρ₁.setVar (v + 13) 1).setVar (v + 13) 1 with hρ₂
  have hf₂ : Fr 4 False v d σ ρ₂ :=
    fr_setVar (fr_setVar hf₁ (by omega) (by omega) _) (by omega) (by omega) _
  have hEρ₂ := hE.of_fr hf₂ le_rfl
  have hcol₂ : ρ₂.arr d = List.ofFn c := by simp [hρ₂, hcol₁]
  have hz₂ : ρ₂.var (v + 10) = z := by simp [hρ₂, hz₁]
  refine (hpick w t a v (d + 20) d (v + 10) (d + 2) (v + 11) n z X es c ρ₂ hes hR.lt hR.ref
    hEρ₂.rows hs1 hEρ₂.vl hcol₂ hz₂ hR.zle (hEρ₂.len 2 (by omega) (by omega) (by omega))
    (by omega) (Or.inl (by omega)) (Or.inl (by omega)) ?_ ?_ ?_ hW).dead_nil.mono
    fun k₂ ρ₃ ⟨⟨hk₂, hx₃, hmk₃, hlen₃, hi₃, he₃⟩, hd₃⟩ => ?_
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> omega
  · intro i hi
    have := hEρ₂.scratch (20 + i) (by omega) (by omega)
    rwa [← Nat.add_assoc] at this
  · have := hEρ₂.cap
    rw [hm] at this
    omega
  have hf₃ : Fr 4 False v d σ ρ₃ := fr_call hE hf₂ he₃ hi₃
    (fun x hx => by rcases hx with rfl | hx <;> simp only [win] at * <;> omega)
    (fun B hB => by rcases hB with rfl | hB <;> omega)
    (fun B hB h => by
      rcases hB with rfl | hB
      · rw [hlen₃, hEρ₂.len 2 (by omega) (by omega) (by omega)]
      · omega)
    (fun B _ _ => hd₃ B)
  have hEρ₃ := hE.of_fr hf₃ le_rfl
  have hcol₃ : ρ₃.arr d = List.ofFn c := (he₃.arr d (by omega)).trans hcol₂
  have hk3 : ∀ i, i < 20 → i ≠ 11 → ρ₃.var (v + i) = ρ₂.var (v + i) := fun i h1 h2 =>
    he₃.var _ (by simp only [win]; omega)
  have hsel : ∀ A, selectCells X c z = some A → selection X = (selectFrom X
      (refineBy X c A) (min n (z ^ 2))).1 ∧ (selectionSteps X).drop (j + 1) =
      (selectFrom X (refineBy X c A) (min n (z ^ 2))).2 ∧
      (selectionSteps X)[j]? = some (z, c, A) := fun A hA => by
    have heq := hR.eq
    rw [selectFrom_of_selectCells_some hT (by omega) (by omega) hA] at heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
    simp only at h1 h2
    refine ⟨h1.symm, ?_, ?_⟩
    · rw [← List.tail_drop, ← h2]
      rfl
    · rw [← List.head?_drop, ← h2]
      rfl
  cases hsc : selectCells X c z with
  | none =>
    have hsel' : selection X = none := by
      have := hR.eq
      rw [selectFrom_of_selectCells_none hT (by omega) (by omega) hsc] at this
      exact (Prod.ext_iff.1 this).1.symm
    simp only [hx₃, hsc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fr_setVar hf₃ (by omega) (by omega) _, Or.inr ⟨⟨by simp, ⟨?_,
      fun c' h => by rw [hsel'] at h; cases h⟩, ?_⟩, by omega⟩⟩
    · simp only [HState.setVar_apply, show v + 4 ≠ v + 12 by omega, ↓reduceIte]
      rw [hk3 4 (by omega) (by omega)]
      simp [hρ₂, hsel₁, hsel']
    · simp only [HState.setVar_apply, show v + 10 ≠ v + 12 by omega, ↓reduceIte]
      rw [hk3 10 (by omega) (by omega), hz₂]
  | some A =>
    obtain ⟨hs₁, hs₂, hs₃⟩ := hsel A hsc
    simp only [hx₃, hsc, Option.isSome_some, ↓reduceIte, one_ne_zero]
    have hcap₃ := hEρ₃.cap
    rw [hm] at hcap₃
    have hdeg := sum_deg_le X A
    refine (hrefine w t a v (d + 20) d (d + 2) (d + 1) n X es c A ρ₃ hes hR.lt hEρ₃.rows hs1
      hcol₃ (hmk₃ A hsc) (hEρ₃.len 1 (by omega) (by omega) (by omega)) ?_ ?_ (by omega) ?_
      (by omega) (by have := hes.length_eq; omega)).dead_nil.mono
      fun k₃ ρ₄ ⟨⟨hk₃, ho₄, hi₄, he₄⟩, hd₄⟩ => ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega, not_false⟩
    · intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl <;> omega
    · intro i hi
      have := hEρ₃.scratch (20 + i) (by omega) (by omega)
      rwa [← Nat.add_assoc] at this
    have hf₄ : Fr 4 False v d σ ρ₄ := fr_call hE hf₃ he₄ hi₄
      (fun x hx => by simp only [win] at *; omega)
      (fun B hB => by rcases hB with rfl | hB <;> omega)
      (fun B hB h => by
        rcases hB with rfl | hB
        · rw [ho₄, List.length_ofFn, hEρ₃.len 1 (by omega) (by omega) (by omega)]
        · omega)
      (fun B _ _ => hd₄ B)
    have hEρ₄ := hE.of_fr hf₄ le_rfl
    refine (copyArr_spec w t v (d + 1) d n ρ₄ hEρ₄.rows.var_n hEρ₄.rows.var_one hs1
      (hEρ₄.len 1 (by omega) (by omega) (by omega)) (hEρ₄.len 0 (by omega) (by omega) (by omega))
      (by omega) (by omega)).mono fun k₄ ρ₅ ⟨hk₄, hc₅, hi₅, he₅⟩ => ?_
    have hf₅ : Fr 4 False v d σ ρ₅ := fr_call hE hf₄ he₅ hi₅
      (fun x hx => by simp only [win] at *; omega)
      (fun B hB => by subst hB; omega)
      (fun B hB h => by
        have hl0 : (ρ₄.arr d).length = n := hEρ₄.len 0 (by omega) (by omega) (by omega)
        rw [hB, hc₅, hEρ₄.len 1 (by omega) (by omega) (by omega), hl0])
      (fun B hB h => by subst hB; omega)
    have hEρ₅ := hE.of_fr hf₅ le_rfl
    have hk5 : ∀ i, i < 20 → i ≠ 11 → ρ₅.var (v + i) = ρ₂.var (v + i) := fun i h1 h2 =>
      (he₅.var _ (by simp only [win]; omega)).trans ((he₄.var _ (by simp only [win]; omega)).trans
        (hk3 i h1 h2))
    have hz₅ : ρ₅.var (v + 10) = z := (hk5 10 (by omega) (by omega)).trans hz₂
    rw [hz₅]
    refine ⟨hzz, ?_⟩
    refine minStmt_wp (A := n) (B := z * z) (by omega) (by omega) (by omega)
      (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact hEρ₅.rows.var_n)
      (by simp)
      (by rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact hEρ₅.rows.var_one)
      (by omega) hzz ?_
    refine ⟨fr_setVar (fr_setVar (fr_setVar hf₅ (by omega) (by omega) _) (by omega) (by omega) _)
      (by omega) (by omega) _, Or.inl ⟨refineBy X c A, min n (z ^ 2), (z, c, A),
      ⟨?_, ?_, ?_, min_le_left _ _, ?_, refineBy_lt X c A, (refineBy_refines X c A).trans hR.ref,
        (List.getElem?_eq_some_iff.1 hs₃).1, Prod.ext hs₁.symm hs₂.symm⟩, ?_, hs₃, ?_⟩⟩
    · simp only [HState.setVar_apply, show v + 12 ≠ v + 10 by omega,
        show v + 12 ≠ v + 14 by omega, show v + 12 ≠ v + 13 by omega, ↓reduceIte]
      rw [hk5 12 (by omega) (by omega)]
      simp [hρ₂, hfl₁]
    · simp only [HState.setVar_apply, show v + 4 ≠ v + 10 by omega,
        show v + 4 ≠ v + 14 by omega, show v + 4 ≠ v + 13 by omega, ↓reduceIte]
      rw [hk5 4 (by omega) (by omega)]
      simp [hρ₂, hsel₁]
    · simp [sq]
    · simp [hc₅, ho₄]
    · have : z * 2 ≤ z * z := Nat.mul_le_mul_left z hz1
      rw [sq]
      exact lt_min hzn (by omega)
    · show _ ≤ 707 * (n + 1) + 600 * ∑ x ∈ A, deg X x
      omega

end GraphLinear.Dense.SelectRound
