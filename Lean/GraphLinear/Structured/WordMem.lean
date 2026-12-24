import GraphLinear.Structured.Logic

/-!
# Runs keep memories of words

A run of a structured program from a memory of words (`WordMem`: every variable and every
array cell holds a value below `2 ^ w`) ends in a memory of words (`Exec.wordMem`): constants,
results of operations, input words and tape bits are words, a load copies a cell and a least
rotation start is below the length of a live array, which is at most the number of used cells.

Consequently a contract can only ask a run for values that are words: this is why the contract
of one propagation step has the hypothesis `k < b n`, which makes its step counter `k + 1` a
word.
-/

namespace GraphLinear.Structured

variable {w : ℕ}

/-- Every variable and every array cell holds a word of `w` bits. -/
def WordMem (w : ℕ) (σ : HState) : Prop :=
  (∀ x, σ.var x < 2 ^ w) ∧ ∀ A, ∀ y ∈ σ.arr A, y < 2 ^ w

/-- Setting a variable to a word keeps a memory of words. -/
theorem WordMem.setVar {σ : HState} (h : WordMem w σ) (x : ℕ) {v : ℕ} (hv : v < 2 ^ w) :
    WordMem w (σ.setVar x v) := by
  refine ⟨fun y => ?_, h.2⟩
  simp only [HState.setVar_apply]
  split_ifs
  · exact hv
  · exact h.1 y

/-- A live array has at most as many cells as are used. -/
theorem WordMem.length_le_used {σ : HState} {A : ℕ} (hA : A ∈ σ.live) :
    (σ.arr A).length ≤ σ.used :=
  List.le_sum_of_mem (List.mem_map_of_mem hA)

/-- **A run from a memory of words ends in a memory of words.** -/
theorem Exec.wordMem {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    (hσ : WordMem w σ) : WordMem w σ' := by
  induction h with
  | skip => exact hσ
  | const x k σ hk => exact hσ.setVar x hk
  | alu o x a b σ h => exact hσ.setVar x h
  | load x A i σ h => exact hσ.setVar x (hσ.2 A _ (List.getElem_mem _))
  | store A i y σ h =>
    refine ⟨hσ.1, fun B z hz => ?_⟩
    simp only [Function.update_apply] at hz
    split_ifs at hz with e
    · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact hσ.2 A z hz
      · exact hσ.1 y
    · exact hσ.2 B z hz
  | push A y σ hA h =>
    refine ⟨hσ.1, fun B z hz => ?_⟩
    simp only [Function.update_apply] at hz
    split_ifs at hz with e
    · rcases List.mem_append.1 hz with hz | hz
      · exact hσ.2 A z hz
      · rw [List.mem_singleton.1 hz]
        exact hσ.1 y
    · exact hσ.2 B z hz
  | read x σ hi h => exact hσ.setVar x h
  | write => exact hσ
  | tread x σ h => exact hσ.setVar x h
  | twrite => exact hσ
  | tmove => exact hσ
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hσ)
  | iteT _ _ ih => exact ih hσ
  | iteF _ _ ih => exact ih hσ
  | loopT _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hσ)
  | loopF => exact hσ
  | @scope A e s σ σ' k hA _ _ ih =>
    have h₁ : WordMem w (σ.alloc A (σ.var e)) := by
      refine ⟨hσ.1, fun B z hz => ?_⟩
      simp only [HState.alloc_arr] at hz
      split_ifs at hz
      · rw [List.eq_of_mem_replicate hz]
        exact Nat.two_pow_pos w
      · exact hσ.2 B z hz
    have h₂ := ih h₁
    refine ⟨h₂.1, fun B z hz => ?_⟩
    simp only [HState.free_arr] at hz
    split_ifs at hz
    · simp at hz
    · exact h₂.2 B z hz
  | tapeCall => exact hσ
  | @rotCall cS S x A v σ hS hA hne hcap hv =>
    have hl := WordMem.length_le_used (σ := σ) (List.mem_of_mem_head? hA)
    exact hσ.setVar x (by have := hv.1; omega)

end GraphLinear.Structured
