import GraphLinear.Dense.CompScan

/-!
# The table of the histogram of the components on the word RAM

`histProg v d` writes into the array `d + 8` (`n + 1` cells) the table of the multiset of the
lengths of a family `ls` of `k` lists (`k` in the variable `v + 9`) given by its offsets in the
array `d + 13`: it clears the `n + 1` cells, then adds one at the length
`offs ls (i + 1) - offs ls i` of every list `i` (`histProg_wp`, at most `4 n + 10 k + 10`
operations). For the components of the remaining vertices this is the table of the order
histogram `Residual.histogram` (`histogram_eq`).
-/

namespace GraphLinear.Dense.Comp

open Finset Structured Routines Machine

variable {w : ℕ}

/-- Count the list `i` (in `v + 42`) at its length. -/
def histBody (v d : ℕ) : Stmt :=
  .seq (.load (v + 43) (d + 13) (v + 42)) <| .seq (.alu .add (v + 44) (v + 42) (v + 21)) <|
  .seq (.load (v + 44) (d + 13) (v + 44)) <| .seq (.alu .sub (v + 44) (v + 44) (v + 43)) <|
  .seq (.load (v + 43) (d + 8) (v + 44)) <| .seq (.alu .add (v + 43) (v + 43) (v + 21)) <|
  .store (d + 8) (v + 44) (v + 43)

/-- Clear the `n + 1` cells of `d + 8` (`n + 1` in `v + 3`), then count the `k` lists. -/
def histProg (v d : ℕ) : Stmt :=
  .seq (forLoop (v + 42) (v + 3) (v + 45) (v + 21) (.store (d + 8) (v + 42) (v + 20))) <|
  forLoop (v + 42) (v + 9) (v + 45) (v + 21) (histBody v d)

theorem count_take_succ {ls : List (List ℕ)} {k : ℕ} (hk : k < ls.length) (i : ℕ) :
    ((ls.take (k + 1)).map List.length).count i =
      ((ls.take k).map List.length).count i + if ls[k].length = i then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.count_append]
  simp [List.count_singleton]

theorem count_le_length {ls : List (List ℕ)} {k i : ℕ} :
    ((ls.take k).map List.length).count i ≤ ls.length :=
  (List.count_le_length).trans (by simp)

/-- **The table of the histogram.** -/
theorem histProg_wp {v d n k : ℕ} {ls : List (List ℕ)} {σ : HState} (hk : ls.length = k)
    (hfl : ls.flatten.length ≤ n) (hkn : k ≤ n)
    (h0 : σ.var (v + 20) = 0) (h1 : σ.var (v + 21) = 1) (h3 : σ.var (v + 3) = n + 1)
    (h9 : σ.var (v + 9) = k) (h8 : (σ.arr (d + 8)).length = n + 1)
    (h13 : (σ.arr (d + 13)).take (k + 1) = tab (k + 1) (offs ls))
    (h13l : k + 1 ≤ (σ.arr (d + 13)).length) (hw : 2 * n + 2 < 2 ^ w) :
    WP w (histProg v d) (fun c τ => c ≤ 4 * n + 10 * k + 10 ∧
      τ.arr (d + 8) = tab (n + 1) (fun i => (ls.map List.length).count i) ∧
      Frame (histProg v d) σ τ) σ := by
  refine ((?_ : WP w (histProg v d) (fun c τ => c ≤ 4 * n + 10 * k + 10 ∧
    τ.arr (d + 8) = tab (n + 1) (fun i => (ls.map List.length).count i)) σ).frame').mono
    fun c τ ⟨⟨h₁, h₂⟩, hf⟩ => ⟨h₁, h₂, hf⟩
  have hoffs : ∀ i, i ≤ k → (σ.arr (d + 13))[i]?.getD 0 = offs ls i := fun i hi => by
    have : (σ.arr (d + 13))[i]? = (tab (k + 1) (offs ls))[i]? := by
      rw [← h13, List.getElem?_take_of_lt (by omega)]
    rw [this, getD_tab _ (by omega)]
  have hoffs_le : ∀ i, offs ls i ≤ n := fun i => by
    have : offs ls i ≤ ls.flatten.length := by
      rw [offs, List.length_flatten]
      exact (List.take_sublist i _).sum_le_sum fun _ _ => Nat.zero_le _
    omega
  have hlen : ∀ j (hj : j < ls.length), offs ls (j + 1) - offs ls j = ls[j].length := by
    intro j hj
    rw [offs_succ (ls := ls) hj, len, List.getD_eq_getElem _ _ hj]
    omega
  rw [histProg, wp_seq]
  refine forLoop_wp_const (n + 1) (fun j ρ => ρ.arr (d + 8) =
      tab (n + 1) (fun i => if i < j then 0 else (σ.arr (d + 8))[i]?.getD 0) ∧
      ρ.var (v + 20) = 0 ∧ ρ.var (v + 9) = k ∧ ρ.arr (d + 13) = σ.arr (d + 13)) 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [Stmt.Assigns])
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) h3 h1 (by omega)
    (fun j ρ z ⟨e1, e2, e3, e4⟩ => ⟨by simpa using e1, by simp; omega, by simp; omega,
      by simpa using e4⟩)
    (fun j ρ z ⟨e1, e2, e3, e4⟩ => ⟨by simpa using e1, by simp; omega, by simp; omega,
      by simpa using e4⟩)
    ⟨by simpa using eq_tab h8, h0, h9, rfl⟩ (fun j ρ hj ⟨e1, e2, e3, e4⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨e1, e2, e3, e4⟩ _ _ _ hone => ?_)
  · rw [wp_store]
    refine ⟨by rw [hi, e1, length_tab]; exact hj, by omega, ?_, e2, e3, by simp [e4]⟩
    simp only [HState.setArr_arr, ↓reduceIte, e1, hi, e2, set_tab]
    refine tab_congr fun i _ => ?_
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega
  · have e8 : ρ.arr (d + 8) = tab (n + 1) (fun _ => 0) := by
      rw [e1]; exact tab_congr fun i hi => by simp [hi]
    refine forLoop_wp_const k (fun j ρ' => ρ'.arr (d + 8) =
        tab (n + 1) (fun i => ((ls.take j).map List.length).count i) ∧
        ρ'.arr (d + 13) = σ.arr (d + 13)) 7
      (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [histBody, Stmt.Assigns])
      (by simp [histBody, Stmt.Assigns]) (by simp [histBody, Stmt.Assigns]) e3 hone (by omega)
      (fun j ρ' z ⟨f1, f2⟩ => ⟨by simpa using f1, by simpa using f2⟩)
      (fun j ρ' z ⟨f1, f2⟩ => ⟨by simpa using f1, by simpa using f2⟩) ⟨by rw [e8]; simp, e4⟩
      (fun j ρ' hj ⟨f1, f2⟩ hi' _ hone' => ?_)
      (fun c' ρ' hc' ⟨f1, f2⟩ _ _ _ _ => ⟨by omega, by rw [f1, ← hk, List.take_length]⟩)
    have hj' : j < ls.length := by omega
    rw [histBody]
    wp_simp [hi', hone', f2, hoffs j (by omega), hoffs (j + 1) (by omega), hlen j hj']
    have hlj : ls[j].length ≤ n := by
      have := hlen j hj'; have := hoffs_le (j + 1); omega
    have hc := count_le_length (ls := ls) (k := j) (i := ls[j].length)
    rw [f1, getD_tab _ (by omega), length_tab, set_tab]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, le_rfl,
      tab_congr fun i _ => ?_⟩
    rw [Function.update_apply, count_take_succ hj']
    split_ifs with h₁ h₂ h₂
    · subst h₁; rfl
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rfl

end GraphLinear.Dense.Comp
