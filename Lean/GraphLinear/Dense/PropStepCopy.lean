import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Runs

/-!
# One propagation step on the word RAM: copies and the family of the positions

Three loops over arrays:

* `cpLoop`: copy the first `N` cells of an array `A` into an array `B` (`cpLoop_wp`, at most
  `5 N + 3` operations);
* `ePass`: read an array through a list of indices, `E[p] := P[O[p]]` for `p < L`
  (`ePass_wp`, at most `6 L + 3` operations): the concatenation of the lists of a family from
  the sorted indices of its entries;
* `offPass`: shift a table of block ends by one cell, `OFF[q + 1] := C[q]` for `q < N`
  (`offPass_wp`, at most `6 N + 3` operations): the offsets of the lists of a family.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Routines

variable {w : ℕ}

/-! ### Copying a prefix -/

/-- Copy the first `N` cells (`N` in the variable `lim`) of the array `A` into the array `B`. -/
def cpLoop (t i f tmp lim A B : ℕ) : Stmt :=
  forLoop i lim f (t + 4) (.seq (.load tmp A i) (.store B i tmp))

theorem cpLoop_core {t i f tmp lim A B N : ℕ} {σ : HState} (hil : i ≠ lim) (hif : i ≠ f)
    (hio : i ≠ t + 4) (hfl : f ≠ lim) (hfo : f ≠ t + 4) (hti : tmp ≠ i) (htl : tmp ≠ lim)
    (hto : tmp ≠ t + 4) (hAB : A ≠ B) (hN : σ.var lim = N) (h1 : σ.var (t + 4) = 1)
    (hA : N ≤ (σ.arr A).length) (hB : N ≤ (σ.arr B).length) (hw : N + 1 < 2 ^ w) :
    WP w (cpLoop t i f tmp lim A B) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr B = tab (σ.arr B).length (fun q =>
        if q < N then (σ.arr A)[q]?.getD 0 else (σ.arr B)[q]?.getD 0)) σ := by
  refine forLoop_wp_const N (fun k ρ => ρ.arr A = σ.arr A ∧
      ρ.arr B = tab (σ.arr B).length (fun q =>
        if q < k then (σ.arr A)[q]?.getD 0 else (σ.arr B)[q]?.getD 0)) 2
    hil hif hio hfl hfo (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]; omega) hN h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, by simpa using eq_tab rfl⟩ (fun k ρ hk ⟨hA', hB'⟩ hkv _ _ => ?_)
    (fun c ρ hc ⟨_, hB'⟩ _ _ _ _ => ⟨by omega, hB'⟩)
  wp_simp [hkv, hA', hB', hAB, Ne.symm hAB, hti, Ne.symm hti, set_tab]
  refine ⟨by omega, by simp; omega, le_rfl, ?_⟩
  refine tab_congr fun q _ => ?_
  rw [Function.update_apply]
  by_cases h₁ : q = k
  · subst h₁; simp
  · simp only [h₁, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- **Copying a prefix.** The first `N` cells of `A` are copied into `B` in at most `5 N + 3`
operations; only the variables `i`, `f`, `tmp` and the array `B` change. -/
theorem cpLoop_wp {t i f tmp lim A B N : ℕ} {σ : HState} (hil : i ≠ lim) (hif : i ≠ f)
    (hio : i ≠ t + 4) (hfl : f ≠ lim) (hfo : f ≠ t + 4) (hti : tmp ≠ i) (htl : tmp ≠ lim)
    (hto : tmp ≠ t + 4) (hAB : A ≠ B) (hN : σ.var lim = N) (h1 : σ.var (t + 4) = 1)
    (hA : N ≤ (σ.arr A).length) (hB : N ≤ (σ.arr B).length) (hw : N + 1 < 2 ^ w) :
    WP w (cpLoop t i f tmp lim A B) (fun c τ => c ≤ 5 * N + 3 ∧
      τ.arr B = tab (σ.arr B).length (fun q =>
        if q < N then (σ.arr A)[q]?.getD 0 else (σ.arr B)[q]?.getD 0) ∧
      Keeps (fun x => x = i ∨ x = f ∨ x = tmp) (· = B) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ :=
  (((cpLoop_core hil hif hio hfl hfo hti htl hto hAB hN h1 hA hB hw).frame').used_frame
    fun B _ => by simp [cpLoop, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [cpLoop, forLoop, Stmt.Assigns, or_false] at h
        omega)
      (fun B h => by simpa [cpLoop, forLoop, Stmt.Writes] using h)
      (by simp [cpLoop, forLoop, Stmt.Reads])
      (by simp [cpLoop, forLoop, Stmt.Prints])
      (by simp [cpLoop, forLoop, Stmt.Moves]), hf.live, hu⟩

/-! ### Reading through sorted indices -/

/-- One cell of `ePass`: `E[p] := P[O[p]]` for `p` in the variable `v + 69`. -/
def eRound (v d : ℕ) : Stmt :=
  .seq (.load (v + 71) (d + 30) (v + 69)) <| .seq (.load (v + 72) (d + 27) (v + 71))
    (.store (d + 31) (v + 69) (v + 72))

/-- `E[p] := P[O[p]]` for the `L` cells (`L` in the variable `v + 68`) of the array `d + 31`,
with `O` in `d + 30` and `P` in `d + 27`. -/
def ePass (t v d : ℕ) : Stmt := forLoop (v + 69) (v + 68) (v + 70) (t + 4) (eRound v d)

theorem ePass_core {t v d L : ℕ} {O : List ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hL : σ.var (v + 68) = L) (h1 : σ.var (t + 4) = 1) (hO : σ.arr (d + 30) = O)
    (hOl : O.length = L) (hOP : ∀ i ∈ O, i < (σ.arr (d + 27)).length)
    (hE : (σ.arr (d + 31)).length = L) (hw : L + 1 < 2 ^ w) :
    WP w (ePass t v d) (fun c τ => c ≤ 6 * L + 3 ∧
      τ.arr (d + 31) = O.map fun i => (σ.arr (d + 27))[i]?.getD 0) σ := by
  refine forLoop_wp_const L (fun k ρ => ρ.arr (d + 30) = O ∧ ρ.arr (d + 27) = σ.arr (d + 27) ∧
      ρ.arr (d + 31) = tab L (fun p => if p < k then (σ.arr (d + 27))[O[p]?.getD 0]?.getD 0
        else (σ.arr (d + 31))[p]?.getD 0)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [eRound, Stmt.Assigns]) (by simp [eRound, Stmt.Assigns])
    (by simp [eRound, Stmt.Assigns]; omega) hL h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hO, rfl, by simpa using eq_tab hE⟩ (fun k ρ hk ⟨hO', h27, hE'⟩ hkv _ _ => ?_)
    (fun c ρ hc ⟨_, _, hE'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hkO : k < O.length := by omega
    have hOk : O[k]?.getD 0 < (σ.arr (d + 27)).length := by
      rw [List.getElem?_eq_getElem hkO, Option.getD_some]
      exact hOP _ (List.getElem_mem hkO)
    wp_simp [eRound, hkv, hO', h27, hE', set_tab]
    refine ⟨by omega, hOk, by simp; omega, le_rfl, ?_⟩
    refine tab_congr fun q _ => ?_
    rw [Function.update_apply]
    by_cases h₁ : q = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hE']
    refine List.ext_getElem (by simp [hOl]) fun q h₁ h₂ => ?_
    simp only [length_tab] at h₁
    simp [tab, h₁, List.getElem?_eq_getElem (show q < O.length by omega)]

/-- **Reading through sorted indices.** The array `d + 31` of `L` cells receives
`O.map (P[·])`, with the `L` indices `O` in `d + 30` and `P` in `d + 27`, in at most `6 L + 3`
operations; only the variables `v + 69, …, v + 72` and the array `d + 31` change. -/
theorem ePass_wp {t v d L : ℕ} {O : List ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hL : σ.var (v + 68) = L) (h1 : σ.var (t + 4) = 1) (hO : σ.arr (d + 30) = O)
    (hOl : O.length = L) (hOP : ∀ i ∈ O, i < (σ.arr (d + 27)).length)
    (hE : (σ.arr (d + 31)).length = L) (hw : L + 1 < 2 ^ w) :
    WP w (ePass t v d) (fun c τ => c ≤ 6 * L + 3 ∧
      τ.arr (d + 31) = (O.map fun i => (σ.arr (d + 27))[i]?.getD 0) ∧
      Keeps (win v 69 73) (· = d + 31) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((ePass_core ht hL h1 hO hOl hOP hE hw).frame').used_frame
    fun B _ => by simp [ePass, forLoop, eRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [ePass, forLoop, eRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [ePass, forLoop, eRound, Stmt.Writes] using h)
      (by simp [ePass, forLoop, eRound, Stmt.Reads])
      (by simp [ePass, forLoop, eRound, Stmt.Prints])
      (by simp [ePass, forLoop, eRound, Stmt.Moves]), hf.live, hu⟩

/-! ### Offsets from block ends -/

/-- One cell of `offPass`: `OFF[q + 1] := C[q]` for `q` in the variable `v + 74`. -/
def offRound (t v d : ℕ) : Stmt :=
  .seq (.load (v + 76) (d + 29) (v + 74)) <| .seq (.alu .add (v + 77) (v + 74) (t + 4))
    (.store (d + 32) (v + 77) (v + 76))

/-- `OFF[q + 1] := C[q]` for `q < N` (`N` in the variable `v + 44`), with `C` in `d + 29` and
`OFF` in `d + 32`. -/
def offPass (t v d : ℕ) : Stmt := forLoop (v + 74) (v + 44) (v + 75) (t + 4) (offRound t v d)

theorem offPass_core {t v d N : ℕ} {g : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hN : σ.var (v + 44) = N) (h1 : σ.var (t + 4) = 1) (hC : σ.arr (d + 29) = tab N g)
    (hO : σ.arr (d + 32) = tab (N + 1) fun _ => 0) (hw : N + 2 < 2 ^ w) :
    WP w (offPass t v d) (fun c τ => c ≤ 6 * N + 3 ∧
      τ.arr (d + 32) = tab (N + 1) fun q => if q = 0 then 0 else g (q - 1)) σ := by
  refine forLoop_wp_const N (fun k ρ => ρ.arr (d + 29) = tab N g ∧
      ρ.arr (d + 32) = tab (N + 1) (fun q => if q = 0 then 0 else if q ≤ k then g (q - 1)
        else 0)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [offRound, Stmt.Assigns]) (by simp [offRound, Stmt.Assigns])
    (by simp [offRound, Stmt.Assigns]; omega) hN h1 (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hC, by rw [hO]; exact tab_congr fun q _ => by split_ifs <;> first | rfl | omega⟩
    (fun k ρ hk ⟨hC', hO'⟩ hkv _ hone => ?_)
    (fun c ρ hc ⟨_, hO'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have e73 : t ≠ v + 72 := by omega
    have e72 : t ≠ v + 70 := by omega
    have e71 : t ≠ v + 71 := by omega
    wp_simp [offRound, hkv, hC', hO', hone, getD_tab _ hk, set_tab, e71, e72, e73]
    refine ⟨by simp; omega, by omega, by simp; omega, le_rfl, ?_⟩
    refine tab_congr fun q _ => ?_
    rw [Function.update_apply]
    by_cases h₁ : q = k + 1
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hO']
    exact tab_congr fun q hq => by split_ifs <;> first | rfl | omega

/-- **Offsets from block ends.** The array `d + 32` of `N + 1` zeros receives `0` followed by
the `N` cells of `d + 29`, in at most `6 N + 3` operations; only the variables
`v + 74, …, v + 77` and the array `d + 32` change. -/
theorem offPass_wp {t v d N : ℕ} {g : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hN : σ.var (v + 44) = N) (h1 : σ.var (t + 4) = 1) (hC : σ.arr (d + 29) = tab N g)
    (hO : σ.arr (d + 32) = tab (N + 1) fun _ => 0) (hw : N + 2 < 2 ^ w) :
    WP w (offPass t v d) (fun c τ => c ≤ 6 * N + 3 ∧
      τ.arr (d + 32) = (tab (N + 1) fun q => if q = 0 then 0 else g (q - 1)) ∧
      Keeps (win v 74 78) (· = d + 32) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((offPass_core ht hN h1 hC hO hw).frame').used_frame
    fun B _ => by simp [offPass, forLoop, offRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [offPass, forLoop, offRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [offPass, forLoop, offRound, Stmt.Writes] using h)
      (by simp [offPass, forLoop, offRound, Stmt.Reads])
      (by simp [offPass, forLoop, offRound, Stmt.Prints])
      (by simp [offPass, forLoop, offRound, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Dense.PropStep
