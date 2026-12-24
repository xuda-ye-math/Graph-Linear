import GraphLinear.BlocksMachine.Code

/-!
# The copies and the colour pass of a counting round on rows

The first steps of `roundStage`: the copy `copyN` of a prefix of `n` cells into an array, in
`5 n + 4` operations (`copyN_wp`), and the colour pass `colPass`, which writes the colours
`f y` of the `h` entries `y` of the rows, in `6 h + 4` operations (`colPass_wp`). Both keep the
frame `Fr` of the variables `v + 40, …, v + 199` and of the written array. `fr_of_keeps` turns
the frame of the routines of the library (`Keeps`, the live arrays) into `Fr`, from the lengths
of the written arrays.
-/

namespace GraphLinear.BlocksMachine.RoundSteps

open Finset Blocks Structured Routines Code

variable {w : ℕ}

/-- A `Keeps` frame with unchanged live arrays and the lengths of the changed arrays is a frame
`Fr`. -/
theorem fr_of_keeps {V A W B : ℕ → Prop} {σ τ : HState} (K : Keeps V A σ τ)
    (hl : τ.live = σ.live) (hlen : ∀ C, A C → (τ.arr C).length = (σ.arr C).length)
    (hV : ∀ x, V x → W x) (hB : ∀ C, A C → B C) : Fr W B σ τ where
  var x hx := K.var x fun h => hx (hV x h)
  arr C hC := K.arr C fun h => hC (hB C h)
  len C := by
    by_cases h : A C
    · exact hlen C h
    · rw [K.arr C h]
  live := hl
  inp := K.inp
  out := K.out
  tape := K.tape
  head := K.head

/-- **The copy of a prefix**: `copyN` copies the `n` cells of `l`, a prefix of `A` (`n` in the
variable `nv`), into the first `n` cells of `B`, in `5 n + 4` operations. -/
theorem copyN_wp {v nv A B n : ℕ} {l : List ℕ} {σ : HState} (hnv : σ.var nv = n)
    (hnvw : nv < v + 40 ∨ v + 43 < nv) (hl : l.length = n) (hA : l <+: σ.arr A)
    (hB : n ≤ (σ.arr B).length) (hAB : A ≠ B) (hw : n + 1 < 2 ^ w) :
    WP w (copyN (v + 40) (v + 42) (v + 41) (v + 43) nv A B) (fun k τ => k ≤ 5 * n + 4 ∧
      l <+: τ.arr B ∧ Fr (win v 40 200) (· = B) σ τ) σ := by
  obtain ⟨r, hr⟩ := hA
  have hlenA : n ≤ (σ.arr A).length := by rw [← hr, List.length_append, hl]; omega
  have hgetA : ∀ k, k < n → (σ.arr A)[k]?.getD 0 = l[k]?.getD 0 := fun k hk => by
    rw [← hr, List.getElem?_append_left (by omega)]
  unfold copyN
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const n (fun k ρ => (ρ.arr B).take k = l.take k ∧
      Fr (win v 40 200) (· = B) σ ρ) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega) (by simp [Stmt.Assigns])
    (by simp [hnv, show nv ≠ v + 41 by omega]) (by simp) (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp, Fr.setVar _ (by simp only [win]; omega) _⟩
  · rintro k ρ hk ⟨h1, h2⟩ hi hlim hone
    have hAρ : ρ.arr A = σ.arr A := h2.arr A hAB
    have hBl : (ρ.arr B).length = (σ.arr B).length := h2.len B
    rw [wp_seq, wp_load]
    refine ⟨by rw [hi, hAρ]; omega, ?_⟩
    rw [wp_store]
    simp only [HState.setVar_var, HState.setVar_arr, Function.update_self,
      Function.update_of_ne (show v + 40 ≠ v + 43 by omega), hi]
    refine ⟨by rw [hBl]; omega, by omega, ?_, ?_⟩
    · simp only [HState.setArr_arr, ite_true]
      rw [hAρ, hgetA k hk, List.take_add_one, List.take_add_one, List.take_set, h1,
        List.getElem?_set_self (by omega)]
      rw [List.set_eq_of_length_le (by simp), List.getElem?_eq_getElem (by omega)]
      rfl
    · exact fr_set (h2.trans (Fr.setVar _ (by simp only [win]; omega) _)) rfl _ _
  · rintro c ρ hc ⟨h1, h2⟩ - - - -
    refine ⟨by omega, ?_, h2⟩
    rw [List.prefix_iff_eq_take, hl, h1, List.take_of_length_le (by omega)]

/-- **The colour pass**: from the `h` entries `L`, a prefix of `E` (`h` in the variable
`v + 1`), and a table `CI` that holds `f y` at every entry `y`, `colPass` writes `L.map f` into
the first `h` cells of `CE`, in `6 h + 4` operations. -/
theorem colPass_wp {v E CI CE h : ℕ} {L : List ℕ} {f : ℕ → ℕ} {σ : HState}
    (hh : σ.var (v + 1) = h) (hL : L.length = h) (hE : L <+: σ.arr E)
    (hCI : ∀ y ∈ L, y < (σ.arr CI).length ∧ (σ.arr CI)[y]?.getD 0 = f y)
    (hCE : h ≤ (σ.arr CE).length) (hEC : E ≠ CE) (hCC : CI ≠ CE) (hw : h + 1 < 2 ^ w) :
    WP w (colPass v E CI CE) (fun k τ => k ≤ 6 * h + 4 ∧ L.map f <+: τ.arr CE ∧
      Fr (win v 40 200) (· = CE) σ τ) σ := by
  obtain ⟨r, hr⟩ := hE
  have hgetE : ∀ k (hk : k < h), (σ.arr E)[k]?.getD 0 = L[k]'(by omega) := fun k hk => by
    rw [← hr, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  have hlenE : h ≤ (σ.arr E).length := by rw [← hr, List.length_append, hL]; omega
  unfold colPass
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const h (fun k ρ => (ρ.arr CE).take k = (L.map f).take k ∧
      Fr (win v 40 200) (· = CE) σ ρ) 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hh]) (by simp) (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨h1, h2⟩
    exact ⟨h1, h2.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp, Fr.setVar _ (by simp only [win]; omega) _⟩
  · rintro k ρ hk ⟨h1, h2⟩ hi hlim hone
    have hEρ : ρ.arr E = σ.arr E := h2.arr E hEC
    have hCIρ : ρ.arr CI = σ.arr CI := h2.arr CI hCC
    have hCEl : (ρ.arr CE).length = (σ.arr CE).length := h2.len CE
    have hkL : k < L.length := by omega
    obtain ⟨hy, hfy⟩ := hCI L[k] (List.getElem_mem hkL)
    wp_simp [hi, hEρ, hCIρ, hgetE k hk, hfy]
    refine ⟨by omega, hy, by rw [hCEl]; omega, by omega, ?_, ?_⟩
    · exact take_succ_set (by rw [hCEl]; omega)
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hkL]; rfl) h1
    · exact fr_set ((h2.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
        (Fr.setVar _ (by simp only [win]; omega) _)) rfl _ _
  · rintro c ρ hc ⟨h1, h2⟩ - - - -
    refine ⟨by omega, ?_, h2⟩
    rw [List.prefix_iff_eq_take, List.length_map, hL, h1, List.take_of_length_le (by simp; omega)]

end GraphLinear.BlocksMachine.RoundSteps
