import GraphLinear.Driver.CompSpec
import GraphLinear.Pilot.SortKeys

/-!
# The adjacency matrix and its scan on the word RAM

Two loops produce the edge list of the complement of a stored graph, with `n` in the variable
`t`, the constant `1` in `t + 4`, the constant `2` in `t + 185` and the loop variables
`t + 183, …, t + 189`:

* the marking loop sets, for every stored edge `(u, v)` of the array `a`, the cells `u n + v`
  and `v n + u` of the matrix `a + 13` (`markLoop_wp`: the matrix becomes `adjMat n es`, in at
  most `13 m + 3` operations);
* the scanning loop goes through the `n²` cells and appends every pair `u < v` with an empty
  cell to the array `a + 100`, the most recent array, counting the words in the variable
  `t + 201` (`scanLoop_wp`: the array becomes the words of `scanPairs n mat (n n)`, in at most
  `12 n² + 3` operations).
-/

namespace GraphLinear.Driver

open Machine Structured Structured.Incidence Pilot

variable {w : ℕ}

/-- Mark the edge with the index in `t + 183`: `M[u n + v] := 1` and `M[v n + u] := 1`. -/
def markEdge (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 186) (t + 183) (t + 183)) <|
  .seq (.load (t + 187) a (t + 186)) <|
  .seq (.alu .add (t + 186) (t + 186) (t + 4)) <|
  .seq (.load (t + 188) a (t + 186)) <|
  .seq (.alu .mul (t + 189) (t + 187) t) <|
  .seq (.alu .add (t + 189) (t + 189) (t + 188)) <|
  .seq (.store (a + 13) (t + 189) (t + 4)) <|
  .seq (.alu .mul (t + 189) (t + 188) t) <|
  .seq (.alu .add (t + 189) (t + 189) (t + 187)) (.store (a + 13) (t + 189) (t + 4))

/-- Scan the cell with the index `q` in `t + 183`: if `q / n < q % n` and the cell is empty,
append the pair `(q / n, q % n)` to the array `a + 100` and count its two words. -/
def scanCell (t a : ℕ) : Stmt :=
  .seq (.alu .div (t + 187) (t + 183) t) <|
  .seq (.alu .mod (t + 188) (t + 183) t) <|
  .seq (.alu .lt (t + 189) (t + 187) (t + 188)) <|
  .ite (t + 189)
    (.seq (.load (t + 186) (a + 13) (t + 183)) <|
      .ite (t + 186) .skip
        (.seq (.push (a + 100) (t + 187)) <| .seq (.push (a + 100) (t + 188))
          (.alu .add (t + 201) (t + 201) (t + 185))))
    .skip

theorem length_scanPairs_le (n : ℕ) (mat : ℕ → ℕ) (N : ℕ) : (scanPairs n mat N).length ≤ N := by
  unfold scanPairs
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **The marking loop.** -/
theorem markLoop_wp {t a n : ℕ} {es : List (ℕ × ℕ)} {σ : HState}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h0 : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hm : σ.var (t + 190) = es.length) (hE : σ.arr a = flat es)
    (hM : σ.arr (a + 13) = tab (n * n) fun _ => 0) (hw : 2 * es.length + n * n + 1 < 2 ^ w) :
    WP w (forLoop (t + 183) (t + 190) (t + 184) (t + 4) (markEdge t a))
      (fun c τ => c ≤ 13 * es.length + 3 ∧ τ.arr (a + 13) = tab (n * n) (adjMat n es)) σ := by
  refine forLoop_wp_const es.length (fun k ρ => ρ.var t = n ∧ ρ.arr a = flat es ∧
      ρ.arr (a + 13) = tab (n * n) (adjMat n (es.take k))) 10
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [markEdge, Stmt.Assigns]) (by simp [markEdge, Stmt.Assigns])
    (by simp [markEdge, Stmt.Assigns]) hm h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ⟨h0, hE, ?_⟩
    (fun k ρ hk ⟨hn, hE', hM'⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, hM'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · rw [hM]
    exact tab_congr fun i _ => by simp [adjMat]
  · have hu := (hes _ (List.getElem_mem hk)).1
    have hv := (hes _ (List.getElem_mem hk)).2
    wp_simp [markEdge, hi, hn, hE', hM', hone, getD_flat_fst hk, getD_flat_snd hk]
    have hl := length_flat es
    have h3 : es[k].1 * n + es[k].2 < n * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hu)
      rw [Nat.succ_mul] at this
      omega
    have h4 : es[k].2 * n + es[k].1 < n * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hv)
      rw [Nat.succ_mul] at this
      omega
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by simpa using h3,
      by omega, by omega, by simpa using h4, le_rfl, ?_⟩
    rw [set_tab, set_tab, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      adjMat_concat]
  · rw [hM', List.take_of_length_le le_rfl]

/-- **The scanning loop.** The array `a + 100` is the most recent live array and is empty at
the start; `u₀` cells are used. -/
theorem scanLoop_wp {t a n u₀ : ℕ} {mat : ℕ → ℕ} {L : List ℕ} {σ : HState}
    (h0 : σ.var t = n) (h1 : σ.var (t + 4) = 1) (h2 : σ.var (t + 185) = 2)
    (hN : σ.var (t + 182) = n * n) (hc : σ.var (t + 201) = 0)
    (hM : σ.arr (a + 13) = tab (n * n) mat) (hX : σ.arr (a + 100) = [])
    (hl : σ.live = (a + 100) :: L) (hL : a + 100 ∉ L) (hu : σ.used = u₀)
    (hw : u₀ + 2 * (n * n) + 2 < 2 ^ w) :
    WP w (forLoop (t + 183) (t + 182) (t + 184) (t + 4) (scanCell t a))
      (fun c τ => c ≤ 12 * (n * n) + 3 ∧
        τ.arr (a + 100) = flat (scanPairs n mat (n * n)) ∧
        τ.var (t + 201) = 2 * (scanPairs n mat (n * n)).length ∧
        τ.used = u₀ + 2 * (scanPairs n mat (n * n)).length) σ := by
  refine forLoop_wp_const (n * n) (fun k ρ => ρ.var t = n ∧ ρ.var (t + 185) = 2 ∧
      ρ.arr (a + 13) = tab (n * n) mat ∧ ρ.live = (a + 100) :: L ∧
      ρ.arr (a + 100) = flat (scanPairs n mat k) ∧
      ρ.var (t + 201) = 2 * (scanPairs n mat k).length ∧
      ρ.used = u₀ + 2 * (scanPairs n mat k).length) 9
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [scanCell, Stmt.Assigns]) (by simp [scanCell, Stmt.Assigns])
    (by simp [scanCell, Stmt.Assigns]) hN h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨h0, h2, hM, hl, by rw [scanPairs_zero]; exact hX, by simp [scanPairs_zero, hc],
      by simp [scanPairs_zero, hu]⟩
    (fun k ρ hk ⟨hn, h2', hM', hl', hX', hc', hu'⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, _, _, hX', hc', hu'⟩ _ _ _ _ => ⟨by omega, hX', hc', hu'⟩)
  have hlen := length_scanPairs_le n mat k
  have hkn : k / n ≤ k := Nat.div_le_self _ _
  have hkm : k % n ≤ k := Nat.mod_le _ _
  have hlf := length_flat (scanPairs n mat k)
  have hu1 : ∀ (τ : HState) (l : List ℕ), τ.live = (a + 100) :: L →
      (τ.setArr (a + 100) l).used = τ.used - (τ.arr (a + 100)).length + l.length :=
    fun τ l h => HState.used_setArr_top τ (by rw [h]; rfl) (by rw [h]; exact hL) l
  wp_simp [scanCell, hi, hn, h2', hM', hl', hone]
  rw [scanPairs_succ]
  by_cases hlt : k / n < k % n
  · simp only [hlt, ↓reduceIte, one_ne_zero, length_tab, getD_tab mat hk, true_and]
    by_cases hz : mat k = 0
    · simp only [hz, ↓reduceIte, hu1, HState.setVar_live, HState.setArr_live, hl',
        HState.used_setVar, HState.setVar_arr, HState.setArr_arr, hX', List.length_append,
        hlf, List.length_cons, List.length_nil, flat_append, hc', hu']
      refine ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, ?_,
        by omega, by omega⟩
      simp [flat]
    · simp only [hz, ↓reduceIte, List.append_nil]
      exact ⟨by omega, by omega, by omega, hk, by omega, hX', hc', hu'⟩
  · simp only [hlt, ↓reduceIte, false_and, List.append_nil]
    exact ⟨by omega, by omega, by omega, by omega, hX', hc', hu'⟩

end GraphLinear.Driver
