import GraphLinear.BlocksMachine.Rows
import GraphLinear.Routines.Radix
import GraphLinear.Routines.ListSetup

/-!
# A pair list sorted by row and column is the rows

The symmetrization on the word RAM writes the pairs of a directed matrix `M` in some order and
sorts their indices by (row, column) with a radix sort, which is the index sort by the combined
key `row · u + column` (`csort_sortIdx`). Since every pair occurs once, the sorted pairs are
strictly increasing in the lexicographic order, as are the pairs of the rows `rowPairs M`, so
the two lists agree (`sortIdx_map_eq_rowPairs`); the sorted columns are the concatenation of the
rows (`sortIdx_map_snd_eq_flatten`). The ends of the row blocks of the stable sort by rows are
the offsets of the rows (`off_keyed_eq_offs`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

variable {u : ℕ}

namespace SymRun

/-- The combined key of a pair with its second component below `u` determines the pair. -/
theorem key_lt {a b c d : ℕ} (hb : b < u) (h : a < c) : a * u + b < c * u + d := by
  have h1 : (a + 1) * u ≤ c * u := Nat.mul_le_mul_right u h
  have e : (a + 1) * u = a * u + u := by ring
  omega

theorem key_inj {a b c d : ℕ} (hb : b < u) (hd : d < u) (h : a * u + b = c * u + d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | rfl | hac
  · exact absurd h (ne_of_lt (key_lt hb hac))
  · exact ⟨rfl, by omega⟩
  · exact absurd h.symm (ne_of_lt (key_lt hd hac))

/-- The pairs of the rows are strictly increasing in the lexicographic order. -/
theorem pairwise_rowPairs (M : Mat u) :
    (rowPairs M).Pairwise fun p q => p.1 * u + p.2 < q.1 * u + q.2 := by
  unfold rowPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (rowL_sorted M x).imp fun h => by dsimp only; omega
  · refine (List.pairwise_lt_finRange u).imp fun {x x'} hxx' => ?_
    intro p hp q hq
    simp only [List.mem_map] at hp hq
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨y', -, rfl⟩ := hq
    exact key_lt (lt_of_mem_rowL hy) hxx'

/-- A pair list of `M` is a permutation of the pairs of the rows. -/
theorem perm_rowPairs {M : Mat u} {P : List (ℕ × ℕ)} (hP : PairsOf M P) :
    P.Perm (rowPairs M) :=
  (List.perm_ext_iff_of_nodup hP.1 (pairsOf_rowPairs M).1).2 fun p => by
    rw [hP.2 p, (pairsOf_rowPairs M).2 p]

/-- The pairs of the rows with first component `x` are the row `x`. -/
theorem countP_rowPairs (M : Mat u) {x : ℕ} (hx : x < u) :
    (rowPairs M).countP (fun p => p.1 = x) = len (rowsOf M) x := by
  have hl : len (rowsOf M) x = (rowL M ⟨x, hx⟩).length := by
    rw [len, List.getD_eq_getElem _ _ (by simpa using hx)]
    simp [rowsOf]
  rw [hl, rowPairs, List.countP_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [Finset.sum_eq_single ⟨x, hx⟩]
  · simp [List.countP_map, Function.comp_def]
  · intro b _ hb
    have hb' : b.val ≠ x := fun e => hb (Fin.ext e)
    simp [List.countP_map, Function.comp_def, hb']
  · simp

end SymRun

/-- **The sorted pairs are the pairs of the rows.** For a pair list `P` of `M` with the
components of its pair `i` given by `k₁ i`, `k₂ i`, the indices sorted by the combined key
`k₁ · u + k₂` list the pairs row by row, every row in increasing order. -/
theorem sortIdx_map_eq_rowPairs {M : Mat u} {P : List (ℕ × ℕ)} (hP : PairsOf M P)
    {k₁ k₂ : ℕ → ℕ} (hk : ∀ i (hi : i < P.length), P[i] = (k₁ i, k₂ i)) :
    (sortIdx (fun i => k₁ i * u + k₂ i) (u * u) P.length).map (fun i => (k₁ i, k₂ i)) =
      rowPairs M := by
  have hlt : ∀ i < P.length, k₁ i < u ∧ k₂ i < u := fun i hi => by
    have h := hP.lt (List.getElem_mem hi)
    rw [hk i hi] at h
    exact h
  have hkey : ∀ i < P.length, k₁ i * u + k₂ i < u * u := fun i hi => by
    obtain ⟨h1, h2⟩ := hlt i hi
    have h3 : (k₁ i + 1) * u ≤ u * u := Nat.mul_le_mul_right u h1
    have e : (k₁ i + 1) * u = k₁ i * u + u := by ring
    omega
  have hPe : P = (List.range P.length).map fun i => (k₁ i, k₂ i) :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [hk i h₁]
  have hperm := sortIdx_perm hkey
  refine List.Perm.eq_of_pairwise (le := fun p q => p.1 * u + p.2 < q.1 * u + q.2)
    (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _)) ?_
    (SymRun.pairwise_rowPairs M) ?_
  · rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 pairwise_sortIdx).imp fun {i j} ⟨hi, hj, h⟩ => ?_
    rcases h with h | ⟨e, hij⟩
    · exact h
    · exfalso
      have hi' := List.mem_range.1 (hperm.mem_iff.1 hi)
      have hj' := List.mem_range.1 (hperm.mem_iff.1 hj)
      obtain ⟨e1, e2⟩ := SymRun.key_inj (hlt i hi').2 (hlt j hj').2 e
      have h' : P[i] = P[j] := by rw [hk i hi', hk j hj', e1, e2]
      exact absurd ((List.Nodup.getElem_inj_iff hP.1).1 h') (ne_of_lt hij)
  · refine (hperm.map _).trans ?_
    rw [← hPe]
    exact SymRun.perm_rowPairs hP

/-- **The sorted columns are the rows**: their concatenation, the entries of the rows form. -/
theorem sortIdx_map_snd_eq_flatten {M : Mat u} {P : List (ℕ × ℕ)} (hP : PairsOf M P)
    {k₁ k₂ : ℕ → ℕ} (hk : ∀ i (hi : i < P.length), P[i] = (k₁ i, k₂ i)) :
    (sortIdx (fun i => k₁ i * u + k₂ i) (u * u) P.length).map k₂ = (rowsOf M).flatten := by
  rw [← map_snd_rowPairs, ← sortIdx_map_eq_rowPairs hP hk, List.map_map]
  rfl

/-- **The ends of the row blocks are the offsets.** For a permutation `l` of the indices of a
pair list `P` of `M` with rows `k₁`, the number of indices of `l` with a row below `x` is the
offset of the row `x`. -/
theorem off_keyed_eq_offs {M : Mat u} {P : List (ℕ × ℕ)} (hP : PairsOf M P) {k₁ : ℕ → ℕ}
    (hk : ∀ i (hi : i < P.length), P[i].1 = k₁ i) {l : List ℕ}
    (hl : l.Perm (List.range P.length)) {x : ℕ} (hx : x ≤ u) :
    Incidence.off (keyed k₁ l) x = offs (rowsOf M) x := by
  have hPe : P.map Prod.fst = (List.range P.length).map k₁ :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [hk i (by simpa using h₁)]
  rw [Incidence.off, offs_eq_sum (by rw [length_rowsOf]; exact hx)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w < u := by
    rw [Finset.mem_range] at hw
    omega
  rw [Incidence.deg, row_keyed, ← List.countP_eq_length_filter, hl.countP_eq,
    ← SymRun.countP_rowPairs M hw', ← (SymRun.perm_rowPairs hP).countP_eq]
  have h1 : P.countP (fun p => p.1 = w) = (P.map Prod.fst).countP (fun a => a = w) := by
    rw [List.countP_map]
    rfl
  rw [h1, hPe, List.countP_map]
  rfl

end GraphLinear.BlocksMachine
