import GraphLinear.Pieces.Basic

/-!
# Canonical records for selected components: selection by order and counted cost

records lem::pieces: "any union of connected components selected by their orders can be put in
canonical order at total cost `O(u + h) + ∑_{X selected} f(|X|)`. The component order histogram
can be tested before the general calls." The vertices in components of order at most `m`
(`small`) form a union of components with no entry of `E` to the other vertices; the cost of the
calls and the number of selected vertices are functions of the histogram of all components; the
selection, the histogram and the cost are invariant under relabelling; the counted cost
`count = u + h + ∑ fc |X|`.
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ}

/-! ### Selection by order and the histogram -/

/-- The selected set lies in `S`. -/
theorem small_subset (E : Mat n) (S : Finset (Fin n)) (m : ℕ) : small E S m ⊆ S :=
  filter_subset _ _

/-- records lem::pieces: inside the selected set the components are those of `E[S]`. -/
theorem compAt_small {E : Mat n} {S : Finset (Fin n)} {m : ℕ} {v : Fin n}
    (hv : v ∈ small E S m) :
    compAt (offDiag E) (small E S m) v = compAt (offDiag E) S v := by
  have hvS := small_subset E S m hv
  have hsub : compAt (offDiag E) S v ⊆ small E S m := by
    intro w hw
    have hwS : w ∈ S := subset_of_mem_comps (compAt_mem_comps (offDiag E) hvS) hw
    rw [small, mem_filter] at hv ⊢
    exact ⟨hwS, by rw [compAt_eq_of_mem hw]; exact hv.2⟩
  ext w
  rw [mem_compAt_iff, mem_compAt_iff]
  constructor
  · intro h
    refine h.mono fun a b hab => ?_
    rw [inducedOn_adj] at hab ⊢
    exact ⟨hab.1, small_subset E S m hab.2.1, small_subset E S m hab.2.2⟩
  · intro h
    obtain ⟨q⟩ := h
    have h2 := reachable_compAt q (mem_compAt_self (offDiag E) S v)
    refine h2.mono fun a b hab => ?_
    rw [inducedOn_adj] at hab ⊢
    exact ⟨hab.1, hsub hab.2.1, hsub hab.2.2⟩

/-- records lem::pieces: the selected set is a union of components of `E[S]`, and the
components of `E` inside it are exactly the components of `E[S]` of order at most `m`. -/
theorem comps_small (E : Mat n) (S : Finset (Fin n)) (m : ℕ) :
    comps (offDiag E) (small E S m) = (comps (offDiag E) S).filter fun T => #T ≤ m := by
  ext T
  rw [comps, mem_image, mem_filter, comps, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [compAt_small hv]
    have hv' := hv
    rw [small, mem_filter] at hv'
    exact ⟨⟨v, hv'.1, rfl⟩, hv'.2⟩
  · rintro ⟨⟨v, hv, rfl⟩, hm⟩
    have hv' : v ∈ small E S m := mem_filter.2 ⟨hv, hm⟩
    exact ⟨v, hv', compAt_small hv'⟩

/-- records lem::pieces, "the histogram can be tested before the general calls": the cost of
the calls on the selected components is a function of the histogram of all components. -/
theorem calls_small (fc : ℕ → ℕ) (E : Mat n) (S : Finset (Fin n)) (m : ℕ) :
    calls fc E (small E S m) = (((hist E S).filter (· ≤ m)).map fc).sum := by
  rw [calls, comps_small, hist, Multiset.filter_map, Multiset.map_map, Finset.sum,
    Finset.filter_val]
  rfl

/-- The number of selected vertices is a function of the histogram (so the histogram fixes the
number of the remaining vertices). -/
theorem card_small (E : Mat n) (S : Finset (Fin n)) (m : ℕ) :
    #(small E S m) = ((hist E S).filter (· ≤ m)).sum := by
  rw [card_eq_sum_card_comps (offDiag E) (small E S m), comps_small, hist, Multiset.filter_map,
    Finset.sum, Finset.filter_val]
  rfl

/-- An unselected vertex has a component of more than `m` vertices; in particular `m < |S|`. -/
theorem lt_card_of_not_mem_small {E : Mat n} {S : Finset (Fin n)} {m : ℕ} {v : Fin n}
    (hv : v ∈ S) (h : v ∉ small E S m) : m < #S := by
  have h1 : ¬ #(compAt (offDiag E) S v) ≤ m := fun hle => h (mem_filter.2 ⟨hv, hle⟩)
  have h2 := card_le_of_mem_comps (compAt_mem_comps (offDiag E) hv)
  omega

/-- No entry of `E` joins a selected vertex and an unselected vertex of `S` (records lem::pieces,
"no entries join distinct components"). -/
theorem eq_false_of_mem_small {E : Mat n} {S : Finset (Fin n)} {m : ℕ} {x y : Fin n}
    (hx : x ∈ small E S m) (hy : y ∈ S) (hy' : y ∉ small E S m) :
    E x y = false ∧ E y x = false := by
  have hxy : x ≠ y := fun h => hy' (h ▸ hx)
  have hxS := small_subset E S m hx
  have key : ¬ (E x y = true ∨ E y x = true) := by
    intro hE
    have hadj : (inducedOn (offDiag E) S).Adj x y := by
      rw [inducedOn_adj, Blocks.offDiag, SimpleGraph.fromRel_adj]
      exact ⟨⟨hxy, hE⟩, hxS, hy⟩
    have hc : compAt (offDiag E) S y = compAt (offDiag E) S x :=
      compAt_eq_of_mem (mem_compAt_iff.2 hadj.reachable)
    rw [small, mem_filter] at hx
    exact hy' (mem_filter.2 ⟨hy, by rw [hc]; exact hx.2⟩)
  constructor
  · by_contra h
    exact key (Or.inl (by simpa using h))
  · by_contra h
    exact key (Or.inr (by simpa using h))

/-! ### Relabelling -/

/-- The histogram of an isomorphic copy. -/
theorem hist_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' (σ x) (σ y) = E x y) :
    hist E' (S.map σ.toEmbedding) = hist E S := by
  rw [hist, hist, comps_copy h, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun T _ => card_map _

/-- The selected set of an isomorphic copy. -/
theorem small_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' (σ x) (σ y) = E x y) (m : ℕ) :
    small E' (S.map σ.toEmbedding) m = (small E S m).map σ.toEmbedding := by
  ext w
  rw [small, mem_filter, mem_map, mem_map]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hm⟩
    have e : compAt (offDiag E') (S.map σ.toEmbedding) (σ.toEmbedding v) =
        (compAt (offDiag E) S v).map σ.toEmbedding := compAt_copy h v
    rw [e, card_map] at hm
    exact ⟨v, mem_filter.2 ⟨hv, hm⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [small, mem_filter] at hv
    have e : compAt (offDiag E') (S.map σ.toEmbedding) (σ.toEmbedding v) =
        (compAt (offDiag E) S v).map σ.toEmbedding := compAt_copy h v
    refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
    rw [e, card_map]
    exact hv.2

/-- The cost of the calls of an isomorphic copy. -/
theorem calls_copy (fc : ℕ → ℕ) {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {R : Finset (Fin n)}
    (h : ∀ x ∈ R, ∀ y ∈ R, E' (σ x) (σ y) = E x y) :
    calls fc E' (R.map σ.toEmbedding) = calls fc E R := by
  rw [calls, calls, comps_copy h, sum_map]
  exact sum_congr rfl fun T _ => congrArg fc (card_map _)

/-- The selected set depends only on the entries inside `S`. -/
theorem small_congr {E E' : Mat n} {S : Finset (Fin n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, E' x y = E x y) (m : ℕ) : small E' S m = small E S m := by
  have h1 := small_copy (σ := 1) (E := E) (E' := E') (S := S) h m
  have h2 : small E' (S.map (Function.Embedding.refl _)) m =
      (small E S m).map (Function.Embedding.refl _) := h1
  rwa [map_refl, map_refl] at h2

/-! ### The counted cost -/

/-- **records lem::pieces, the counted cost** of ordering the components of `E[S]` of order at
most `m`: `u + h` for the components, the bucketed orders, the records and their ranking (`u`
points, `h` ones of `E`), and `fc |X|` for the general call on every selected component `X`. -/
noncomputable def count (fc : ℕ → ℕ) (E : Mat n) (S : Finset (Fin n)) (m : ℕ) : ℕ :=
  #S + onesOn E S + calls fc E (small E S m)

/-- records lem::pieces: the counted cost is a function of `u`, `h` and the histogram of all
components (so it is known before the first general call). -/
theorem count_eq_hist (fc : ℕ → ℕ) (E : Mat n) (S : Finset (Fin n)) (m : ℕ) :
    count fc E S m = #S + onesOn E S + (((hist E S).filter (· ≤ m)).map fc).sum := by
  rw [count, calls_small]

/-- The general calls on components of order at most `m` cost at most `fc m` each, and there are
at most as many as selected vertices (components prop::marked: "the general calls together cost
at most `u f(2t)`"). -/
theorem calls_small_le {fc : ℕ → ℕ} (hf : Monotone fc) (E : Mat n) (S : Finset (Fin n)) (m : ℕ) :
    calls fc E (small E S m) ≤ #(small E S m) * fc m := by
  unfold calls
  calc ∑ T ∈ comps (offDiag E) (small E S m), fc #T
      ≤ ∑ _T ∈ comps (offDiag E) (small E S m), fc m := by
        refine sum_le_sum fun T hT => hf ?_
        rw [comps_small, mem_filter] at hT
        exact hT.2
    _ = #(comps (offDiag E) (small E S m)) * fc m := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_comps_le _ _)

/-- The general calls on the components of any set `R ⊆ [n]` cost at most `|R| fc n`. -/
theorem calls_le_card {fc : ℕ → ℕ} (hf : Monotone fc) (E : Mat n) (R : Finset (Fin n)) :
    calls fc E R ≤ #R * fc n := by
  unfold calls
  calc ∑ T ∈ comps (offDiag E) R, fc #T
      ≤ ∑ _T ∈ comps (offDiag E) R, fc n :=
        sum_le_sum fun T _ => hf ((card_le_univ T).trans (by simp))
    _ = #(comps (offDiag E) R) * fc n := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_comps_le _ _)

end GraphLinear.Pieces
