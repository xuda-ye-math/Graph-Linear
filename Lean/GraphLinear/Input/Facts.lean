import GraphLinear.Input.Spec
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Facts about the input conventions

Consequences of the trusted input conventions (`GraphLinear.Input.Format`,
`GraphLinear.Input.Spec`) used by the parsers and by the probability half:

* **Edge counts.** `2 |E(G)| + n ≤ n²` (`two_mul_edgeCount_add_le`), and the rows of a row
  presentation have total length `2 |E(G)|` (`IsNeighbourRows.sum_length`).
* **Unique decoding.** In every grammar a stream `x ++ y` that starts with a presentation `x`
  decodes in only one way: a presentation is never a proper prefix of another one, and it
  determines its graph (`presents_prefix`). The header is the order (`presents_head`).
* **Sizes.** A presentation has `2 |E(G)| + 2` words in the edge grammars and `n + 2 |E(G)| + 1`
  words in the row grammars (`length_of_presents`); each of its words is at most `n` or equal
  to `|E(G)|` (`presents_le`), so it is a word of `wordSize κ n` bits once `κ ≥ 2`
  (`presents_lt_two_pow`).
* **Invariance.** `T(G, H)` and `T(G)` depend only on the isomorphism classes (`time_congr`,
  `time_congr_right`, `timeSup_congr`), and the empty program is not exact (`not_exact_nil`).
-/

namespace GraphLinear.Input

open Machine

variable {n : ℕ}

/-! ### Edge counts -/

/-- The number of edges is at most the number of pairs of vertices. -/
theorem edgeCount_le_choose (G : Graph n) : edgeCount G ≤ n.choose 2 := by
  classical
  rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa using G.card_edgeFinset_le_card_choose_two

/-- `2 |E(G)| + n ≤ n²`. -/
theorem two_mul_edgeCount_add_le (G : Graph n) : 2 * edgeCount G + n ≤ n * n := by
  have h := edgeCount_le_choose G
  rw [Nat.choose_two_right] at h
  have h2 := Nat.mul_div_le (n * (n - 1)) 2
  rcases n with _ | k
  · omega
  · have : (k + 1) * (k + 1 - 1) + (k + 1) = (k + 1) * (k + 1) := by
      rw [Nat.add_sub_cancel]; ring
    omega

theorem edgeCount_le_sq (G : Graph n) : edgeCount G ≤ n * n := by
  have := two_mul_edgeCount_add_le G; omega

/-- In a row presentation the row of `v` has `deg v` entries. -/
theorem IsNeighbourRows.length_eq_degree {G : Graph n} {l : Fin n → List (Fin n)}
    [DecidableRel G.Adj] (h : IsNeighbourRows G l) (v : Fin n) :
    (l v).length = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (h v).1]
  congr 1
  ext u
  simp [(h v).2 u]

/-- **Handshake.** The rows of a row presentation have total length `2 |E(G)|`. -/
theorem IsNeighbourRows.sum_length {G : Graph n} {l : Fin n → List (Fin n)}
    (h : IsNeighbourRows G l) : ∑ v, (l v).length = 2 * edgeCount G := by
  classical
  simp only [h.length_eq_degree, SimpleGraph.sum_degrees_eq_twice_card_edges, edgeCount,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- A row has fewer than `n` entries. -/
theorem IsNeighbourRows.length_lt {G : Graph n} {l : Fin n → List (Fin n)}
    (h : IsNeighbourRows G l) (v : Fin n) : (l v).length < n := by
  classical
  rw [h.length_eq_degree]
  simpa using G.degree_lt_card_verts v

/-! ### Unique decoding -/

theorem pairWords_cons (e : Fin n × Fin n) (es : List (Fin n × Fin n)) :
    pairWords (e :: es) = (e.1 : ℕ) :: (e.2 : ℕ) :: pairWords es := by
  simp [pairWords]

theorem length_pairWords (es : List (Fin n × Fin n)) :
    (pairWords es).length = 2 * es.length := by
  induction es with
  | nil => simp [pairWords]
  | cons e es ih => rw [pairWords_cons]; simp [ih]; ring

/-- The marker `n` ends an edge list, since the vertices are below `n`. -/
theorem pairWords_marker :
    ∀ (es es' : List (Fin n × Fin n)) (z z' : List ℕ),
      pairWords es ++ n :: z = pairWords es' ++ n :: z' → es = es' ∧ z = z'
  | [], [], z, z', h => by simpa [pairWords] using h
  | [], e' :: es', z, z', h => by
      rw [pairWords_cons] at h; simp [pairWords] at h; omega
  | e :: es, [], z, z', h => by
      rw [pairWords_cons] at h; simp [pairWords] at h; omega
  | e :: es, e' :: es', z, z', h => by
      rw [pairWords_cons, pairWords_cons] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨rfl, rfl⟩ := pairWords_marker es es' z z' h3
      exact ⟨by rw [Prod.ext (Fin.ext h1) (Fin.ext h2)], rfl⟩

/-- An edge list determines its graph. -/
theorem IsEdgeList.graph_eq {G G' : Graph n} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) (h' : IsEdgeList G' es) : G = G' := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [← h.2 e, ← h'.2 e]

/-- Rows preceded by their lengths form a prefix code. -/
theorem rows_prefix :
    ∀ (R R' : List (List ℕ)) (y y' : List ℕ), R.length = R'.length →
      (R.map fun r => r.length :: r).flatten ++ y = (R'.map fun r => r.length :: r).flatten ++ y' →
      R = R' ∧ y = y'
  | [], [], y, y', _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | r :: R, r' :: R', y, y', hl, h => by
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
        List.cons.injEq] at h
      obtain ⟨hlen, h₁⟩ := h
      obtain ⟨rfl, h₂⟩ := List.append_inj h₁ hlen
      obtain ⟨rfl, rfl⟩ := rows_prefix R R' y y' (by simpa using hl) h₂
      exact ⟨rfl, rfl⟩

/-- A row of entries below `n` closed by the delimiter `n` is a prefix code. -/
theorem delim_prefix :
    ∀ (r r' z z' : List ℕ), (∀ v ∈ r, v < n) → (∀ v ∈ r', v < n) →
      r ++ n :: z = r' ++ n :: z' → r = r' ∧ z = z'
  | [], [], z, z', _, _, h => by simpa using h
  | [], v :: r', z, z', _, h', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := h' v (by simp); omega
  | v :: r, [], z, z', hr, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hr v (by simp); omega
  | v :: r, v' :: r', z, z', hr, hr', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h₁⟩ := h
      obtain ⟨rfl, rfl⟩ := delim_prefix r r' z z' (fun u hu => hr u (by simp [hu]))
        (fun u hu => hr' u (by simp [hu])) h₁
      exact ⟨rfl, rfl⟩

/-- Rows closed by the delimiter `n` form a prefix code. -/
theorem rowsDelim_prefix :
    ∀ (R R' : List (List ℕ)) (y y' : List ℕ), R.length = R'.length →
      (∀ r ∈ R, ∀ v ∈ r, v < n) → (∀ r ∈ R', ∀ v ∈ r, v < n) →
      (R.map fun r => r ++ [n]).flatten ++ y = (R'.map fun r => r ++ [n]).flatten ++ y' →
      R = R' ∧ y = y'
  | [], [], y, y', _, _, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | r :: R, r' :: R', y, y', hl, hR, hR', h => by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨rfl, h₁⟩ := delim_prefix r r' _ _ (hR r (by simp)) (hR' r' (by simp)) h
      obtain ⟨rfl, rfl⟩ := rowsDelim_prefix R R' y y' (by simpa using hl)
        (fun s hs => hR s (by simp [hs])) (fun s hs => hR' s (by simp [hs])) h₁
      exact ⟨rfl, rfl⟩

/-- Neighbour rows determine their graph. -/
theorem IsNeighbourRows.graph_eq {G G' : Graph n} {l l' : Fin n → List (Fin n)}
    (h : IsNeighbourRows G l) (h' : IsNeighbourRows G' l')
    (e : (List.ofFn fun i => (l i).map Fin.val) = List.ofFn fun i => (l' i).map Fin.val) :
    G = G' := by
  have e' := List.ofFn_injective e
  ext i v
  have hi : l i = l' i := List.map_injective_iff.2 Fin.val_injective (congrFun e' i)
  rw [← (h i).2 v, ← (h' i).2 v, hi]

/-- The rows of a row presentation, as lists of numbers. -/
def rowWords (l : Fin n → List (Fin n)) : List (List ℕ) := List.ofFn fun i => (l i).map Fin.val

theorem ofFn_rows (l : Fin n → List (Fin n)) :
    (List.ofFn fun i => (l i).length :: (l i).map Fin.val) =
      (rowWords l).map fun r => r.length :: r := by
  simp [rowWords, List.map_ofFn, Function.comp_def]

theorem ofFn_rowsDelimited (l : Fin n → List (Fin n)) :
    (List.ofFn fun i => (l i).map Fin.val ++ [n]) = (rowWords l).map fun r => r ++ [n] := by
  simp [rowWords, List.map_ofFn, Function.comp_def]

theorem lt_of_mem_rowWords (l : Fin n → List (Fin n)) :
    ∀ r ∈ rowWords l, ∀ v ∈ r, v < n := by
  intro r hr v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
  exact u.2

/-- **Unique decoding.** In every grammar, if `x ++ y = x' ++ y'` for presentations `x` of `G`
and `x'` of `G'` on `[n]`, then `x = x'`, `y = y'` and `G = G'`: a presentation is never a
proper prefix of another one, the words after it are determined, and it determines its graph. -/
theorem presents_prefix (fmt : Format) {G G' : Graph n} {x x' y y' : List ℕ}
    (h : Presents fmt n G x) (h' : Presents fmt n G' x') (e : x ++ y = x' ++ y') :
    x = x' ∧ y = y' ∧ G = G' := by
  cases fmt with
  | edges =>
    obtain ⟨es, hes, rfl⟩ := h
    obtain ⟨es', hes', rfl⟩ := h'
    simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := pairWords_marker es es' y y' e
    exact ⟨rfl, rfl, hes.graph_eq hes'⟩
  | edgesCounted =>
    obtain ⟨es, hes, rfl⟩ := h
    obtain ⟨es', hes', rfl⟩ := h'
    simp only [List.cons_append, List.cons.injEq, true_and] at e
    obtain ⟨hl, e⟩ := e
    obtain ⟨hw, rfl⟩ := List.append_inj e (by simp [length_pairWords, hl])
    have : pairWords es ++ n :: [] = pairWords es' ++ n :: [] := by rw [hw]
    obtain ⟨rfl, -⟩ := pairWords_marker es es' [] [] this
    exact ⟨rfl, rfl, hes.graph_eq hes'⟩
  | rows =>
    obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨l', hl', rfl⟩ := h'
    simp only [List.cons_append, List.cons.injEq, true_and] at e
    rw [ofFn_rows, ofFn_rows] at e
    obtain ⟨hE, rfl⟩ := rows_prefix _ _ y y' (by simp [rowWords]) e
    refine ⟨?_, rfl, hl.graph_eq hl' hE⟩
    rw [ofFn_rows, ofFn_rows, hE]
  | rowsDelimited =>
    obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨l', hl', rfl⟩ := h'
    simp only [List.cons_append, List.cons.injEq, true_and] at e
    rw [ofFn_rowsDelimited, ofFn_rowsDelimited] at e
    obtain ⟨hE, rfl⟩ := rowsDelim_prefix _ _ y y' (by simp [rowWords]) (lt_of_mem_rowWords l)
      (lt_of_mem_rowWords l') e
    refine ⟨?_, rfl, hl.graph_eq hl' hE⟩
    rw [ofFn_rowsDelimited, ofFn_rowsDelimited, hE]

/-- The header of a presentation is the order. -/
theorem presents_head (fmt : Format) {G : Graph n} {x : List ℕ}
    (h : Presents fmt n G x) : x.head? = some n := by
  cases fmt <;> obtain ⟨_, _, rfl⟩ := h <;> rfl

/-! ### Sizes -/

/-- The number of words of a presentation of a graph of order `n` with `m` edges. -/
def presLength : Format → ℕ → ℕ → ℕ
  | .edges, _, m => 2 * m + 2
  | .edgesCounted, _, m => 2 * m + 2
  | .rows, n, m => n + 2 * m + 1
  | .rowsDelimited, n, m => n + 2 * m + 1

theorem presLength_le (fmt : Format) (n m : ℕ) : presLength fmt n m ≤ n + 2 * m + 2 := by
  cases fmt <;> simp only [presLength] <;> omega

theorem sum_length_rowWords {G : Graph n} {l : Fin n → List (Fin n)}
    (h : IsNeighbourRows G l) : ((rowWords l).map List.length).sum = 2 * edgeCount G := by
  rw [← h.sum_length, rowWords, List.map_ofFn, List.sum_ofFn]
  simp

/-- The length of a presentation. -/
theorem length_of_presents (fmt : Format) {G : Graph n} {x : List ℕ}
    (h : Presents fmt n G x) : x.length = presLength fmt n (edgeCount G) := by
  cases fmt with
  | edges =>
    obtain ⟨es, hes, rfl⟩ := h
    simp [presLength, length_pairWords, hes.length_eq]
  | edgesCounted =>
    obtain ⟨es, hes, rfl⟩ := h
    simp [presLength, length_pairWords, hes.length_eq]
  | rows =>
    obtain ⟨l, hl, rfl⟩ := h
    have := sum_length_rowWords hl
    rw [ofFn_rows]
    simp only [List.length_cons, List.length_flatten, List.map_map, presLength]
    have e : ((rowWords l).map (List.length ∘ fun r : List ℕ => r.length :: r)).sum =
        ((rowWords l).map List.length).sum + (rowWords l).length := by
      simp only [Function.comp_def, List.length_cons]
      induction rowWords l <;> simp_all; ring
    rw [e, this]; simp [rowWords]; ring
  | rowsDelimited =>
    obtain ⟨l, hl, rfl⟩ := h
    have := sum_length_rowWords hl
    rw [ofFn_rowsDelimited]
    simp only [List.length_cons, List.length_flatten, List.map_map, presLength]
    have e : ((rowWords l).map (List.length ∘ fun r : List ℕ => r ++ [n])).sum =
        ((rowWords l).map List.length).sum + (rowWords l).length := by
      simp only [Function.comp_def, List.length_append, List.length_singleton]
      induction rowWords l <;> simp_all; ring
    rw [e, this]; simp [rowWords]; ring

/-- A presentation has at most `n + 2 |E(G)| + 2` words. -/
theorem length_le_of_presents (fmt : Format) {G : Graph n} {x : List ℕ}
    (h : Presents fmt n G x) : x.length ≤ n + 2 * edgeCount G + 2 :=
  (length_of_presents fmt h).trans_le (presLength_le fmt n _)

theorem pairWords_le {es : List (Fin n × Fin n)} : ∀ v ∈ pairWords es, v < n := by
  intro v hv
  simp only [pairWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨e, -, rfl | rfl⟩ := hv
  exacts [e.1.2, e.2.2]

/-- Every word of a presentation is at most `n` or is the number of edges. -/
theorem presents_le (fmt : Format) {G : Graph n} {x : List ℕ} (h : Presents fmt n G x) :
    ∀ v ∈ x, v ≤ n ∨ v = edgeCount G := by
  cases fmt with
  | edges =>
    obtain ⟨es, hes, rfl⟩ := h
    intro v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact Or.inl le_rfl
    · exact Or.inl (pairWords_le v hv).le
    · exact Or.inl le_rfl
  | edgesCounted =>
    obtain ⟨es, hes, rfl⟩ := h
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact Or.inl le_rfl
    · exact Or.inr hes.length_eq
    · exact Or.inl (pairWords_le v hv).le
  | rows =>
    obtain ⟨l, hl, rfl⟩ := h
    intro v hv
    simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with rfl | ⟨_, ⟨i, rfl⟩, hv⟩
    · exact Or.inl le_rfl
    · simp only [List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨u, -, rfl⟩
      · exact Or.inl (hl.length_lt i).le
      · exact Or.inl u.2.le
  | rowsDelimited =>
    obtain ⟨l, hl, rfl⟩ := h
    intro v hv
    simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with rfl | ⟨_, ⟨i, rfl⟩, hv⟩
    · exact Or.inl le_rfl
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hv
      rcases hv with ⟨u, -, rfl⟩ | rfl
      · exact Or.inl u.2.le
      · exact Or.inl le_rfl

/-- Every word of a presentation is at most `n² + n`. -/
theorem presents_le_sq (fmt : Format) {G : Graph n} {x : List ℕ} (h : Presents fmt n G x) :
    ∀ v ∈ x, v ≤ n * n + n := by
  intro v hv
  have := edgeCount_le_sq G
  rcases presents_le fmt h v hv with h1 | h1 <;> nlinarith

/-- Every word of a presentation is a word of `wordSize κ n` bits once `κ ≥ 2`. -/
theorem presents_lt_two_pow (fmt : Format) {κ : ℕ} (hκ : 2 ≤ κ) {G : Graph n} {x : List ℕ}
    (h : Presents fmt n G x) : ∀ v ∈ x, v < 2 ^ wordSize κ n := by
  intro v hv
  refine lt_two_pow_wordSize_of_lt_sq hκ ?_
  have := presents_le_sq fmt h v hv
  nlinarith

/-! ### Invariance of the running time -/

variable {fmt : Format} {κ : ℕ} {P : Program}

/-- `T(G, H)` depends only on the isomorphism class of `G`. -/
theorem time_congr {G₁ G₂ H : Graph n} (e : G₁ ≃g G₂) :
    Time fmt κ P G₁ H = Time fmt κ P G₂ H := by
  unfold Time
  refine iSup_congr fun G' => ?_
  exact iSup_congr_Prop ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩ fun _ => rfl

/-- `T(G, H)` depends only on the isomorphism class of `H`. -/
theorem time_congr_right {G H₁ H₂ : Graph n} (e : H₁ ≃g H₂) :
    Time fmt κ P G H₁ = Time fmt κ P G H₂ := by
  unfold Time
  refine iSup_congr fun G' => iSup_congr fun _ => iSup_congr fun H' => ?_
  exact iSup_congr_Prop ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩ fun _ => rfl

/-- `T(G)` depends only on the isomorphism class of `G`. -/
theorem timeSup_congr {G₁ G₂ : Graph n} (e : G₁ ≃g G₂) :
    TimeSup fmt κ P G₁ = TimeSup fmt κ P G₂ :=
  iSup_congr fun _ => time_congr e

/-! ### The empty program -/

theorem edgeWords_ne_nil (K : Graph n) : edgeWords K ≠ [] := by
  intro h
  have := congrArg List.length h
  unfold edgeWords at this
  simp at this

/-- The empty program is not exact: the required output is never empty. -/
theorem not_exact_nil (fmt : Format) (κ : ℕ) : ¬ Exact fmt κ [] := by
  rintro ⟨canon, -, h⟩
  obtain ⟨x, hx⟩ := exists_presents fmt (⊥ : Graph 0)
  let g : Garbage (wordSize κ 0) := Classical.arbitrary _
  obtain ⟨t, s, hh, π, hout⟩ := h 0 ⊥ ⊥ x x hx hx g
  have h0 : HaltsIn (wordSize κ 0) [] (init (wordSize κ 0) (x ++ x) g) 0
      (init (wordSize κ 0) (x ++ x) g) := ⟨.refl _, by simp [Halted]⟩
  obtain ⟨-, rfl⟩ := h0.unique hh
  rcases hout with ⟨-, ho⟩ | ⟨σ, ho⟩
  · have := congrArg List.length ho
    simp [init] at this
  · have := congrArg List.length ho
    simp [init] at this

end GraphLinear.Input
