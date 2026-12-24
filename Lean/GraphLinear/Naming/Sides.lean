import GraphLinear.Naming.Names
import GraphLinear.Residual.Basic

/-!
# The two sides of the naming (definitions and sizes)

anchors def::sides = Algorithm name. The vertices are split by the parity of their degree into
`V_0`, `V_1`; both must have at least `n / 4` vertices. Inside each side `S = V_i`, of order
`N = |S|`, only the induced graph is used: `A`, `B` are the vertices of even and odd degree in
`G[S]`; the cells of `B` are the classes of the degree in `G[B]`, and `B₀` is the shortest prefix
of them reaching `N / 32` vertices; the cells of `A` are the classes of the number of neighbours
in `B₀`, `R` is the shortest prefix of them reaching `N / 32` vertices, `W = A ∖ R` and `P` is the
list of the remaining cells. The names `K_i` are `Batches(G, W, P, N)`. The result is the
residual input with the names `K₀` followed by `K₁` and the side as colour.

This module defines `sides` and its parts and proves the sizes of def::sides: when the tests
pass, `|B₀|, |R| ≥ N/32`, `|W|, |B₁| ≥ N/16`, and `(W, P)` satisfies `Reservoir` with `N = |S|`
(`side_reservoir`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-! ### Definitions (anchors def::sides = Algorithm name) -/

/-- The side of a vertex: the parity of its degree. -/
noncomputable def sideOf (G : Graph n) (v : Fin n) : ℕ := deg G v % 2

/-- `V_i`: the vertices of side `i`. -/
noncomputable def sideSet (G : Graph n) (i : ℕ) : Finset (Fin n) :=
  univ.filter fun v => sideOf G v = i

/-- def::sides, first test: `|V_0|, |V_1| ≥ n / 4`. -/
def OuterOK (G : Graph n) : Prop := n ≤ 4 * min #(sideSet G 0) #(sideSet G 1)

/-- The classes of `key` on `X` in increasing order of the key. -/
def keyCells (key : Fin n → ℕ) (X : Finset (Fin n)) : Cells n :=
  ((X.image key).sort (· ≤ ·)).map fun k => X.filter (key · = k)

/-- `A`: the vertices of the side `S` of even degree in `G[S]`. -/
noncomputable def sideA (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => Even (nbrCount G S v)

/-- `B`: the vertices of the side `S` of odd degree in `G[S]`. -/
noncomputable def sideB (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => ¬ Even (nbrCount G S v)

/-- The cells of `B`: the classes of the degree in `G[B]`, by increasing degree. -/
noncomputable def cellsB (G : Graph n) (S : Finset (Fin n)) : Cells n :=
  keyCells (nbrCount G (sideB G S)) (sideB G S)

/-- `B₀`: the shortest prefix of the cells of `B` reaching `N / 32` vertices, `N = |S|`. -/
noncomputable def sideB₀ (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  verts (reach #S 32 (cellsB G S) 0)

/-- `B₁ = B ∖ B₀` (not read by the procedure; reserved for the tree of anchors lem::success). -/
noncomputable def sideB₁ (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  sideB G S \ sideB₀ G S

/-- The cells of `A`: the classes of the number of neighbours in `B₀`, increasing. -/
noncomputable def cellsA (G : Graph n) (S : Finset (Fin n)) : Cells n :=
  keyCells (nbrCount G (sideB₀ G S)) (sideA G S)

/-- `R`: the shortest prefix of the cells of `A` reaching `N / 32` vertices. -/
noncomputable def sideR (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  verts (reach #S 32 (cellsA G S) 0)

/-- `P`: the remaining ordered cells of `A`. -/
noncomputable def sideP (G : Graph n) (S : Finset (Fin n)) : Cells n :=
  (cellsA G S).drop (reach #S 32 (cellsA G S) 0).length

/-- `W = A ∖ R`. -/
noncomputable def sideW (G : Graph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  sideA G S \ sideR G S

/-- def::sides, the inner size test: `|A|, |B| ≥ N / 10`. -/
def SizesOK (G : Graph n) (S : Finset (Fin n)) : Prop :=
  #S ≤ 10 * min #(sideA G S) #(sideB G S)

/-- def::sides, the cell tests: every cell of both rankings has at most `2^(-r₀) N` vertices. -/
def CellsOK (G : Graph n) (S : Finset (Fin n)) : Prop :=
  (∀ C ∈ cellsB G S, 2 ^ r₀ * #C ≤ #S) ∧ ∀ C ∈ cellsA G S, 2 ^ r₀ * #C ≤ #S

/-- The names `K_i` of one side `S = V_i`, `N = |S|`: decline on a failed size or cell test,
otherwise `Batches(G, W, P, N)`. (The Algorithm tests the cells of `B` before it forms `B₀`; the
outcome is the same function.) Reads only `G[S]`. -/
noncomputable def sideNames (G : Graph n) (S : Finset (Fin n)) : Option (List (Fin n)) :=
  if SizesOK G S ∧ CellsOK G S then batches G (sideW G S) (sideP G S) #S else none

/-- **`Name(G)`** (Algorithm name; def::sides): decline unless both sides have at least `n / 4`
vertices and both sides return names; otherwise the residual input with the names `K₀` followed
by `K₁` and the side as colour. Then `J = Residual.restGraph G I` on `Residual.rest I`, and the
initial colours of `J` are `Residual.sigRank G I` (rank of the side and the sorted list of the
names of the named neighbours, by length and then lexicographically). -/
noncomputable def sides (G : Graph n) : Option (Residual.Input n) :=
  if OuterOK G then
    (sideNames G (sideSet G 0)).bind fun K₀ =>
      (sideNames G (sideSet G 1)).map fun K₁ => ⟨K₀ ++ K₁, sideOf G⟩
  else none

/-! ### Rankings by a key -/

theorem mem_keyCells {key : Fin n → ℕ} {X C : Finset (Fin n)} :
    C ∈ keyCells key X ↔ ∃ x ∈ X, C = X.filter (key · = key x) := by
  unfold keyCells
  simp only [List.mem_map, mem_sort, mem_image]
  constructor
  · rintro ⟨k, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem keyCells_pairwise_disjoint (key : Fin n → ℕ) (X : Finset (Fin n)) :
    (keyCells key X).Pairwise Disjoint := by
  unfold keyCells
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (Finset.sort_nodup _ _)
  intro k k' hk
  rw [disjoint_left]
  intro v hv hv'
  rw [mem_filter] at hv hv'
  exact hk (hv.2.symm.trans hv'.2)

theorem verts_keyCells (key : Fin n → ℕ) (X : Finset (Fin n)) : verts (keyCells key X) = X := by
  ext v
  rw [mem_verts]
  constructor
  · rintro ⟨C, hC, hv⟩
    obtain ⟨x, -, rfl⟩ := mem_keyCells.1 hC
    exact (mem_filter.1 hv).1
  · intro hv
    exact ⟨_, mem_keyCells.2 ⟨v, hv, rfl⟩, mem_filter.2 ⟨hv, rfl⟩⟩

theorem keyCells_congr {key key' : Fin n → ℕ} {X : Finset (Fin n)}
    (h : ∀ x ∈ X, key x = key' x) : keyCells key X = keyCells key' X := by
  unfold keyCells
  have hi : X.image key = X.image key' := image_congr fun x hx => h x (mem_coe.1 hx)
  rw [hi]
  refine List.map_congr_left fun k _ => ?_
  exact filter_congr fun x hx => by rw [h x hx]

/-- Ranking a relabelled set by the relabelled key relabels the classes. -/
theorem keyCells_map (σ : Equiv.Perm (Fin n)) (key : Fin n → ℕ) (X : Finset (Fin n)) :
    keyCells (fun v => key (σ⁻¹ v)) (X.map σ.toEmbedding) = mapCells σ (keyCells key X) := by
  unfold keyCells
  have hi : ((X.map σ.toEmbedding).image fun v => key (σ⁻¹ v)) = X.image key := by
    rw [map_eq_image, image_image]
    exact image_congr fun x _ => by simp
  rw [hi]
  refine (List.map_congr_left fun k _ => ?_).trans
    (List.map_map (g := Finset.map σ.toEmbedding)).symm
  ext v
  simp only [Function.comp_apply, mem_filter, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, by simpa using h⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, by simpa using h⟩

/-- The classes of a key are nonempty. -/
theorem keyCells_nonempty {key : Fin n → ℕ} {X C : Finset (Fin n)} (hC : C ∈ keyCells key X) :
    C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_keyCells.1 hC
  exact ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩

/-- The cells after a prefix of an ordered partition cover the rest. -/
theorem verts_drop_of_prefix {Q pre : Cells n} (hQ : Q.Pairwise Disjoint) (hpre : pre <+: Q) :
    verts (Q.drop pre.length) = verts Q \ verts pre := by
  have e := List.prefix_iff_eq_append.1 hpre
  have hQ' : (pre ++ Q.drop pre.length).Pairwise Disjoint := by
    rw [e]
    exact hQ
  have hd : Disjoint (verts pre) (verts (Q.drop pre.length)) := by
    rw [List.pairwise_append] at hQ'
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
    obtain ⟨D, hD, hvD⟩ := mem_verts.1 hv'
    exact disjoint_left.1 (hQ'.2.2 C hC D hD) hvC hvD
  have hv : verts Q = verts pre ∪ verts (Q.drop pre.length) := by
    conv_lhs => rw [← e]
    exact groupUnion_append _ _
  rw [hv, union_sdiff_cancel_left hd]

/-- A prefix by the size rule reaches its target when the whole ordered partition does. -/
theorem card_reach_ge {N m : ℕ} {Q : Cells n} (hQ : Q.Pairwise Disjoint)
    (h : N ≤ m * #(verts Q)) : N ≤ m * #(verts (reach N m Q 0)) := by
  have hpre := reach_prefix N m Q 0
  have h1 : #(verts (reach N m Q 0)) = size (reach N m Q 0) :=
    card_groupUnion (List.Pairwise.sublist hpre.sublist hQ)
  have h2 : #(verts Q) = size Q := card_groupUnion hQ
  rw [h1]
  rw [h2] at h
  simpa using le_reach (acc := 0) (by simpa using h)

/-- def::sides (`1/10 - 1/32 - 2^(-r₀) > 1/16`): removing the prefix reaching `N/32` from an
ordered partition of at least `N/10` vertices into cells of size at most `2^(-r₀) N` leaves at
least `N/16` vertices. -/
theorem card_sdiff_reach_ge {N : ℕ} {Q : Cells n} {X : Finset (Fin n)}
    (hQ : Q.Pairwise Disjoint) (hX : verts Q = X) (hcell : ∀ C ∈ Q, 2 ^ r₀ * #C ≤ N)
    (hsize : N ≤ 10 * #X) : N ≤ 16 * #(X \ verts (reach N 32 Q 0)) := by
  have hpre := reach_prefix N 32 Q 0
  have hsub : verts (reach N 32 Q 0) ⊆ X := by
    rw [← hX]
    intro v hv
    obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
    exact mem_verts.2 ⟨C, hpre.subset hC, hvC⟩
  have hcard := card_sdiff_add_card_eq_card hsub
  have h14 : 2 ^ 14 ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by norm_num) (by norm_num [r₀])
  have hR : 32 * #(verts (reach N 32 Q 0)) ≤ N + N / 512 := by
    have h1 : #(verts (reach N 32 Q 0)) = size (reach N 32 Q 0) :=
      card_groupUnion (List.Pairwise.sublist hpre.sublist hQ)
    rw [h1]
    refine reach_le fun C hC => ?_
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 32 * #C * 512 = 2 ^ 14 * #C := by ring
      _ ≤ 2 ^ r₀ * #C := Nat.mul_le_mul_right _ h14
      _ ≤ N := hcell C hC
  omega

/-- The two sides are disjoint. -/
theorem disjoint_sideSet (G : Graph n) : Disjoint (sideSet G 0) (sideSet G 1) := by
  rw [disjoint_left]
  intro v hv hv'
  rw [sideSet, mem_filter] at hv hv'
  have h := hv.2.symm.trans hv'.2
  omega

/-- The two sides cover the vertices. -/
theorem sideSet_union (G : Graph n) : sideSet G 0 ∪ sideSet G 1 = univ := by
  ext v
  simp only [sideSet, mem_union, mem_filter, mem_univ, true_and, iff_true]
  unfold sideOf
  omega

/-- The two sides partition the vertices. -/
theorem card_sideSet_add (G : Graph n) : #(sideSet G 0) + #(sideSet G 1) = n := by
  rw [← card_union_of_disjoint (disjoint_sideSet G), sideSet_union, card_univ, Fintype.card_fin]

theorem sideSet_subset_card (G : Graph n) (i : ℕ) : #(sideSet G i) ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-! ### The sizes of def::sides -/

/-- `A` and `B` cover the side. -/
theorem sideA_union_sideB (G : Graph n) (S : Finset (Fin n)) : sideA G S ∪ sideB G S = S := by
  ext v
  simp only [sideA, sideB, mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases he : Even (nbrCount G S v)
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr ⟨h, he⟩

/-- `A` and `B` are disjoint. -/
theorem disjoint_sideA_sideB (G : Graph n) (S : Finset (Fin n)) :
    Disjoint (sideA G S) (sideB G S) := by
  rw [disjoint_left]
  intro v hv hv'
  rw [sideA, mem_filter] at hv
  rw [sideB, mem_filter] at hv'
  exact hv'.2 hv.2

theorem sideW_subset (G : Graph n) (S : Finset (Fin n)) : sideW G S ⊆ S := by
  intro v hv
  rw [sideW, mem_sdiff, sideA, mem_filter] at hv
  exact hv.1.1

/-- The cells `P` are an ordered partition of `W`. -/
theorem verts_sideP (G : Graph n) (S : Finset (Fin n)) : verts (sideP G S) = sideW G S := by
  have hd : (cellsA G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  have hv : verts (cellsA G S) = sideA G S := verts_keyCells _ _
  rw [sideP, sideW, sideR, verts_drop_of_prefix hd (reach_prefix _ _ _ _), hv]

theorem sideP_pairwise_disjoint (G : Graph n) (S : Finset (Fin n)) :
    (sideP G S).Pairwise Disjoint := by
  have hd : (cellsA G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  exact List.Pairwise.sublist (List.drop_sublist _ _) hd

/-- def::sides: `B₀` reaches `N/32` vertices when the size test passes. -/
theorem card_sideB₀_ge {G : Graph n} {S : Finset (Fin n)} (h : SizesOK G S) :
    #S ≤ 32 * #(sideB₀ G S) := by
  have hd : (cellsB G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  have hv : verts (cellsB G S) = sideB G S := verts_keyCells _ _
  refine card_reach_ge hd ?_
  rw [hv]
  have h1 : #S ≤ 10 * min #(sideA G S) #(sideB G S) := h
  have h2 := min_le_right #(sideA G S) #(sideB G S)
  omega

/-- def::sides: `R` reaches `N/32` vertices when the size test passes. -/
theorem card_sideR_ge {G : Graph n} {S : Finset (Fin n)} (h : SizesOK G S) :
    #S ≤ 32 * #(sideR G S) := by
  have hd : (cellsA G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  have hv : verts (cellsA G S) = sideA G S := verts_keyCells _ _
  refine card_reach_ge hd ?_
  rw [hv]
  have h1 : #S ≤ 10 * min #(sideA G S) #(sideB G S) := h
  have h2 := min_le_left #(sideA G S) #(sideB G S)
  omega

/-- def::sides ("so `|W|, |B₁| ≥ N/16`", since `1/10 - 1/32 - 2^(-r₀) > 1/16`). -/
theorem card_sideW_ge {G : Graph n} {S : Finset (Fin n)} (h : SizesOK G S) (hc : CellsOK G S) :
    #S ≤ 16 * #(sideW G S) := by
  have hd : (cellsA G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  have hv : verts (cellsA G S) = sideA G S := verts_keyCells _ _
  have h1 : #S ≤ 10 * min #(sideA G S) #(sideB G S) := h
  have h2 := min_le_left #(sideA G S) #(sideB G S)
  exact card_sdiff_reach_ge hd hv hc.2 (by omega)

/-- def::sides: `|B₁| ≥ N/16` when the tests pass. -/
theorem card_sideB₁_ge {G : Graph n} {S : Finset (Fin n)} (h : SizesOK G S)
    (hc : CellsOK G S) : #S ≤ 16 * #(sideB₁ G S) := by
  have hd : (cellsB G S).Pairwise Disjoint := keyCells_pairwise_disjoint _ _
  have hv : verts (cellsB G S) = sideB G S := verts_keyCells _ _
  have h1 : #S ≤ 10 * min #(sideA G S) #(sideB G S) := h
  have h2 := min_le_right #(sideA G S) #(sideB G S)
  exact card_sdiff_reach_ge hd hv hc.1 (by omega)

/-- **def::sides delivers def::reservoir** (deterministic part): when the size and cell tests
pass, `(W, P)` with `N = |S|` satisfies the hypotheses of the naming procedure. -/
theorem side_reservoir {G : Graph n} {S : Finset (Fin n)} (h : SizesOK G S) (hc : CellsOK G S) :
    Reservoir #S (sideW G S) (sideP G S) := by
  refine ⟨card_sideW_ge h hc, card_le_card (sideW_subset G S), verts_sideP G S,
    sideP_pairwise_disjoint G S, fun C hC => ?_⟩
  exact hc.2 C (List.mem_of_mem_drop hC)

/-- anchors lem::success (deterministic part): a failed cell test gives an oversized
class of one degree: more than `2^(-r₀) N` vertices of `B` with one degree in `G[B]`, or of `A`
with one number of neighbours in `B₀`. -/
theorem not_cellsOK {G : Graph n} {S : Finset (Fin n)} (h : ¬ CellsOK G S) :
    (∃ k, #S < 2 ^ r₀ * #((sideB G S).filter fun v => nbrCount G (sideB G S) v = k)) ∨
      ∃ k, #S < 2 ^ r₀ * #((sideA G S).filter fun v => nbrCount G (sideB₀ G S) v = k) := by
  by_contra hc
  rw [not_or] at hc
  refine h ⟨fun C hC => ?_, fun C hC => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_keyCells.1 hC
    exact not_lt.1 fun hlt => hc.1 ⟨_, hlt⟩
  · obtain ⟨x, -, rfl⟩ := mem_keyCells.1 hC
    exact not_lt.1 fun hlt => hc.2 ⟨_, hlt⟩

end GraphLinear.Naming
