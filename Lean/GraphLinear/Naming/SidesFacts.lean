import GraphLinear.Naming.Sides
import GraphLinear.Components.Comps

/-!
# The two sides of the naming: locality, outcome and invariance

anchors def::sides, the deterministic facts about `sides G`:

* locality: `A`, `B` are determined by the parities of the degrees inside the side, the cells of
  `B` by `G[B]`, the cells of `A` by the pairs between `A` and `B₀` (`sideA_congr`,
  `cellsB_congr`, `cellsA_congr`); the names of a side by its induced graph
  (`sideNames_congr`, `sideNames_determinedBy`); the outcome by the degree parities and the two
  induced graphs (`sides_congr`);
* the outcome: the decline event (`sides_eq_none_iff`, `sides_eq_none_of_lt` for
  `n < 2^262160`), the names are distinct, listed side by side, and at least `η n` of them are
  returned, at least `η n / 4` on each side (`sides_names_nodup`, `sides_names_side`,
  `sides_names_card`); equal initial colours on the unnamed vertices mean the same side and the
  same neighbours among the names (`sides_sigRank_eq_iff`);
* invariance: `sides (σ • G) = (sides G).map (σ • ·)` (`sides_smul`) and the decline is an
  isomorphism invariant (`sides_eq_none_iso`).
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-! ### Locality (def::sides: "use only the induced graph"; the exposure order of lem::success) -/

/-- `A` and `B` are determined by the parities of the degrees inside `S`. -/
theorem sideA_congr {G G' : Graph n} {S : Finset (Fin n)}
    (h : ∀ v ∈ S, (Even (nbrCount G S v) ↔ Even (nbrCount G' S v))) :
    sideA G S = sideA G' S ∧ sideB G S = sideB G' S := by
  constructor
  · exact filter_congr h
  · exact filter_congr fun v hv => not_congr (h v hv)

/-- The cells of `B` (hence `B₀`, `B₁`) are determined by `B` and `G[B]`. -/
theorem cellsB_congr {G G' : Graph n} {S : Finset (Fin n)} (hB : sideB G S = sideB G' S)
    (h : ∀ a ∈ sideB G S, ∀ b ∈ sideB G S, (G.Adj a b ↔ G'.Adj a b)) :
    cellsB G S = cellsB G' S := by
  unfold cellsB
  rw [← hB]
  exact keyCells_congr fun x hx => Cells.nbrCount_congr fun y hy => h x hx y hy

/-- The cells of `A` (hence `R`, `W`, `P`) are determined by `A`, `B₀` and the pairs between
`A` and `B₀`. -/
theorem cellsA_congr {G G' : Graph n} {S : Finset (Fin n)} (hA : sideA G S = sideA G' S)
    (hB : sideB₀ G S = sideB₀ G' S)
    (h : ∀ a ∈ sideA G S, ∀ b ∈ sideB₀ G S, (G.Adj a b ↔ G'.Adj a b)) :
    cellsA G S = cellsA G' S := by
  unfold cellsA
  rw [← hA, ← hB]
  exact keyCells_congr fun x hx => Cells.nbrCount_congr fun y hy => h x hx y hy

/-- def::sides: the names of a side depend only on its induced graph. -/
theorem sideNames_congr {G G' : Graph n} {S : Finset (Fin n)}
    (h : ∀ a ∈ S, ∀ b ∈ S, (G.Adj a b ↔ G'.Adj a b)) : sideNames G S = sideNames G' S := by
  have hAB := sideA_congr (G := G) (G' := G') (S := S) fun v hv => by
    rw [Cells.nbrCount_congr fun x hx => h v hv x hx]
  have hBS : sideB G S ⊆ S := filter_subset _ _
  have hAS : sideA G S ⊆ S := filter_subset _ _
  have hcB : cellsB G S = cellsB G' S :=
    cellsB_congr hAB.2 fun a ha b hb => h a (hBS ha) b (hBS hb)
  have hB₀ : sideB₀ G S = sideB₀ G' S := by rw [sideB₀, sideB₀, hcB]
  have hB₀S : sideB₀ G S ⊆ S := by
    intro v hv
    rw [sideB₀] at hv
    obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
    have h1 : v ∈ verts (cellsB G S) :=
      mem_verts.2 ⟨C, (reach_prefix _ _ _ _).subset hC, hvC⟩
    rw [cellsB, verts_keyCells] at h1
    exact hBS h1
  have hcA : cellsA G S = cellsA G' S :=
    cellsA_congr hAB.1 hB₀ fun a ha b hb => h a (hAS ha) b (hB₀S hb)
  have hR : sideR G S = sideR G' S := by rw [sideR, sideR, hcA]
  have hP : sideP G S = sideP G' S := by rw [sideP, sideP, hcA]
  have hW : sideW G S = sideW G' S := by rw [sideW, sideW, hAB.1, hR]
  have hS1 : SizesOK G S ↔ SizesOK G' S := by rw [SizesOK, SizesOK, hAB.1, hAB.2]
  have hC1 : CellsOK G S ↔ CellsOK G' S := by rw [CellsOK, CellsOK, hcA, hcB]
  have hb : batches G (sideW G S) (sideP G S) #S = batches G' (sideW G' S) (sideP G' S) #S := by
    rw [← hW, ← hP]
    refine batches_congr #S ?_ fun a ha b hb => h a (sideW_subset G S ha) b (sideW_subset G S hb)
    intro C hC
    rw [← verts_sideP]
    intro v hv
    exact mem_verts.2 ⟨C, hC, hv⟩
  unfold sideNames
  rw [hb]
  by_cases hs : SizesOK G S ∧ CellsOK G S
  · have hs' : SizesOK G' S ∧ CellsOK G' S := ⟨hS1.1 hs.1, hC1.1 hs.2⟩
    simp only [hs.1, hs.2, hs'.1, hs'.2, and_self, ↓reduceIte]
  · have hs' : ¬ (SizesOK G' S ∧ CellsOK G' S) := fun hc => hs ⟨hS1.2 hc.1, hC1.2 hc.2⟩
    simp only [hs, hs', ↓reduceIte]

/-- def::sides ("two induced graphs"): the names of a side computed in `G[S]`. -/
theorem sideNames_inducedOn (G : Graph n) (S : Finset (Fin n)) :
    sideNames (Components.inducedOn G S) S = sideNames G S := by
  refine sideNames_congr fun a ha b hb => ?_
  rw [Components.inducedOn, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.1
    · exact h.1.symm
  · intro h
    exact ⟨h.ne, Or.inl ⟨h, ha, hb⟩⟩

/-- prop::transfer: the outcome of the naming is determined by the degree parities
and the two induced graphs; the crossing pairs enter only through the parities. -/
theorem sides_congr {G G' : Graph n} (hs : ∀ v, sideOf G v = sideOf G' v)
    (h : ∀ a b, sideOf G a = sideOf G b → (G.Adj a b ↔ G'.Adj a b)) : sides G = sides G' := by
  have hset : ∀ i, sideSet G i = sideSet G' i := fun i => by
    unfold sideSet
    exact filter_congr fun v _ => by rw [hs v]
  have hn : ∀ i, sideNames G (sideSet G i) = sideNames G' (sideSet G' i) := fun i => by
    rw [← hset i]
    refine sideNames_congr fun a ha b hb => h a b ?_
    rw [sideSet, mem_filter] at ha hb
    rw [ha.2, hb.2]
  have hcol : sideOf G = sideOf G' := funext hs
  have ho : OuterOK G ↔ OuterOK G' := by rw [OuterOK, OuterOK, hset 0, hset 1]
  unfold sides
  rw [hn 0, hn 1, hcol]
  by_cases h1 : OuterOK G
  · simp only [h1, ho.1 h1, ↓reduceIte]
  · have h1' : ¬ OuterOK G' := fun hc => h1 (ho.2 hc)
    simp only [h1, h1', ↓reduceIte]

/-- def::sides ("two induced graphs"): the names of a side are determined by the block of the
pairs inside the side. -/
theorem sideNames_determinedBy (S : Finset (Fin n)) :
    DeterminedBy (crossBlock S S) fun G : Graph n => sideNames G S := by
  intro G H hGH
  exact sideNames_congr fun a ha b hb => Names.adj_iff_of_inf_crossBlock hGH ha hb

/-! ### The outcome of def::sides -/

theorem sideNames_eq_some_iff {G : Graph n} {S : Finset (Fin n)} {K : List (Fin n)} :
    sideNames G S = some K ↔
      SizesOK G S ∧ CellsOK G S ∧ batches G (sideW G S) (sideP G S) #S = some K := by
  unfold sideNames
  split_ifs with h1
  · simp [h1.1, h1.2]
  · constructor
    · intro h
      cases h
    · rintro ⟨h2, h3, -⟩
      exact absurd ⟨h2, h3⟩ h1

/-- The names of a side are distinct vertices of `W`, at least `η |S|` of them. -/
theorem sideNames_spec {G : Graph n} {S : Finset (Fin n)} {K : List (Fin n)}
    (h : sideNames G S = some K) :
    K.Nodup ∧ (∀ x ∈ K, x ∈ sideW G S) ∧ #S ≤ etaInv * K.length := by
  obtain ⟨h1, h2, h3⟩ := sideNames_eq_some_iff.1 h
  exact batches_spec (side_reservoir h1 h2) h3

theorem sides_eq_some_iff {G : Graph n} {I : Residual.Input n} :
    sides G = some I ↔ OuterOK G ∧ ∃ K₀ K₁, sideNames G (sideSet G 0) = some K₀ ∧
      sideNames G (sideSet G 1) = some K₁ ∧ I = ⟨K₀ ++ K₁, sideOf G⟩ := by
  unfold sides
  split_ifs with h1
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, h1, true_and]
    constructor
    · rintro ⟨K₀, h0, K₁, h1', rfl⟩
      exact ⟨K₀, K₁, h0, h1', rfl⟩
    · rintro ⟨K₀, K₁, h0, h1', rfl⟩
      exact ⟨K₀, h0, K₁, h1', rfl⟩
  · simp [h1]

/-- **The decline event of def::sides**: an outer size test, an inner size test, a cell test or
the naming procedure of a side (anchors lem::parities bounds the first two, lem::success the
others). -/
theorem sides_eq_none_iff {G : Graph n} :
    sides G = none ↔ ¬ OuterOK G ∨ ∃ i < 2, ¬ SizesOK G (sideSet G i) ∨
      ¬ CellsOK G (sideSet G i) ∨
      batches G (sideW G (sideSet G i)) (sideP G (sideSet G i)) #(sideSet G i) = none := by
  have key : ∀ S, sideNames G S = none ↔ ¬ SizesOK G S ∨ ¬ CellsOK G S ∨
      batches G (sideW G S) (sideP G S) #S = none := by
    intro S
    unfold sideNames
    split_ifs with h2
    · simp [h2.1, h2.2]
    · simp only [true_iff]
      by_contra hc
      have hc' := not_or.1 hc
      exact h2 ⟨not_not.1 hc'.1, not_not.1 (not_or.1 hc'.2).1⟩
  unfold sides
  by_cases h1 : OuterOK G
  · simp only [h1, ↓reduceIte, not_true_eq_false, false_or]
    constructor
    · intro h
      by_cases h0 : sideNames G (sideSet G 0) = none
      · exact ⟨0, by norm_num, (key _).1 h0⟩
      · refine ⟨1, by norm_num, (key _).1 ?_⟩
        obtain ⟨K₀, hK⟩ := Option.ne_none_iff_exists'.1 h0
        rw [hK] at h
        simpa using h
    · rintro ⟨i, hi, h⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · rw [(key _).2 h]
        rfl
      · rw [(key _).2 h]
        cases sideNames G (sideSet G 0) <;> rfl
  · simp [h1]

/-- def::sides (the output): the names are distinct. -/
theorem sides_names_nodup {G : Graph n} {I : Residual.Input n} (h : sides G = some I) :
    I.names.Nodup := by
  obtain ⟨-, K₀, K₁, h0, h1, rfl⟩ := sides_eq_some_iff.1 h
  obtain ⟨hn0, hw0, -⟩ := sideNames_spec h0
  obtain ⟨hn1, hw1, -⟩ := sideNames_spec h1
  refine List.Nodup.append hn0 hn1 fun x hx hx' => ?_
  have a0 := sideW_subset G _ (hw0 x hx)
  have a1 := sideW_subset G _ (hw1 x hx')
  rw [sideSet, mem_filter] at a0 a1
  have h2 := a0.2.symm.trans a1.2
  omega

/-- def::sides (the output): the colour handed to the phases is the side. -/
theorem sides_col {G : Graph n} {I : Residual.Input n} (h : sides G = some I) :
    I.col = sideOf G := by
  obtain ⟨-, K₀, K₁, -, -, rfl⟩ := sides_eq_some_iff.1 h
  rfl

/-- anchors lem::success ("on success `|K_i| ≥ η |V_i| ≥ η n / 4`"), deterministic part: each
side has at least `η n / 4` names among its vertices, so there are at least `η n` names. -/
theorem sides_names_card {G : Graph n} {I : Residual.Input n} (h : sides G = some I) :
    n ≤ etaInv * I.names.length ∧
      ∀ i < 2, n ≤ 4 * etaInv * #((sideSet G i).filter (· ∈ I.names)) := by
  obtain ⟨ho, K₀, K₁, h0, h1, rfl⟩ := sides_eq_some_iff.1 h
  obtain ⟨hn0, hw0, hc0⟩ := sideNames_spec h0
  obtain ⟨hn1, hw1, hc1⟩ := sideNames_spec h1
  have hsum := card_sideSet_add G
  have hmin : n ≤ 4 * min #(sideSet G 0) #(sideSet G 1) := ho
  have key : ∀ (i : ℕ) (K : List (Fin n)), K.Nodup → (∀ x ∈ K, x ∈ sideW G (sideSet G i)) →
      (∀ x ∈ K, x ∈ K₀ ++ K₁) → K.length ≤ #((sideSet G i).filter (· ∈ K₀ ++ K₁)) := by
    intro i K hK hW hin
    rw [← List.toFinset_card_of_nodup hK]
    refine card_le_card fun x hx => ?_
    rw [List.mem_toFinset] at hx
    exact mem_filter.2 ⟨sideW_subset G _ (hW x hx), hin x hx⟩
  refine ⟨?_, fun i hi => ?_⟩
  · show n ≤ etaInv * (K₀ ++ K₁).length
    rw [List.length_append, mul_add]
    omega
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · have h2 := key 0 K₀ hn0 hw0 fun x hx => List.mem_append_left _ hx
      have h3 := min_le_left #(sideSet G 0) #(sideSet G 1)
      have h4 := Nat.mul_le_mul_left etaInv h2
      show n ≤ 4 * etaInv * #((sideSet G 0).filter (· ∈ K₀ ++ K₁))
      rw [mul_assoc]
      omega
    · have h2 := key 1 K₁ hn1 hw1 fun x hx => List.mem_append_right _ hx
      have h3 := min_le_right #(sideSet G 0) #(sideSet G 1)
      have h4 := Nat.mul_le_mul_left etaInv h2
      show n ≤ 4 * etaInv * #((sideSet G 1).filter (· ∈ K₀ ++ K₁))
      rw [mul_assoc]
      omega

/-- The threshold: `Name` declines on every graph with fewer than `2^262160`
vertices. -/
theorem sides_eq_none_of_lt (G : Graph n) (hn : n < Nmin) : sides G = none := by
  rw [sides_eq_none_iff]
  by_cases ho : OuterOK G
  · refine Or.inr ⟨0, by norm_num, ?_⟩
    by_cases h1 : SizesOK G (sideSet G 0)
    · by_cases h2 : CellsOK G (sideSet G 0)
      · exact Or.inr (Or.inr (batches_eq_none_of_lt _ _ _
          (lt_of_le_of_lt (sideSet_subset_card G 0) hn)))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · exact Or.inl ho

/-- prop::transfer (deterministic part): two unnamed vertices have the same initial
colour exactly when they are on the same side and have the same neighbours among the names. -/
theorem sides_sigRank_eq_iff {G : Graph n} {I : Residual.Input n} (h : sides G = some I)
    {v w : Fin n} (hv : v ∈ Residual.rest I) (hw : w ∈ Residual.rest I) :
    Residual.sigRank G I v = Residual.sigRank G I w ↔
      sideOf G v = sideOf G w ∧ ∀ x ∈ I.names, (G.Adj v x ↔ G.Adj w x) := by
  rw [Residual.sigRank_eq_iff G I hv hw, sides_col h]

/-- def::sides (the output): the names of side `i` are vertices of side `i`; no name is an
unnamed vertex. -/
theorem sides_names_side {G : Graph n} {I : Residual.Input n} (h : sides G = some I) :
    ∃ K₀ K₁ : List (Fin n), I.names = K₀ ++ K₁ ∧ (∀ x ∈ K₀, sideOf G x = 0) ∧
      ∀ x ∈ K₁, sideOf G x = 1 := by
  obtain ⟨-, K₀, K₁, h0, h1, rfl⟩ := sides_eq_some_iff.1 h
  obtain ⟨-, hw0, -⟩ := sideNames_spec h0
  obtain ⟨-, hw1, -⟩ := sideNames_spec h1
  refine ⟨K₀, K₁, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · have a0 := sideW_subset G _ (hw0 x hx)
    rw [sideSet, mem_filter] at a0
    exact a0.2
  · have a1 := sideW_subset G _ (hw1 x hx)
    rw [sideSet, mem_filter] at a1
    exact a1.2

/-! ### Invariance (def::sides: "the rule is invariant") -/

/-- The side of a vertex is carried by every relabelling. -/
theorem sideOf_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (v : Fin n) :
    sideOf (σ • G) (σ v) = sideOf G v := by
  unfold sideOf
  have h : deg (σ • G) (σ v) = deg G v := deg_iso (smulIso σ G) v
  rw [h]

/-- The sides are carried by every relabelling. -/
theorem sideSet_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (i : ℕ) :
    sideSet (σ • G) i = (sideSet G i).map σ.toEmbedding := by
  ext v
  simp only [sideSet, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine ⟨σ⁻¹ v, ?_, by simp⟩
    rw [← sideOf_smul σ G (σ⁻¹ v)]
    simpa using h
  · rintro ⟨u, hu, rfl⟩
    rw [sideOf_smul]
    exact hu

theorem sideA_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n)) :
    sideA (σ • G) (S.map σ.toEmbedding) = (sideA G S).map σ.toEmbedding ∧
      sideB (σ • G) (S.map σ.toEmbedding) = (sideB G S).map σ.toEmbedding := by
  constructor
  · ext v
    simp only [sideA, mem_filter, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      rw [Cells.nbrCount_smul] at h
      exact ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [Cells.nbrCount_smul]; exact h⟩
  · ext v
    simp only [sideB, mem_filter, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      rw [Cells.nbrCount_smul] at h
      exact ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [Cells.nbrCount_smul]; exact h⟩

/-- A ranking by the number of neighbours in a set is carried by every relabelling. -/
theorem keyCells_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (B X : Finset (Fin n)) :
    keyCells (nbrCount (σ • G) (B.map σ.toEmbedding)) (X.map σ.toEmbedding) =
      mapCells σ (keyCells (nbrCount G B) X) := by
  rw [← keyCells_map]
  refine keyCells_congr fun x hx => ?_
  obtain ⟨u, -, rfl⟩ := mem_map.1 hx
  simp [Cells.nbrCount_smul]

/-- def::sides, invariance of the data of one side: the reservoir `(W, P)` and the tests. -/
theorem side_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n)) :
    sideW (σ • G) (S.map σ.toEmbedding) = (sideW G S).map σ.toEmbedding ∧
      sideP (σ • G) (S.map σ.toEmbedding) = mapCells σ (sideP G S) ∧
      (SizesOK (σ • G) (S.map σ.toEmbedding) ↔ SizesOK G S) ∧
      (CellsOK (σ • G) (S.map σ.toEmbedding) ↔ CellsOK G S) := by
  obtain ⟨hA, hB⟩ := sideA_smul σ G S
  have hcB : cellsB (σ • G) (S.map σ.toEmbedding) = mapCells σ (cellsB G S) := by
    rw [cellsB, cellsB, hB, keyCells_smul]
  have hB₀ : sideB₀ (σ • G) (S.map σ.toEmbedding) = (sideB₀ G S).map σ.toEmbedding := by
    rw [sideB₀, sideB₀, hcB, card_map, reach_mapCells, verts_mapCells]
  have hcA : cellsA (σ • G) (S.map σ.toEmbedding) = mapCells σ (cellsA G S) := by
    rw [cellsA, cellsA, hA, hB₀, keyCells_smul]
  have hR : sideR (σ • G) (S.map σ.toEmbedding) = (sideR G S).map σ.toEmbedding := by
    rw [sideR, sideR, hcA, card_map, reach_mapCells, verts_mapCells]
  have hP : sideP (σ • G) (S.map σ.toEmbedding) = mapCells σ (sideP G S) := by
    rw [sideP, sideP, hcA, card_map, reach_mapCells, length_mapCells]
    unfold mapCells
    rw [List.map_drop]
  have hW : sideW (σ • G) (S.map σ.toEmbedding) = (sideW G S).map σ.toEmbedding := by
    rw [sideW, sideW, hA, hR, Cells.map_sdiff_perm]
  have hS1 : SizesOK (σ • G) (S.map σ.toEmbedding) ↔ SizesOK G S := by
    simp only [SizesOK, hA, hB, card_map]
  have hm : ∀ Q : Cells n, (∀ C ∈ mapCells σ Q, 2 ^ r₀ * #C ≤ #S) ↔
      ∀ C ∈ Q, 2 ^ r₀ * #C ≤ #S := by
    intro Q
    simp [mapCells]
  have hC1 : CellsOK (σ • G) (S.map σ.toEmbedding) ↔ CellsOK G S := by
    simp only [CellsOK, hcA, hcB, card_map, hm]
  exact ⟨hW, hP, hS1, hC1⟩

/-- def::sides, invariance of one side: sets, cells, tests and names are carried along. -/
theorem sideNames_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n)) :
    sideNames (σ • G) (S.map σ.toEmbedding) = (sideNames G S).map (List.map σ) := by
  obtain ⟨hW, hP, hS1, hC1⟩ := side_smul σ G S
  unfold sideNames
  rw [hW, hP, card_map, batches_smul]
  by_cases hs : SizesOK G S ∧ CellsOK G S
  · have hs' : SizesOK (σ • G) (S.map σ.toEmbedding) ∧ CellsOK (σ • G) (S.map σ.toEmbedding) :=
      ⟨hS1.2 hs.1, hC1.2 hs.2⟩
    simp only [hs.1, hs.2, hs'.1, hs'.2, and_self, ↓reduceIte]
  · have hs' : ¬ (SizesOK (σ • G) (S.map σ.toEmbedding) ∧
        CellsOK (σ • G) (S.map σ.toEmbedding)) := fun hc => hs ⟨hS1.1 hc.1, hC1.1 hc.2⟩
    simp only [hs, hs', ↓reduceIte, Option.map_none]

/-- **def::sides, invariance**: the decline flag, the ordered names and the sides are carried by
every isomorphism. With `Residual.rest_smul`, `Residual.restGraph_smul`, `Residual.sigRank_smul`
this gives the invariance of `J` and of the initial colours. -/
theorem sides_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    sides (σ • G) = (sides G).map (σ • ·) := by
  have ho : OuterOK (σ • G) ↔ OuterOK G := by
    simp only [OuterOK, sideSet_smul, card_map]
  have hcol : sideOf (σ • G) = fun v => sideOf G (σ⁻¹ v) := by
    funext v
    rw [← sideOf_smul σ G (σ⁻¹ v)]
    simp
  unfold sides
  rw [sideSet_smul, sideSet_smul, sideNames_smul, sideNames_smul, hcol]
  by_cases h1 : OuterOK G
  · simp only [h1, ho.2 h1, ↓reduceIte]
    rcases sideNames G (sideSet G 0) with _ | K₀
    · rfl
    · rcases sideNames G (sideSet G 1) with _ | K₁
      · rfl
      · show some (⟨K₀.map σ ++ K₁.map σ, fun v => sideOf G (σ⁻¹ v)⟩ : Residual.Input n) =
          some (σ • (⟨K₀ ++ K₁, sideOf G⟩ : Residual.Input n))
        congr 1
        refine Residual.Input.ext ?_ rfl
        simp
  · have h1' : ¬ OuterOK (σ • G) := fun hc => h1 (ho.1 hc)
    simp only [h1, h1', ↓reduceIte, Option.map_none]

/-- def::sides: the decline flag is carried by every relabelling. -/
theorem sides_eq_none_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    sides (σ • G) = none ↔ sides G = none := by
  rw [sides_smul]
  simp

/-- def::sides ("all reasons for declining are invariant"): isomorphic graphs are declined
together. -/
theorem sides_eq_none_iso {G G' : Graph n} (φ : G ≃g G') : sides G' = none ↔ sides G = none := by
  rw [← φ.toEquiv_smul, sides_eq_none_smul]

end GraphLinear.Naming
