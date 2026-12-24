import GraphLinear.PhasesMachine.Local

/-!
# Local instances without names and components along an embedding

records lem::pieces on the machine. An input of the residual completion with no names has
the dense ranks of its colours as global colours, so two colourings of the same order type give
the same local instances (`localInstance_nil`); the dense completion on the removed set with
the colours `rcolOf` therefore produces the records of the instance `Pieces.input` on all
vertices (`isOrder_of_isOutputR`). The components of the off-diagonal graph of a matrix carried
along an embedding of vertex sets are the images of the components (`comps_map`). The local
instance of phase `i` has at most `h_i` edges (`edgeCount_graphR_le`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Components Phases
open scoped Classical

namespace Transport

variable {n r : ℕ}

/-! ### Components along an embedding -/

/-- A walk of the graph induced on the image of `S` that starts at the image of a point stays
in the image and comes from a walk of the graph induced on `S`. -/
theorem reachable_of_map {M : Mat r} {E : Mat n} (e : Fin r ↪ Fin n) (S : Finset (Fin r))
    (h : ∀ a ∈ S, ∀ b ∈ S, E (e a) (e b) = M a b) {a : Fin r} {w : Fin n}
    (hw : (inducedOn (offDiag E) (S.map e)).Reachable (e a) w) :
    ∃ b, w = e b ∧ (inducedOn (offDiag M) S).Reachable a b := by
  suffices key : ∀ u (p : (inducedOn (offDiag E) (S.map e)).Walk u w) (a : Fin r), u = e a →
      ∃ b, w = e b ∧ (inducedOn (offDiag M) S).Reachable a b by
    obtain ⟨p⟩ := hw
    exact key _ p a rfl
  clear hw
  intro u p
  induction p with
  | nil => exact fun a ha => ⟨a, ha, SimpleGraph.Reachable.refl a⟩
  | cons hadj _ ih =>
    intro a ha
    subst ha
    rw [inducedOn_adj, offDiag_adj] at hadj
    obtain ⟨⟨hne, hE⟩, ha, hv⟩ := hadj
    rw [mem_map] at ha hv
    obtain ⟨a', ha', haa⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hv
    obtain rfl := e.injective haa
    obtain ⟨b, hb, hr⟩ := ih c rfl
    refine ⟨b, hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
    rw [inducedOn_adj, offDiag_adj, ← h a' ha' c hc, ← h c hc a' ha']
    exact ⟨⟨fun hh => hne (hh ▸ rfl), hE⟩, ha', hc⟩

/-- Reachability is carried along the embedding. -/
theorem reachable_map {M : Mat r} {E : Mat n} (e : Fin r ↪ Fin n) (S : Finset (Fin r))
    (h : ∀ a ∈ S, ∀ b ∈ S, E (e a) (e b) = M a b) {a b : Fin r}
    (hr : (inducedOn (offDiag M) S).Reachable a b) :
    (inducedOn (offDiag E) (S.map e)).Reachable (e a) (e b) := by
  let f : inducedOn (offDiag M) S →g inducedOn (offDiag E) (S.map e) :=
    ⟨e, fun {x y} hxy => by
      rw [inducedOn_adj, offDiag_adj] at hxy ⊢
      obtain ⟨⟨hne, hM⟩, hx, hy⟩ := hxy
      exact ⟨⟨e.injective.ne hne, by rwa [h x hx y hy, h y hy x hx]⟩, mem_map_of_mem e hx,
        mem_map_of_mem e hy⟩⟩
  exact hr.map f

/-- The component of the image of a point is the image of its component. -/
theorem compAt_map {M : Mat r} {E : Mat n} (e : Fin r ↪ Fin n) (S : Finset (Fin r))
    (h : ∀ a ∈ S, ∀ b ∈ S, E (e a) (e b) = M a b) (a : Fin r) :
    compAt (offDiag E) (S.map e) (e a) = (compAt (offDiag M) S a).map e := by
  ext w
  rw [mem_compAt_iff, mem_map]
  constructor
  · intro hw
    obtain ⟨b, rfl, hb⟩ := reachable_of_map e S h hw
    exact ⟨b, mem_compAt_iff.2 hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact reachable_map e S h (mem_compAt_iff.1 hb)

/-- The components of the off-diagonal graph carried along an embedding: if `E` restricted to
the image of `S` is `M` on `S`, the components of `E` on the image are the images of the
components of `M` on `S`. -/
theorem comps_map {M : Mat r} {E : Mat n} (e : Fin r ↪ Fin n) (S : Finset (Fin r))
    (h : ∀ a ∈ S, ∀ b ∈ S, E (e a) (e b) = M a b) :
    comps (offDiag E) (S.map e) = (comps (offDiag M) S).image (Finset.map e) := by
  ext T
  simp only [comps, mem_image, mem_map]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (compAt_map e S h a).symm⟩
  · rintro ⟨T₀, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, compAt_map e S h a⟩

/-! ### Inputs without names -/

/-- With no names every vertex remains. -/
theorem rest_nil (d : Fin n → ℕ) : Residual.rest (⟨[], d⟩ : Residual.Input n) = univ := by
  ext v
  simp [Residual.rest]

/-- With no names the global colours of two colourings of the same order type agree. -/
theorem sigRank_nil {G : Graph n} [DecidableRel G.Adj] {c c' : Fin n → ℕ}
    (h : ∀ v w, c v < c w ↔ c' v < c' w) (v : Fin n) :
    Residual.sigRank G ⟨[], c⟩ v = Residual.sigRank G ⟨[], c'⟩ v := by
  have hnp : ∀ (d : Fin n → ℕ) x, Residual.namedPositions G ⟨[], d⟩ x = [] := by
    intro d x
    simp [Residual.namedPositions]
  have hlt : ∀ x ∈ (univ : Finset (Fin n)), ∀ y ∈ (univ : Finset (Fin n)),
      Residual.sig G ⟨[], c⟩ x < Residual.sig G ⟨[], c⟩ y ↔
        Residual.sig G ⟨[], c'⟩ x < Residual.sig G ⟨[], c'⟩ y := by
    intro x _ y _
    rw [Residual.sig, Residual.sig, Residual.sig, Residual.sig, hnp, hnp, hnp, hnp,
      Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [lt_irrefl, and_false, or_false]
    exact h x y
  have key := Rank.rankIn_image_eq_of_lt_iff hlt (mem_univ v)
  rw [Residual.sigRank, Residual.sigRank, rest_nil, rest_nil]
  convert key

/-- With no names two colourings of the same order type give the same local instances. -/
theorem localInstance_nil {G : Graph n} [DecidableRel G.Adj] {c c' : Fin n → ℕ}
    (h : ∀ v w, c v < c w ↔ c' v < c' w) {k : ℕ} (ι : Fin k → Fin n) :
    Residual.localInstance G ⟨[], c⟩ ι = Residual.localInstance G ⟨[], c'⟩ ι :=
  Coloured.ext (funext fun a => sigRank_nil h (ι a)) rfl

/-- The components do not depend on the colours. -/
theorem components_col (G : Graph n) (l : List (Fin n)) (c c' : Fin n → ℕ) :
    Residual.components G ⟨l, c⟩ = Residual.components G ⟨l, c'⟩ := rfl

/-- The instance of records lem::pieces on all vertices has no names. -/
theorem input_univ (M : Mat n) (q : Fin n → ℕ) :
    Pieces.input M q univ = ⟨[], Pieces.loopCol M q⟩ := by
  refine Residual.Input.ext ?_ rfl
  simp [Pieces.input]

/-- The colours `rcolOf` have the order type of `Pieces.loopCol`. -/
theorem rcolOf_lt_iff (M : Mat n) (q : Fin n → ℕ) (v w : Fin n) :
    rcolOf M q v < rcolOf M q w ↔ Pieces.loopCol M q v < Pieces.loopCol M q w :=
  Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ (mem_univ v))

end Transport

open Transport

variable {n : ℕ}

/-- **An output of the dense completion on the local instance is an admissible order of records
lem::pieces on it** (no names; the colours `rcol` have the order type of `Pieces.loopCol`). -/
theorem isOrder_of_isOutputR {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (A : Mat n) (s₀ : State n) (i : ℕ) {π : Equiv.Perm (Fin (rC A s₀ i))}
    (h : Residual.IsOutput lc (graphR A s₀ i) (inputR A s₀ i) π) :
    Pieces.IsOrder lc (matR A s₀ i) (qR A s₀ i) univ fun b => (π b : ℕ) := by
  obtain ⟨ps, h1, h2, h3, h4, h5, -, h7⟩ := h
  have hloc : ∀ {k : ℕ} (ι : Fin k → Fin (rC A s₀ i)),
      Residual.localInstance (graphR A s₀ i) (inputR A s₀ i) ι =
        Residual.localInstance (Pieces.graph (matR A s₀ i) univ)
          (Pieces.input (matR A s₀ i) (qR A s₀ i) univ) ι := by
    intro k ι
    rw [input_univ]
    exact localInstance_nil (rcolOf_lt_iff _ _) ι
  have hrec : ∀ p : Residual.Piece (rC A s₀ i),
      p.record (graphR A s₀ i) (inputR A s₀ i) =
        p.record (Pieces.graph (matR A s₀ i) univ)
          (Pieces.input (matR A s₀ i) (qR A s₀ i) univ) := fun p => by
    rw [Residual.Piece.record, Residual.Piece.record, hloc]
  refine ⟨ps, ⟨⟨h1, h2, fun T => ?_, fun p hp => ?_⟩, ?_⟩, fun t ht a => ?_⟩
  · rw [← h3 T, input_univ]
    rfl
  · rw [← hloc]
    exact h4 p hp
  · simpa only [hrec] using h5
  · have := h7 t ht a
    simpa [inputR] using this

/-! ### The edges of the local instance -/

/-- The edges of the off-diagonal graph of `M` are at most the ones of `W` when every one of `M`
is a one of `W` in one of the two directions. -/
theorem Transport.edgeCount_graph_le {r : ℕ} {M W : Mat r}
    (hW : ∀ x y, M x y = true → W x y = true ∨ W y x = true) :
    Input.edgeCount (Pieces.graph M univ) ≤ onesOn W univ := by
  have h2 := onesOn_adjMat_univ (Pieces.graph M univ)
  rw [onesOn_eq_between, between] at h2
  have hsub : ((univ ×ˢ univ).filter fun e : Fin r × Fin r =>
      adjMat (Pieces.graph M univ) e.1 e.2 = true) ⊆
      ((univ ×ˢ univ).filter fun e : Fin r × Fin r => W e.1 e.2 = true) ∪
      ((univ ×ˢ univ).filter fun e : Fin r × Fin r => W e.2 e.1 = true) := by
    intro e he
    simp only [mem_filter, mem_union, mem_product, mem_univ, true_and, adjMat,
      decide_eq_true_eq] at he ⊢
    obtain ⟨-, hM, -⟩ := (Pieces.graph_adj M univ e.1 e.2).1 he
    rcases hM with hM | hM
    · exact hW _ _ hM
    · exact (hW _ _ hM).symm
  have hswap : #((univ ×ˢ univ).filter fun e : Fin r × Fin r => W e.2 e.1 = true) =
      #((univ ×ˢ univ).filter fun e : Fin r × Fin r => W e.1 e.2 = true) := by
    refine card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ <;> simp
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [hswap] at hle
  have hW1 : onesOn W univ =
      #((univ ×ˢ univ).filter fun e : Fin r × Fin r => W e.1 e.2 = true) := by
    rw [onesOn_eq_between, between]
  omega

/-- **The local instance of phase `i` has at most `h_i` edges**: every edge of the removed set
comes from a one of the cleared matrix of `Cut` in one of the two directions (the
symmetrization only copies entries), and the cleared matrix has at most the ones of the compact
fixed matrix (`Blocks.onesOn_cutC_le`). No symmetry of `A` is needed. -/
theorem edgeCount_graphR_le (A : Mat n) (s₀ : State n) (i : ℕ) :
    Input.edgeCount (graphR A s₀ i) ≤ onesOn A (actAt A s₀ i) := by
  set U := Blocks.cutC (matC A s₀ i) univ (colC A s₀ i) (2 ^ i) with hU
  set o := (remC A s₀ i).orderEmbOfFin (card_remC A s₀ i)
  have h1 : Input.edgeCount (graphR A s₀ i) ≤
      onesOn (compressMat U (remC A s₀ i) (card_remC A s₀ i)) univ := by
    refine Transport.edgeCount_graph_le fun x y hxy => ?_
    have hxy' : symBy (roundsOn (matC A s₀ i) univ (colC A s₀ i) (5 * 2 ^ i + 1)) U
        (o x) (o y) = true := hxy
    rcases symBy_eq_or (roundsOn (matC A s₀ i) univ (colC A s₀ i) (5 * 2 ^ i + 1)) U
      (o x) (o y) with he | he
    · left
      show U (o x) (o y) = true
      rw [← he]
      exact hxy'
    · right
      show U (o y) (o x) = true
      rw [← he]
      exact hxy'
  calc Input.edgeCount (graphR A s₀ i)
      ≤ onesOn (compressMat U (remC A s₀ i) (card_remC A s₀ i)) univ := h1
    _ = onesOn U (remC A s₀ i) := onesOn_compress _ _ _
    _ ≤ onesOn U univ := onesOn_mono U (subset_univ _)
    _ ≤ onesOn (matC A s₀ i) univ := Blocks.onesOn_cutC_le _ _ _ _
    _ = onesOn A (actAt A s₀ i) := onesOn_matC A s₀ i

end GraphLinear.PhasesMachine
