import GraphLinear.PhasesMachine.Transport
import GraphLinear.PhasesMachine.Links

/-!
# Records carried along the enumeration of the removed set

records lem::pieces on the machine. An instance `(M, q)` of records lem::pieces on all of
`Fin r` and an instance `(E, q')` on `Fin n` that agree along an embedding `e : Fin r ↪ Fin n`
have the same local instances along `e`, components that correspond under `e`, and therefore
admissible orders that correspond under `e` (`Transport.isOrder_map`). For the removed set of
phase `i` the embedding is the enumeration `embR`, which maps the local instance onto
`(E_i, q_i, R_i)` (`isOrder_transport`); the costs of the local calls agree
(`componentCost_R`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Components Phases
open scoped Classical

namespace Transport

variable {n r : ℕ}

/-- Without named neighbours the global colour of a remaining vertex is the rank of its colour
among the remaining vertices. -/
theorem sigRank_eq_rankIn {G : Graph n} [DecidableRel G.Adj] {I : Residual.Input n}
    (hnp : ∀ w ∈ Residual.rest I, Residual.namedPositions G I w = []) {v : Fin n}
    (hv : v ∈ Residual.rest I) :
    Residual.sigRank G I v = Rank.rankIn ((Residual.rest I).image I.col) (I.col v) := by
  have hlt : ∀ x ∈ Residual.rest I, ∀ y ∈ Residual.rest I,
      Residual.sig G I x < Residual.sig G I y ↔ I.col x < I.col y := by
    intro x hx y hy
    rw [Residual.sig, Residual.sig, hnp x hx, hnp y hy, Prod.Lex.toLex_lt_toLex]
    simp only [lt_irrefl, and_false, or_false]
  have key := Rank.rankIn_image_eq_of_lt_iff hlt hv
  rw [Residual.sigRank]
  convert key

/-- The names of the instance `Pieces.input E q R` lie outside `R`. -/
theorem notMem_of_mem_names {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ (Pieces.input E q R).names) : x ∉ R := by
  have h := (Finset.mem_sort (α := Fin n) (· ≤ ·)).1 hx
  rw [mem_sdiff] at h
  exact h.2

/-- A vertex of `R` has no named neighbours in the graph of the instance. -/
theorem namedPositions_input {E : Mat n} {q : Fin n → ℕ} {R : Finset (Fin n)} (w : Fin n) :
    Residual.namedPositions (Pieces.graph E R) (Pieces.input E q R) w = [] := by
  unfold Residual.namedPositions
  refine List.filter_eq_nil_iff.2 fun i hi => ?_
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.any_some, decide_eq_true_eq]
  intro hadj
  exact notMem_of_mem_names (List.getElem_mem hi) ((Pieces.graph_adj E R _ _).1 hadj).2.2.2

/-- Adjacency along the embedding. -/
theorem graph_map_adj (e : Fin r ↪ Fin n) {M : Mat r} {E : Mat n}
    (hE : ∀ a b, E (e a) (e b) = M a b) (x y : Fin r) :
    (Pieces.graph E (univ.map e)).Adj (e x) (e y) ↔ (Pieces.graph M univ).Adj x y := by
  rw [Pieces.graph_adj, Pieces.graph_adj, hE, hE]
  simp [e.injective.eq_iff]

/-- The local instances of the two instances agree along the embedding: the global colours are
the ranks of `Pieces.loopCol` on both sides, and adjacency agrees. -/
theorem localInstance_map (e : Fin r ↪ Fin n) {M : Mat r} {q : Fin r → ℕ} {E : Mat n}
    {q' : Fin n → ℕ} (hE : ∀ a b, E (e a) (e b) = M a b) (hq : ∀ a, q' (e a) = q a) {k : ℕ}
    (ι : Fin k → Fin r) :
    Residual.localInstance (Pieces.graph E (univ.map e)) (Pieces.input E q' (univ.map e))
        (fun a => e (ι a)) =
      Residual.localInstance (Pieces.graph M univ) (Pieces.input M q univ) ι := by
  have hR : Residual.rest (Pieces.input E q' (univ.map e)) = univ.map e := Pieces.rest_input _ _ _
  have hR0 : Residual.rest (Pieces.input M q univ) = univ := Pieces.rest_input _ _ _
  have hcol : ∀ a, (Pieces.input E q' (univ.map e)).col (e a) = (Pieces.input M q univ).col a :=
    fun a => by
      show Pieces.loopCol E q' (e a) = Pieces.loopCol M q a
      simp only [Pieces.loopCol, hq, hE]
  refine Coloured.ext (funext fun a => ?_) (funext fun a => funext fun b => ?_)
  · show Residual.sigRank _ _ (e (ι a)) = Residual.sigRank _ _ (ι a)
    rw [sigRank_eq_rankIn (fun w _ => namedPositions_input w)
        (by rw [hR]; exact mem_map_of_mem e (mem_univ _)),
      sigRank_eq_rankIn (fun w _ => namedPositions_input w) (by rw [hR0]; exact mem_univ _),
      hR, hR0, hcol]
    congr 1
    ext y
    simp only [mem_image, mem_map, mem_univ, true_and, exists_exists_eq_and, hcol]
  · exact if_congr (graph_map_adj e hE (ι a) (ι b)) rfl rfl

/-- A piece carried along the embedding. -/
def mapPiece (e : Fin r ↪ Fin n) (p : Residual.Piece r) : Residual.Piece n :=
  ⟨p.size, fun a => e (p.enum a), p.label⟩

theorem support_mapPiece (e : Fin r ↪ Fin n) (p : Residual.Piece r) :
    (mapPiece e p).support = p.support.map e := by
  simp only [Residual.Piece.support, mapPiece, map_eq_image, image_image]
  rfl

/-- **Admissible orders of records lem::pieces carried along an embedding**: if `E` and `q'`
agree with `M` and `q` along `e`, an admissible order of `(M, q)` on all vertices gives the
admissible order of `(E, q')` on the image of `e` that takes the same values along `e`. -/
theorem isOrder_map {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (e : Fin r ↪ Fin n) {M : Mat r} {q : Fin r → ℕ} {E : Mat n} {q' : Fin n → ℕ}
    (hE : ∀ a b, E (e a) (e b) = M a b) (hq : ∀ a, q' (e a) = q a) {ρ : Fin r → ℕ}
    (h : Pieces.IsOrder lc M q univ ρ) :
    Pieces.IsOrder lc E q' (univ.map e) (Function.extend e ρ 0) := by
  obtain ⟨ps, ⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩ := h
  have hloc : ∀ {k : ℕ} (ι : Fin k → Fin r), _ := fun ι => localInstance_map e hE hq ι
  have hrec : ∀ p, (mapPiece e p).record (Pieces.graph E (univ.map e))
      (Pieces.input E q' (univ.map e)) = p.record (Pieces.graph M univ) (Pieces.input M q univ) :=
    fun p => by
      show Residual.localRecord (p.label • Residual.localInstance _ _ fun a => e (p.enum a)) = _
      rw [hloc]
      rfl
  have hcomp : Residual.components (Pieces.graph E (univ.map e)) (Pieces.input E q' (univ.map e))
      = (Residual.components (Pieces.graph M univ) (Pieces.input M q univ)).image (map e) := by
    rw [Pieces.components_input, Pieces.components_input,
      comps_map e univ (fun a _ b _ => hE a b)]
  have hsupp : (ps.map (mapPiece e)).map Residual.Piece.support =
      (ps.map Residual.Piece.support).map (map e) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => support_mapPiece e p
  refine ⟨ps.map (mapPiece e), ⟨⟨?_, ?_, fun T => ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
    exact e.injective.comp (h1 p₀ hp₀)
  · rw [hsupp]
    exact h2.map (map_injective e)
  · rw [hcomp, mem_image, hsupp, List.mem_map]
    constructor
    · rintro ⟨T₀, hT₀, rfl⟩
      exact ⟨T₀, (h3 T₀).1 hT₀, rfl⟩
    · rintro ⟨T₀, hT₀, rfl⟩
      exact ⟨T₀, (h3 T₀).2 hT₀, rfl⟩
  · intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
    show lc p₀.size (Residual.localInstance _ _ fun a => e (p₀.enum a)) p₀.label
    rw [hloc]
    exact h4 p₀ hp₀
  · rw [List.map_map]
    convert h5 using 1
    exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, hrec]
  · intro t ht a
    have ht' : t < ps.length := by simpa using ht
    have hsum : (((ps.map (mapPiece e)).take t).map Residual.Piece.size).sum =
        ((ps.take t).map Residual.Piece.size).sum := by
      rw [← List.map_take, List.map_map]
      rfl
    have key : ∀ (p : Residual.Piece n) (_ : p = mapPiece e ps[t]) (a : Fin p.size),
        Function.extend e ρ 0 (p.enum a) =
          ((ps.take t).map Residual.Piece.size).sum + p.label a := by
      intro p hp a
      subst hp
      show Function.extend e ρ 0 (e (ps[t].enum a)) = _ + ps[t].label a
      rw [e.injective.extend_apply]
      exact h6 t ht' a
    rw [hsum]
    exact key _ (by simp) a

/-- The enumeration of the removed set of phase `i` as an embedding. -/
noncomputable def embRE {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) : Fin (rC A s₀ i) ↪ Fin n :=
  ((remC A s₀ i).orderEmbOfFin (card_remC A s₀ i)).toEmbedding.trans
    (embC A s₀ i).toEmbedding

theorem embRE_apply {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) (b : Fin (rC A s₀ i)) :
    embRE A s₀ i b = embR A s₀ i b := rfl

/-- The enumeration maps the vertices of the local instance onto the removed set. -/
theorem map_embRE (hK : CompactLinks) {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) :
    univ.map (embRE A s₀ i) = removedAt A s₀ i := by
  rw [← hK.map_remC, embRE, ← map_map]
  congr 1
  rw [map_eq_image]
  exact image_orderEmbOfFin_univ _ _

/-- The cut matrix along the enumeration. -/
theorem cutAt_embRE {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) (a b : Fin (rC A s₀ i)) :
    cutAt A s₀ i (embRE A s₀ i a) (embRE A s₀ i b) = matR A s₀ i a b :=
  (cutC_apply A s₀ i _ _).symm

/-- The last colours along the enumeration. -/
theorem lastAt_embRE {n : ℕ} (A : Mat n) (s₀ : State n) (i : ℕ) (a : Fin (rC A s₀ i)) :
    lastAt A s₀ i (embRE A s₀ i a) = qR A s₀ i a :=
  (lastC_apply A s₀ i _).symm

end Transport

open Transport

variable {n : ℕ}

/-- **Records lem::pieces carried along the enumeration of the removed set**: an admissible order
of the local instance `(matR, qR)` on all its vertices gives an admissible order of
`(E_i, q_i, R_i)` with the same values along `embR`. -/
theorem isOrder_transport (hK : CompactLinks)
    {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (A : Mat n) (s₀ : State n) (i : ℕ) {ρ : Fin (rC A s₀ i) → ℕ}
    (h : Pieces.IsOrder lc (matR A s₀ i) (qR A s₀ i) univ ρ) :
    ∃ ρ' : Fin n → ℕ, Pieces.IsOrder lc (cutAt A s₀ i) (lastAt A s₀ i) (removedAt A s₀ i) ρ' ∧
      ∀ b, ρ' (embR A s₀ i b) = ρ b := by
  have h' := isOrder_map (embRE A s₀ i) (cutAt_embRE A s₀ i) (lastAt_embRE A s₀ i) h
  rw [map_embRE hK] at h'
  exact ⟨_, h', fun b => (embRE A s₀ i).injective.extend_apply ρ 0 b⟩

/-- **The cost of the local calls on the local instance is the cost of the general calls of the
phase** (`Phases.phaseCalls`), for every cost function: the components correspond under the
enumeration of the removed set. -/
theorem componentCost_R (hK : CompactLinks) (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) (i : ℕ) :
    Residual.componentCost fc (graphR A s₀ i) (inputR A s₀ i) = phaseCalls fc A s₀ i := by
  have hc : Residual.components (graphR A s₀ i) (inputR A s₀ i) =
      comps (offDiag (matR A s₀ i)) univ := by
    rw [← Pieces.components_input (matR A s₀ i) (qR A s₀ i) univ, input_univ]
    rfl
  rw [Residual.componentCost, hc, phaseCalls, Pieces.calls, ← map_embRE hK,
    comps_map _ univ (fun a _ b _ => cutAt_embRE A s₀ i a b),
    sum_image (fun _ _ _ _ h => map_injective _ h)]
  exact sum_congr rfl fun T _ => by rw [card_map]

end GraphLinear.PhasesMachine
