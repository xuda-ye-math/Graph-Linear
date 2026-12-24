import GraphLinear.BlocksMachine.Rows
import GraphLinear.Blocks.AdjMat
import GraphLinear.Blocks.Transport
import GraphLinear.Blocks.OrderType
import GraphLinear.Refine.RankBridge
import GraphLinear.Routines.ListFamily

/-!
# The round as ranks of pairs, the compressed instance and the restriction

refinement lem::monotone on the machine: the new colour of a point after a counting round is the
dense rank of the pair (old colour, shortlex rank of the sorted list of the colours of its row)
(`round_eq_rankBy`); the shortlex order of the sorted lists is the order of the signatures
`sigOn`, which `symBy` reads. The phases run the operations on the compressed instance with
compressed colours of the same order type (`cut_compress_ord`, `roundsOn_compress_ord`), and
restrict a compact matrix to the survivors by dropping the rows and entries outside the kept set
and renumbering the others by their rank in it (`rowsOf_compress`, `ofFn_compressCol`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

section Functional

variable {u : ℕ}

/-! ### The round on rows -/

/-- The sorted lists of the colours of the rows (`sigOn`: the multiset of the colours of the
row, sorted). -/
def colLists (M : Mat u) (c : Fin u → ℕ) : List (List ℕ) :=
  (rowsOf M).map fun l => Lists.msetSort (l.map (natCol c))

theorem colLists_getD (M : Mat u) (c : Fin u → ℕ) (k : Fin u) :
    (colLists M c).getD k [] = Lists.msetSort ((rowL M k).map (natCol c)) := by
  rw [List.getD_eq_getElem _ _ (by simp [colLists, rowsOf])]
  simp [colLists, rowsOf]

theorem sort_rowOn_eq (M : Mat u) (c : Fin u → ℕ) (k : Fin u) :
    ((rowOn M univ k).val.map c).sort (· ≤ ·) = Lists.msetSort ((rowL M k).map (natCol c)) := by
  rw [Lists.msetSort]
  congr 1
  rw [rowL, List.map_map]
  have h1 : (rowOn M univ k).val =
      ((List.finRange u).filter fun y => M k y : Multiset (Fin u)) := by
    simp only [rowOn, Finset.filter_val, Fin.univ_def, Multiset.filter_coe]
    simp
  rw [h1, Multiset.map_coe]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp [natCol_val]

/-- **The round as ranks of pairs** (refinement lem::monotone on the machine): the new colour of
`i` is the dense rank, among `0, …, u - 1`, of the pair (old colour, shortlex rank of its sorted
list of row colours). The shortlex order of a sorted list is the order of (length, list) of
`sigOn`, and the length is the degree. This is the order `round_lt_iff` fixes, which `symBy`
reads. -/
theorem round_eq_rankBy (M : Mat u) (c : Fin u → ℕ) {i : ℕ} (hi : i < u) :
    round M univ c ⟨i, hi⟩ =
      rankBy (fun x => toLex (natCol c x, lsRank (colLists M c) x)) (List.range u) i := by
  set key : Fin u → ℕ ×ₗ List ℕ := fun k => Lists.shortlexKey (Lists.msetSort
    ((rowL M k).map (natCol c))) with hkey
  set S := univ.image key
  let φ : ℕ ×ₗ (ℕ ×ₗ List ℕ) → ℕ ×ₗ ℕ := fun p => toLex ((ofLex p).1, Rank.rankIn S (ofLex p).2)
  have hsig : ∀ v, sigOn M univ c v = toLex (c v, key v) := by
    intro v
    rw [sigOn, hkey, sort_rowOn_eq]
    simp only [Lists.shortlexKey]
    congr
    rw [← sort_rowOn_eq, Multiset.length_sort, Multiset.card_map, mdegOn, card_val]
  have hmono : StrictMonoOn φ (Set.range (sigOn M univ c)) := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hvw
    rw [hsig, hsig, Prod.Lex.toLex_lt_toLex] at hvw
    rw [hsig, hsig]
    show toLex (c v, Rank.rankIn S (key v)) < toLex (c w, Rank.rankIn S (key w))
    rw [Prod.Lex.toLex_lt_toLex]
    rcases hvw with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Rank.rankIn_lt_rankIn_of_lt (mem_image_of_mem key (mem_univ v)) h2⟩
  have hS : ∀ v : Fin u, lsRank (colLists M c) (v : ℕ) = Rank.rankIn S (key v) := by
    intro v
    have hlen : (colLists M c).length = u := by simp [colLists, rowsOf]
    have e1 : ∀ j : Fin u, Lists.shortlexKey ((colLists M c).getD j []) = key j := fun j => by
      rw [colLists_getD]
    rw [lsRank, rankBy, hlen]
    congr 1
    · ext p
      simp only [mem_image, List.mem_toFinset, List.mem_range, mem_univ, true_and, S]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, (e1 ⟨j, hj⟩).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, j.2, e1 j⟩
    · exact e1 v
  rw [round_univ, rankBy_range _ hi]
  have hφ : (fun v : Fin u => toLex (natCol c v, lsRank (colLists M c) v)) =
      fun v => φ (sigOn M univ c v) := by
    funext v
    rw [hsig, hS, natCol_val]
    rfl
  rw [hφ, Rank.denseRank_comp_strictMonoOn _ hmono]

/-! ### The compressed instance -/

/-- The phases run `Cut` on the compressed instance with compressed colours `c'` (ranks of the
colours in their previous order). Its output is the output of `Cut` on the active set. -/
theorem cut_compress_ord {n : ℕ} (A : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u)
    (c : Fin n → ℕ) {c' : Fin u → ℕ} (hc : OrdEqOn univ (compressCol c S hu) c') (t : ℕ)
    (a b : Fin u) :
    cut (compressMat A S hu) univ c' t a b =
      cut A S c t (S.orderEmbOfFin hu a) (S.orderEmbOfFin hu b) := by
  rw [cut_congr_ord _ hc t (mem_univ a) (mem_univ b), cut_compress]

/-- The kept colours of the compressed instance (at least one round) are the colours on the
active set. -/
theorem roundsOn_compress_ord {n : ℕ} (A : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u)
    (c : Fin n → ℕ) {c' : Fin u → ℕ} (hc : OrdEqOn univ (compressCol c S hu) c') {k : ℕ}
    (hk : 1 ≤ k) (a : Fin u) :
    roundsOn (compressMat A S hu) univ c' k a = roundsOn A S c k (S.orderEmbOfFin hu a) := by
  rw [roundsOn_congr_ord _ hc hk (mem_univ a), roundsOn_compress]

/-- The new number of a point: its rank among the points of `K` (the points of `K` below it). -/
def rankIn (K : Finset (Fin u)) (y : ℕ) : ℕ := #(K.filter fun z => z.val < y)

/-- The increasing enumeration of `K` lists the points of `K` in increasing order. -/
theorem ofFn_orderEmb {u' : ℕ} {K : Finset (Fin u)} (hK : #K = u') :
    List.ofFn (K.orderEmbOfFin hK) = (List.finRange u).filter (· ∈ K) := by
  refine List.Perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ (h1 : a < b) (h2 : b < a) => absurd (h1.trans h2) (lt_irrefl _)) ?_ ?_ ?_
  · exact List.pairwise_ofFn.2 fun i j hij => (K.orderEmbOfFin hK).strictMono hij
  · exact (List.pairwise_lt_finRange u).filter _
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · exact List.nodup_ofFn.2 (K.orderEmbOfFin hK).injective
    · exact (List.nodup_finRange u).filter _
    · simp only [List.mem_ofFn, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨a, rfl⟩
        exact K.orderEmbOfFin_mem hK a
      · intro hx
        have h := hx
        rw [← image_orderEmbOfFin_univ K hK, mem_image] at h
        obtain ⟨a, -, ha⟩ := h
        exact ⟨a, ha⟩

/-- The rank of the `b`-th point of `K` is `b`. -/
theorem rankIn_orderEmb {u' : ℕ} {K : Finset (Fin u)} (hK : #K = u') (b : Fin u') :
    rankIn K (K.orderEmbOfFin hK b).val = b := by
  have h : K.filter (fun z => z.val < (K.orderEmbOfFin hK b).val) =
      (univ.filter fun a : Fin u' => a < b).map (K.orderEmbOfFin hK).toEmbedding := by
    ext z
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hlt⟩
      have h' := hz
      rw [← image_orderEmbOfFin_univ K hK, mem_image] at h'
      obtain ⟨a, -, rfl⟩ := h'
      exact ⟨a, (K.orderEmbOfFin hK).lt_iff_lt.1 (Fin.lt_def.2 hlt), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨K.orderEmbOfFin_mem hK a, Fin.lt_def.1 ((K.orderEmbOfFin hK).lt_iff_lt.2 ha)⟩
  rw [rankIn, h, card_map, show (univ.filter fun a : Fin u' => a < b) = Finset.Iio b by
    ext; simp, Fin.card_Iio]

/-- **Restriction to the survivors** (what the restriction routine of the phases computes from
the rows form): the rows of the compressed restriction of `M` to `K` are the rows of the points
of `K`, in increasing order, with the entries outside `K` dropped and the others renumbered by
their rank in `K`. Renumbering by rank is increasing, so the rows stay sorted and the result is
again a rows form (`RowsAt`). -/
theorem rowsOf_compress (M : Mat u) {K : Finset (Fin u)} {u' : ℕ} (hK : #K = u') :
    rowsOf (compressMat M K hK) = ((List.finRange u).filter (· ∈ K)).map fun x =>
      ((rowL M x).filter fun y => decide (y ∈ K.image Fin.val)).map (rankIn K) := by
  rw [← ofFn_orderEmb hK, List.map_ofFn, rowsOf]
  congr 1
  funext a
  simp only [Function.comp_apply, rowL, List.filter_map, List.map_map]
  have e1 : ∀ y : Fin u, (y.val ∈ K.image Fin.val) ↔ y ∈ K := fun y => by
    simp [Fin.val_injective.eq_iff]
  rw [List.filter_filter]
  have e2 : ((List.finRange u).filter fun y => (decide (y.val ∈ K.image Fin.val) &&
      M (K.orderEmbOfFin hK a) y)) =
      ((List.finRange u).filter (· ∈ K)).filter fun y => M (K.orderEmbOfFin hK a) y := by
    rw [List.filter_filter]
    congr 1
    funext y
    simp [e1, Bool.and_comm]
  erw [e2, ← ofFn_orderEmb hK, List.ofFn_eq_map, List.filter_map, List.map_map]
  refine (List.map_congr_left fun b _ => ?_)
  exact (rankIn_orderEmb hK b).symm

/-- The compressed colours of the survivors, in the order of the points of `K`. -/
theorem ofFn_compressCol (c : Fin u → ℕ) {K : Finset (Fin u)} {u' : ℕ} (hK : #K = u') :
    List.ofFn (compressCol c K hK) = ((List.finRange u).filter (· ∈ K)).map c := by
  rw [← ofFn_orderEmb hK, List.map_ofFn]
  rfl

end Functional

end GraphLinear.BlocksMachine
