import GraphLinear.Pieces.Records
import GraphLinear.Pieces.Positions

/-!
# Canonical records for selected components: canonicity

records lem::pieces: "components with the same record have identical labelled colors and
matrices, and no entries join distinct components. Their order cannot affect the result." On
isomorphic instances with symmetric matrices, any two admissible orders give the same labelled
colours, diagonal bits and matrix on the selected set (`IsOrder.sameLabelled`).
-/

namespace GraphLinear.Pieces

open Finset Blocks Components
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-- The signature of a vertex in the encoded instance: its colour with the loop bit, and no
named neighbour. -/
theorem sig_input (E : Mat n) (q : Fin n → ℕ) (R : Finset (Fin n)) (v : Fin n) :
    Residual.sig (graph E R) (input E q R) v = toLex (loopCol E q v, Lists.shortlexKey []) := by
  rw [Residual.sig, namedPositions_eq_nil (I := input E q R) (v := v) (fun w hw => by
    rw [rest_input]
    exact ((graph_adj E R v w).1 hw).2.2.2)]
  rfl

/-- Isomorphic instances have the same set of signatures. -/
theorem image_sig_copy {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {q q' : Fin n → ℕ}
    {R R' : Finset (Fin n)} (h : IsIso σ E E' q q' R R') :
    (Residual.rest (input E' q' R')).image (Residual.sig (graph E' R') (input E' q' R')) =
      (Residual.rest (input E q R)).image (Residual.sig (graph E R) (input E q R)) := by
  obtain ⟨rfl, hcol, hmat⟩ := h
  rw [rest_input, rest_input, map_eq_image, image_image]
  refine image_congr fun x hx => ?_
  show Residual.sig _ _ (σ x) = Residual.sig _ _ x
  rw [sig_input, sig_input]
  unfold loopCol
  rw [hcol x (mem_coe.1 hx), hmat x (mem_coe.1 hx) x (mem_coe.1 hx)]

/-- On isomorphic instances, vertices with equal global colours (ranks of the signatures) have
equal colours and loop bits. -/
theorem loopCol_eq_of_sigRank_eq {σ : Equiv.Perm (Fin n)} {E E' : Mat n} {q q' : Fin n → ℕ}
    {R R' : Finset (Fin n)} (h : IsIso σ E E' q q' R R') {v w : Fin n} (hv : v ∈ R) (hw : w ∈ R')
    (hs : Residual.sigRank (graph E R) (input E q R) v =
      Residual.sigRank (graph E' R') (input E' q' R') w) :
    loopCol E q v = loopCol E' q' w := by
  rw [Residual.sigRank, Residual.sigRank, image_sig_copy h] at hs
  have hv' : Residual.sig (graph E R) (input E q R) v ∈
      (Residual.rest (input E q R)).image (Residual.sig (graph E R) (input E q R)) :=
    mem_image_of_mem _ (by rw [rest_input]; exact hv)
  have hw' : Residual.sig (graph E' R') (input E' q' R') w ∈
      (Residual.rest (input E q R)).image (Residual.sig (graph E R) (input E q R)) := by
    rw [← image_sig_copy h]
    exact mem_image_of_mem _ (by rw [rest_input]; exact hw)
  have e := (Rank.rankIn_inj hv' hw').1 hs
  rw [sig_input, sig_input, toLex_inj, Prod.mk.injEq] at e
  exact e.1

/-- A map between the label sets of two pieces that preserves the labels is injective, so the
first piece is not larger. -/
theorem size_le_of_label {p p' : Residual.Piece n} (g : Fin p.size → Fin p'.size)
    (hgl : ∀ a, (p'.label (g a) : ℕ) = p.label a) : p.size ≤ p'.size := by
  have hinj : Function.Injective g := by
    intro a b hab
    have e : (p.label a : ℕ) = p.label b := by rw [← hgl a, ← hgl b, hab]
    exact p.label.injective (Fin.ext e)
  simpa using Fintype.card_le_of_injective g hinj

/-- records lem::pieces, equal records give equal labelled data: at equal positions the
colours with their loop bits agree, and so does adjacency (from `IsRecords.record_eq`:
equal lengths and sizes, hence equal offsets; `Residual.Piece.exists_of_record_eq` inside a
piece; the global colours of the two instances are ranks of the same set of values; no edge
joins two pieces). -/
theorem IsOrder.matching (hlc : ∀ k, IsCanonicalRel (lc k)) {σ : Equiv.Perm (Fin n)}
    {E E' : Mat n} {q q' : Fin n → ℕ} {R R' : Finset (Fin n)} (h : IsIso σ E E' q q' R R')
    {ρ ρ' : Fin n → ℕ} (hρ : IsOrder lc E q R ρ) (hρ' : IsOrder lc E' q' R' ρ') :
    ∀ v ∈ R, ∀ w ∈ R', ρ v = ρ' w → loopCol E q v = loopCol E' q' w ∧
      ∀ v₂ ∈ R, ∀ w₂ ∈ R', ρ v₂ = ρ' w₂ → ((graph E R).Adj v v₂ ↔ (graph E' R').Adj w w₂) := by
  obtain ⟨ps, hps, hpos⟩ := hρ
  obtain ⟨ps', hps', hpos'⟩ := hρ'
  have hrec := IsRecords.record_eq hlc h hps hps'
  have hlen : ps.length = ps'.length := by simpa using congrArg List.length hrec
  -- equal records at equal indices
  have hrect : ∀ t (ht : t < ps.length) (ht' : t < ps'.length),
      ps[t].record (graph E R) (input E q R) = ps'[t].record (graph E' R') (input E' q' R') := by
    intro t ht ht'
    have h1 := congrArg (fun l => l[t]?) hrec
    simpa [List.getElem?_map, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht'] using h1
  -- the matching of the labels inside the pieces
  have hg : ∀ t (ht : t < ps.length) (ht' : t < ps'.length),
      ∃ g : Fin ps[t].size → Fin ps'[t].size,
        (∀ a, (ps'[t].label (g a) : ℕ) = ps[t].label a) ∧
        (∀ a, Residual.sigRank (graph E R) (input E q R) (ps[t].enum a) =
          Residual.sigRank (graph E' R') (input E' q' R') (ps'[t].enum (g a))) ∧
        ∀ a b, (graph E R).Adj (ps[t].enum a) (ps[t].enum b) ↔
          (graph E' R').Adj (ps'[t].enum (g a)) (ps'[t].enum (g b)) :=
    fun t ht ht' => Residual.Piece.exists_of_record_eq (hrect t ht ht')
  choose g hg1 hg2 hg3 using hg
  -- equal sizes, hence equal offsets
  have hsz : ∀ t (ht : t < ps.length) (ht' : t < ps'.length), ps[t].size = ps'[t].size := by
    intro t ht ht'
    obtain ⟨g', hg1', -, -⟩ := Residual.Piece.exists_of_record_eq (hrect t ht ht').symm
    exact le_antisymm (size_le_of_label (g t ht ht') (hg1 t ht ht')) (size_le_of_label g' hg1')
  have hmap : ps.map Residual.Piece.size = ps'.map Residual.Piece.size := by
    refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
    simp only [List.getElem_map]
    exact hsz t (by simpa using h1) (by simpa using h2)
  have hoffeq : ∀ t, ((ps.take t).map Residual.Piece.size).sum =
      ((ps'.take t).map Residual.Piece.size).sum := by
    intro t
    rw [List.map_take, List.map_take, hmap]
  -- equal positions are equal (index, label)
  have hmatch : ∀ v ∈ R, ∀ w ∈ R', ρ v = ρ' w →
      ∃ t, ∃ ht : t < ps.length, ∃ ht' : t < ps'.length, ∃ a : Fin ps[t].size,
        ps[t].enum a = v ∧ ps'[t].enum (g t ht ht' a) = w := by
    intro v hv w hw hvw
    obtain ⟨t, ht, a, rfl⟩ := exists_enum_eq hps.1 hv
    obtain ⟨s, hs', b, rfl⟩ := exists_enum_eq hps'.1 hw
    rw [hpos t ht a, hpos' s hs' b] at hvw
    have ha : (ps[t].label a : ℕ) < ps[t].size := (ps[t].label a).isLt
    have hb : (ps'[s].label b : ℕ) < ps'[s].size := (ps'[s].label b).isLt
    have hts : t = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := offset_succ ps ht
        have h2 := offset_mono ps' (show t + 1 ≤ s by omega)
        have h3 := hoffeq (t + 1)
        omega
      · have h1 := offset_succ ps' hs'
        have h2 := offset_mono ps (show s + 1 ≤ t by omega)
        have h3 := hoffeq (s + 1)
        omega
    subst hts
    have h3 := hoffeq t
    have h4 := hg1 t ht hs' a
    have hb' : g t ht hs' a = b := ps'[t].label.injective (Fin.ext (by omega))
    exact ⟨t, ht, hs', a, rfl, by rw [hb']⟩
  intro v hv w hw hvw
  obtain ⟨t, ht, ht', a, rfl, rfl⟩ := hmatch v hv w hw hvw
  refine ⟨loopCol_eq_of_sigRank_eq h hv hw (hg2 t ht ht' a), fun v₂ hv₂ w₂ hw₂ hvw₂ => ?_⟩
  obtain ⟨t₂, ht₂, ht₂', a₂, rfl, rfl⟩ := hmatch v₂ hv₂ w₂ hw₂ hvw₂
  by_cases htt : t = t₂
  · subst htt
    exact hg3 t ht ht' a a₂
  · constructor
    · intro hadj
      exact absurd (Residual.IsPieces.eq_of_adj hps.1 ht ht₂ (Residual.Piece.mem_support _ a)
        (Residual.Piece.mem_support _ a₂) hadj) htt
    · intro hadj
      exact absurd (Residual.IsPieces.eq_of_adj hps'.1 ht' ht₂' (Residual.Piece.mem_support _ _)
        (Residual.Piece.mem_support _ _) hadj) htt

/-- **records lem::pieces, canonicity.** On isomorphic instances with symmetric matrices, any two
admissible orders give the same labelled colours, diagonal bits and matrix on the selected set. -/
theorem IsOrder.sameLabelled (hlc : ∀ k, IsCanonicalRel (lc k)) {σ : Equiv.Perm (Fin n)}
    {E E' : Mat n} {q q' : Fin n → ℕ} {R R' : Finset (Fin n)} (hE : IsSymmOn E R)
    (hE' : IsSymmOn E' R')
    (h : IsIso σ E E' q q' R R') {ρ ρ' : Fin n → ℕ} (hρ : IsOrder lc E q R ρ)
    (hρ' : IsOrder lc E' q' R' ρ') : SameLabelled ρ ρ' R R' E E' q q' := by
  refine ⟨?_, fun x hx x' hx' hxx' => ?_⟩
  · rw [hρ.image_eq, hρ'.image_eq, h.set, card_map]
  · obtain ⟨hcol, hadj⟩ := IsOrder.matching hlc h hρ hρ' x hx x' hx' hxx'
    have hbit : q x = q' x' ∧ E x x = E' x' x' := by
      unfold loopCol at hcol
      cases hb : E x x <;> cases hb' : E' x' x' <;> simp [hb, hb'] at hcol ⊢ <;> omega
    refine ⟨hbit.1, fun y hy y' hy' hyy' => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      have : x' = y' := hρ'.injOn hx' hy' (hxx'.symm.trans hyy')
      subst this
      exact hbit.2
    · have hxy' : x' ≠ y' := by
        rintro rfl
        exact hxy (hρ.injOn hx hy (hxx'.trans hyy'.symm))
      have := hadj y hy y' hy' hyy'
      rw [graph_adj, graph_adj] at this
      rw [Bool.eq_iff_iff]
      have e1 := hE y hy x hx
      have e2 := hE' y' hy' x' hx'
      constructor
      · intro hh
        have := this.1 ⟨hxy, Or.inl hh, hx, hy⟩
        rcases this.2.1 with h1 | h1
        · exact h1
        · rw [← e2]; exact h1
      · intro hh
        have := this.2 ⟨hxy', Or.inl hh, hx', hy'⟩
        rcases this.2.1 with h1 | h1
        · exact h1
        · rw [← e1]; exact h1

end GraphLinear.Pieces
