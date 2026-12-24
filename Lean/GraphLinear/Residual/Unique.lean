import GraphLinear.Residual.Record

/-!
# Admissible outputs of the completion agree

Records prop::residual: all admissible outputs on isomorphic inputs give the same labelled
graph. Pieces of the same component, up to the relabelling, have the same record because the
local labelling is canonical; the records of two outputs are therefore the same multiset, and
sorting fixes their order, so both outputs put pieces of equal records at equal positions. Equal
records give equal labelled local instances (`localRecord_inj`): the same edges inside every
piece and the same global colours, hence the same named neighbourhoods (`sigRank_eq_iff`); there
are no edges between components. A rule that orders the named vertices equivariantly and colours
the remaining vertices invariantly, completed in this way, is canonical.
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-- The pieces of an admissible output: injective enumerations of the components, every
component once, with admissible local labellings. -/
def IsPieces (lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop) (G : Graph n)
    [DecidableRel G.Adj] (I : Input n) (ps : List (Piece n)) : Prop :=
  (∀ p ∈ ps, Function.Injective p.enum) ∧ (ps.map Piece.support).Nodup ∧
    (∀ T, T ∈ components G I ↔ T ∈ ps.map Piece.support) ∧
    ∀ p ∈ ps, lc p.size (localInstance G I p.enum) p.label

theorem Piece.mem_support (p : Piece n) (a : Fin p.size) : p.enum a ∈ p.support :=
  mem_image_of_mem _ (mem_univ a)

/-- A component is the component of each of its vertices. -/
theorem eq_compOf_of_mem {G : Graph n} {I : Input n} {T : Finset (Fin n)}
    (hT : T ∈ components G I) {v : Fin n} (hv : v ∈ T) : T = compOf G I v := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 hT
  have hxv := (mem_compOf_iff G I x v).1 hv
  ext w
  rw [mem_compOf_iff, mem_compOf_iff]
  exact ⟨fun h => hxv.symm.trans h, fun h => hxv.trans h⟩

/-- Vertices of different pieces are not adjacent. -/
theorem IsPieces.eq_of_adj {G : Graph n} [DecidableRel G.Adj] {I : Input n}
    {ps : List (Piece n)} (hps : IsPieces lc G I ps) {t s : ℕ} (ht : t < ps.length)
    (hs : s < ps.length) {v w : Fin n} (hv : v ∈ ps[t].support) (hw : w ∈ ps[s].support)
    (h : G.Adj v w) : t = s := by
  have hT : ∀ r (hr : r < ps.length), ps[r].support ∈ components G I := fun r hr =>
    (hps.2.2.1 _).2 (List.mem_map_of_mem (List.getElem_mem hr))
  have hvr := mem_rest_of_mem_components (hT t ht) hv
  have hwr := mem_rest_of_mem_components (hT s hs) hw
  have hadj : (restGraph G I).Adj v w :=
    (restGraph_adj G I v w).2 ⟨h, (mem_rest_iff I v).1 hvr, (mem_rest_iff I w).1 hwr⟩
  have he : ps[t].support = ps[s].support := by
    rw [eq_compOf_of_mem (hT t ht) hv, eq_compOf_of_mem (hT s hs) hw]
    ext x
    rw [mem_compOf_iff, mem_compOf_iff]
    exact ⟨fun hx => hadj.reachable.symm.trans hx, fun hx => hadj.reachable.trans hx⟩
  exact (List.Nodup.getElem_inj_iff hps.2.1 (hi := by simpa using ht)
    (hj := by simpa using hs)).1 (by simpa using he)

/-- Pieces of one component, up to the relabelling, have the same record. -/
theorem Piece.record_eq_of_support (hlc : ∀ k, IsCanonicalRel (lc k)) (σ : Equiv.Perm (Fin n))
    {G : Graph n} [DecidableRel G.Adj] [DecidableRel (σ • G).Adj] {I : Input n}
    {p p' : Piece n} (hp : Function.Injective p.enum) (hp' : Function.Injective p'.enum)
    (hl : lc p.size (localInstance G I p.enum) p.label)
    (hl' : lc p'.size (localInstance (σ • G) (σ • I) p'.enum) p'.label)
    (hs : p'.support = p.support.map σ.toEmbedding) :
    p.record G I = p'.record (σ • G) (σ • I) := by
  obtain ⟨k, e, l⟩ := p
  obtain ⟨k', e', l'⟩ := p'
  simp only [Piece.support] at hs hp hp' hl hl'
  have hk : k = k' := by
    have := congrArg Finset.card hs
    rw [card_map, card_image_of_injective _ hp, card_image_of_injective _ hp', card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  subst hk
  have hmem : ∀ a, σ⁻¹ (e' a) ∈ Set.range e := by
    intro a
    have : e' a ∈ (univ.image e).map σ.toEmbedding := hs ▸ mem_image_of_mem e' (mem_univ a)
    obtain ⟨x, hx, hxa⟩ := mem_map.1 this
    obtain ⟨b, -, rfl⟩ := mem_image.1 hx
    exact ⟨b, by rw [← hxa]; simp⟩
  let f : Fin k → Fin k := fun a => (Equiv.ofInjective e hp).symm ⟨σ⁻¹ (e' a), hmem a⟩
  have hf : ∀ a, e (f a) = σ⁻¹ (e' a) := fun a => Equiv.apply_ofInjective_symm hp _
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg e hab
    rw [hf, hf] at h1
    exact hp' (σ⁻¹.injective h1)
  let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hρ : (fun a => σ (e (ρ a))) = e' := funext fun a => by
    show σ (e (f a)) = e' a
    rw [hf, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have hY : localInstance (σ • G) (σ • I) e' = ρ⁻¹ • localInstance G I e := by
    rw [← hρ, localInstance_smul σ G I (fun a => e (ρ a)), localInstance_comp_perm]
  rw [hY] at hl'
  have := hlc k ρ⁻¹ l l' (localInstance G I e) hl hl'
  simp only [Piece.record]
  rw [hY, this]

/-- The records of the pieces on both sides are the same multiset. -/
theorem IsPieces.record_perm (hlc : ∀ k, IsCanonicalRel (lc k)) (σ : Equiv.Perm (Fin n))
    {G : Graph n} [DecidableRel G.Adj] [DecidableRel (σ • G).Adj] {I : Input n}
    {ps ps' : List (Piece n)} (hps : IsPieces lc G I ps)
    (hps' : IsPieces lc (σ • G) (σ • I) ps') :
    (ps.map (Piece.record G I)).Perm (ps'.map (Piece.record (σ • G) (σ • I))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hps
  obtain ⟨h1', h2', h3', h4'⟩ := hps'
  have hcomp := components_smul σ G I
  let L1 := ps.map fun p => (p.support.map σ.toEmbedding, p.record G I)
  let L2 := ps'.map fun p => (p.support, p.record (σ • G) (σ • I))
  have hn1 : L1.Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    have : L1.map Prod.fst = (ps.map Piece.support).map fun T => T.map σ.toEmbedding := by
      simp only [L1, List.map_map]
      rfl
    rw [this]
    exact h2.map fun _ _ h => Finset.map_injective _ h
  have hn2 : L2.Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    have : L2.map Prod.fst = ps'.map Piece.support := by
      simp only [L2, List.map_map]
      rfl
    rw [this]
    exact h2'
  have hmem : ∀ x, x ∈ L1 ↔ x ∈ L2 := by
    rintro ⟨T, r⟩
    simp only [L1, L2, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩
      have hT : p.support.map σ.toEmbedding ∈ components (σ • G) (σ • I) := by
        rw [hcomp]
        exact mem_map_of_mem _ ((h3 _).2 (List.mem_map_of_mem hp))
      obtain ⟨p', hp', hs⟩ := List.mem_map.1 ((h3' _).1 hT)
      exact ⟨p', hp', hs, (Piece.record_eq_of_support hlc σ (h1 p hp) (h1' p' hp') (h4 p hp)
        (h4' p' hp') hs).symm⟩
    · rintro ⟨p', hp', rfl, rfl⟩
      have hT := (h3' _).2 (List.mem_map_of_mem hp')
      rw [hcomp] at hT
      obtain ⟨T0, hT0, hs⟩ := mem_map.1 hT
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((h3 _).1 hT0)
      exact ⟨p, hp, hs, Piece.record_eq_of_support hlc σ (h1 p hp) (h1' p' hp') (h4 p hp)
        (h4' p' hp') hs.symm⟩
  have hperm := ((List.perm_ext_iff_of_nodup hn1 hn2).2 hmem).map Prod.snd
  simpa only [L1, L2, List.map_map, Function.comp_def] using hperm

/-- Sorted by their keys, the records of the pieces on both sides are the same list. -/
theorem IsPieces.record_eq (hlc : ∀ k, IsCanonicalRel (lc k)) (σ : Equiv.Perm (Fin n))
    {G : Graph n} [DecidableRel G.Adj] [DecidableRel (σ • G).Adj] {I : Input n}
    {ps ps' : List (Piece n)} (hps : IsPieces lc G I ps)
    (hps' : IsPieces lc (σ • G) (σ • I) ps')
    (h5 : (ps.map fun p => Lists.shortlexKey (p.record G I)).Pairwise (· ≤ ·))
    (h5' : (ps'.map fun p => Lists.shortlexKey (p.record (σ • G) (σ • I))).Pairwise (· ≤ ·)) :
    ps.map (Piece.record G I) = ps'.map (Piece.record (σ • G) (σ • I)) := by
  have hperm := (hps.record_perm hlc σ hps').map Lists.shortlexKey
  rw [List.map_map, List.map_map] at hperm
  have := List.Perm.eq_of_pairwise' h5 h5' hperm
  apply List.map_injective_iff.2 Lists.shortlexKey_injective
  simp only [List.map_map]
  exact this

/-- Pieces with equal records carry equal labelled local instances: matching labels have
matching global colours and matching adjacency. -/
theorem Piece.exists_of_record_eq {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {I I' : Input n} {p p' : Piece n} (h : p.record G I = p'.record G' I') :
    ∃ g : Fin p.size → Fin p'.size, (∀ a, (p'.label (g a) : ℕ) = p.label a) ∧
      (∀ a, sigRank G I (p.enum a) = sigRank G' I' (p'.enum (g a))) ∧
      ∀ a b, G.Adj (p.enum a) (p.enum b) ↔ G'.Adj (p'.enum (g a)) (p'.enum (g b)) := by
  obtain ⟨k, e, l⟩ := p
  obtain ⟨k', e', l'⟩ := p'
  obtain ⟨hk, hY⟩ := (localRecord_inj _ _ (localInstance_pc_spec G I e l)
    (localInstance_pc_spec G' I' e' l')).1 h
  subst hk
  refine ⟨fun a => l'⁻¹ (l a), fun a => by simp, fun a => ?_, fun a b => ?_⟩
  · have := congrArg (fun Y : Coloured k => Y.vc (l a)) hY
    simpa [localInstance] using this
  · have := congrArg (fun Y : Coloured k => Y.pc (l a) (l b)) hY
    simp only [Coloured.smul_pc, localInstance, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    by_cases h1 : G.Adj (e a) (e b) <;>
      by_cases h2 : G'.Adj (e' (l'⁻¹ (l a))) (e' (l'⁻¹ (l b))) <;> simp_all

set_option linter.unusedVariables false in
/-- Every admissible output on `G` and every admissible output on a relabelled copy give the same
labelled graph (ties between equal records exchange identical components). The hypothesis `hI`
is implied by the existence of an admissible output, which labels the named vertices by their
positions. -/
theorem IsOutput.smul_eq (hlc : ∀ k, IsCanonicalRel (lc k)) {G : Graph n} {I : Input n}
    {σ π π' : Equiv.Perm (Fin n)} [DecidableRel G.Adj] [DecidableRel (σ • G).Adj]
    (hI : I.names.Nodup) (h : IsOutput lc G I π) (h' : IsOutput lc (σ • G) (σ • I) π') :
    π' • σ • G = π • G := by
  obtain ⟨ps, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨ps', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  have hps : IsPieces lc G I ps := ⟨h1, h2, h3, h4⟩
  have hps' : IsPieces lc (σ • G) (σ • I) ps' := ⟨h1', h2', h3', h4'⟩
  have hrec := hps.record_eq hlc σ hps' h5 h5'
  have hlen : ps.length = ps'.length := by simpa using congrArg List.length hrec
  have hsize : ps.map Piece.size = ps'.map Piece.size := by
    have e1 : ps.map Piece.size = (ps.map (Piece.record G I)).map fun r => r.headD 0 := by
      rw [List.map_map]
      rfl
    have e2 : ps'.map Piece.size =
        (ps'.map (Piece.record (σ • G) (σ • I))).map fun r => r.headD 0 := by
      rw [List.map_map]
      rfl
    rw [e1, e2, hrec]
  have hoff : ∀ t, ((ps.take t).map Piece.size).sum = ((ps'.take t).map Piece.size).sum := by
    intro t
    rw [List.map_take, List.map_take, hsize]
  have hlab : (σ • I).names.length = I.names.length := by simp
  have hrestp : ∀ t (ht : t < ps.length) (a : Fin ps[t].size), ps[t].enum a ∈ rest I := by
    intro t ht a
    exact mem_rest_of_mem_components ((h3 _).2 (List.mem_map_of_mem (List.getElem_mem ht)))
      (Piece.mem_support _ a)
  set ψ := (π' * σ)⁻¹ * π with hψdef
  have hψ : ∀ v w, (π v : ℕ) = π' (σ w) → ψ v = w := by
    intro v w hvw
    rw [hψdef, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply]
    exact Fin.ext hvw
  have hnamed : ∀ i (hi : i < I.names.length), ψ I.names[i] = I.names[i] := by
    intro i hi
    apply hψ
    have := h6' i (by simpa using hi)
    simp only [smul_names, List.getElem_map] at this
    rw [h6 i hi, this]
  have hpiece : ∀ t (ht : t < ps.length), ∃ f : Fin ps[t].size → Fin n,
      (∀ a, ψ (ps[t].enum a) = f a) ∧ (∀ a, f a ∈ rest I) ∧
      (∀ a, sigRank G I (ps[t].enum a) = sigRank G I (f a)) ∧
      (∀ a b, G.Adj (ps[t].enum a) (ps[t].enum b) ↔ G.Adj (f a) (f b)) ∧
      ∀ a, σ (f a) ∈ (ps'[t]'(hlen ▸ ht)).support := by
    intro t ht
    have ht' : t < ps'.length := hlen ▸ ht
    have hrt : ps[t].record G I = ps'[t].record (σ • G) (σ • I) := by
      have := List.getElem_of_eq hrec (by simpa using ht)
      simpa using this
    obtain ⟨g, hg1, hg2, hg3⟩ := Piece.exists_of_record_eq hrt
    refine ⟨fun a => σ⁻¹ (ps'[t].enum (g a)), fun a => ?_, fun a => ?_, fun a => ?_,
      fun a b => ?_, fun a => ?_⟩
    · apply hψ
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, h7 t ht, h7' t ht', hlab, hoff t, hg1]
    · rw [← mem_rest_smul_iff σ, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      exact mem_rest_of_mem_components
        ((h3' _).2 (List.mem_map_of_mem (List.getElem_mem ht'))) (Piece.mem_support _ _)
    · rw [hg2, ← sigRank_smul σ G I (σ⁻¹ (ps'[t].enum (g a))), Equiv.Perm.coe_inv,
        Equiv.apply_symm_apply]
    · rw [hg3, smul_adj]
    · rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      exact Piece.mem_support _ _
  have hcls : ∀ v, (∃ i, ∃ hi : i < I.names.length, I.names[i] = v) ∨
      ∃ t, ∃ ht : t < ps.length, ∃ a : Fin ps[t].size, ps[t].enum a = v := by
    intro v
    by_cases hv : v ∈ I.names
    · exact Or.inl (List.mem_iff_getElem.1 hv)
    · right
      have hvr : v ∈ rest I := (mem_rest_iff I v).2 hv
      have hT : compOf G I v ∈ ps.map Piece.support := (h3 _).1 (mem_image_of_mem _ hvr)
      obtain ⟨t, ht, hts⟩ := List.mem_iff_getElem.1 hT
      have ht' : t < ps.length := by simpa using ht
      have hv' : v ∈ ps[t].support := by
        have : (ps.map Piece.support)[t] = ps[t].support := List.getElem_map ..
        rw [← this, hts, mem_compOf_iff]
      obtain ⟨a, -, ha⟩ := mem_image.1 hv'
      exact ⟨t, ht', a, ha⟩
  suffices hψG : ψ • G = G by
    calc π' • σ • G = (π' * σ) • G := (mul_smul _ _ _).symm
      _ = (π' * σ) • ψ • G := by rw [hψG]
      _ = π • G := by rw [← mul_smul, hψdef, mul_inv_cancel_left]
  rw [smul_eq_iff_adj]
  intro v w
  rcases hcls v with ⟨i, hi, rfl⟩ | ⟨t, ht, a, rfl⟩ <;>
    rcases hcls w with ⟨j, hj, rfl⟩ | ⟨s, hs, b, rfl⟩
  · rw [hnamed i hi, hnamed j hj]
  · obtain ⟨f, hf1, hf2, hf3, -, -⟩ := hpiece s hs
    rw [hnamed i hi, hf1, G.adj_comm, G.adj_comm _ (f b)]
    exact ((sigRank_eq_iff G I (hrestp s hs b) (hf2 b)).1 (hf3 b)).2 _ (List.getElem_mem hi)
  · obtain ⟨f, hf1, hf2, hf3, -, -⟩ := hpiece t ht
    rw [hnamed j hj, hf1]
    exact ((sigRank_eq_iff G I (hrestp t ht a) (hf2 a)).1 (hf3 a)).2 _ (List.getElem_mem hj)
  · by_cases hts : t = s
    · subst hts
      obtain ⟨f, hf1, -, -, hf4, -⟩ := hpiece t ht
      rw [hf1, hf1]
      exact hf4 a b
    · obtain ⟨f, hf1, -, -, -, hf5⟩ := hpiece t ht
      obtain ⟨f', hf1', -, -, -, hf5'⟩ := hpiece s hs
      rw [hf1, hf1']
      constructor
      · intro hadj
        exact absurd (hps.eq_of_adj ht hs (Piece.mem_support _ a) (Piece.mem_support _ b) hadj)
          hts
      · intro hadj
        have : (σ • G).Adj (σ (f a)) (σ (f' b)) := (smul_adj_apply σ G _ _).2 hadj
        exact absurd (hps'.eq_of_adj _ _ (hf5 a) (hf5' b) this) hts

/-- In particular all admissible outputs on one input give the same labelled graph. -/
theorem IsOutput.unique (hlc : ∀ k, IsCanonicalRel (lc k)) {G : Graph n} [DecidableRel G.Adj]
    {I : Input n} (hI : I.names.Nodup) {π π' : Equiv.Perm (Fin n)} (h : IsOutput lc G I π)
    (h' : IsOutput lc G I π') : π' • G = π • G := by
  have h1 : IsOutput lc ((1 : Equiv.Perm (Fin n)) • G) ((1 : Equiv.Perm (Fin n)) • I) π' := by
    rw [one_smul _ I]
    exact h'
  have := IsOutput.smul_eq (σ := 1) hlc hI h h1
  rwa [one_smul] at this

open scoped Classical in
/-- A rule that orders the named vertices equivariantly and colours the remaining vertices
equivariantly, completed by canonical local calls, gives a canonical labelling relation on
graphs. The colours of the named vertices are not constrained. -/
theorem isCanonicalRel_of_rule (hlc : ∀ k, IsCanonicalRel (lc k)) (R : Graph n → Input n)
    (hnames : ∀ (σ : Equiv.Perm (Fin n)) (G : Graph n), (R (σ • G)).names = (R G).names.map σ)
    (hcol : ∀ (σ : Equiv.Perm (Fin n)) (G : Graph n), ∀ v ∈ rest (R G),
      (R (σ • G)).col (σ v) = (R G).col v)
    (hRn : ∀ G, (R G).names.Nodup) : IsCanonicalRel (fun G π => IsOutput lc G (R G) π) := by
  intro σ π π' G h h'
  have h'' : IsOutput lc (σ • G) (σ • R G) π' := by
    refine (IsOutput.congr_input ?_ ?_).1 h'
    · rw [hnames, smul_names]
    · intro v hv
      have hv' : v ∈ rest (σ • R G) := by
        simpa [rest, hnames] using hv
      rw [rest_smul] at hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv'
      simpa using hcol σ G w hw
  exact IsOutput.smul_eq hlc (hRn G) h h''

end GraphLinear.Residual
