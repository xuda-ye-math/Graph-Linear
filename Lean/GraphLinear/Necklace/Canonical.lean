import GraphLinear.Forest.FreeForestTrav
import GraphLinear.Forest.Ranks
import GraphLinear.Necklace.Presentation

/-!
# Canonical words of necklaces under a change of letters

A strictly monotone change of letters commutes with the canonical dihedral word
(`dihedralMin_map`, records lem::necklaces): it maps the dihedral words of a word onto those of
the image and preserves the lexicographic order. In a collection of necklaces the cycle vertices
are the roots of the forest, which form the level of depth `0`; hence the canonical word of the
level ranks of a cycle is its canonical word of codes read through the rank among the root codes
(`dihedralMin_map_levelRank_of`), given the rank form of the level ranks.

The labellings read off canonical traversals of two collections with equal multisets of
canonical cycle words give the same labelled graph (`smul_eq_of_isTrav_of`, the decode route):
the cycles come in one order of their words, each read from a start and in a direction that
realize its word, and the attached trees are read canonically. With the invariance of the cycle
words (`codes_eq_of_smul_eq`) this gives the isomorphism criterion (`iso_iff_codes_eq`) and the
canonicity of `canonRel` (`canonRel_isCanonicalRel`); every well-formed collection has a
canonical traversal (`exists_canonRel`). The `_of` forms take the statements on rooted codes and
canonical traversals (`exists_isCanonTrav`, `IsCanonTrav.nodup_mem`, `labelled_eq_iff`,
`levelRank_eq_rankIn`) as hypotheses.
-/

namespace GraphLinear.Necklace

open Finset

/-- A change of letters that is strictly monotone on the letters of two words preserves their
lexicographic order. -/
theorem lex_map {β γ : Type*} [LT β] [LT γ] {f : β → γ} {s : Set β}
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) :
    ∀ {u v : List β}, (∀ x ∈ u, x ∈ s) → (∀ x ∈ v, x ∈ s) → List.Lex (· < ·) u v →
      List.Lex (· < ·) (u.map f) (v.map f)
  | _, _, _, _, .nil => .nil
  | _, _, hu, hv, .cons h =>
    .cons (lex_map hf (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx])) h)
  | _, _, hu, hv, .rel h => .rel (hf _ (hu _ (by simp)) _ (hv _ (by simp)) h)

theorem dihedralWords_map {β γ : Type*} (f : β → γ) (w : List β) :
    dihedralWords (w.map f) = (dihedralWords w).map (List.map f) := by
  simp [dihedralWords, List.map_flatMap, List.map_rotate, List.length_map]

/-- Words of codes and words of ranks have corresponding canonical words. -/
theorem dihedralMin_map {β γ : Type*} [LinearOrder β] [LinearOrder γ] {f : β → γ} {w : List β}
    (hf : StrictMonoOn f {b | b ∈ w}) : dihedralMin (w.map f) = (dihedralMin w).map f := by
  have hmem : ∀ u ∈ dihedralWords w, ∀ x ∈ u, x ∈ {b | b ∈ w} := by
    intro u hu x hx
    obtain ⟨i, -, rfl | rfl⟩ := mem_dihedralWords.1 hu
    · exact List.mem_rotate.1 hx
    · exact List.mem_reverse.1 (List.mem_rotate.1 hx)
  obtain ⟨hm, hmin⟩ := dihedralMin_spec w
  have key : (dihedralWords (w.map f)).min? = some ((dihedralMin w).map f) := by
    rw [dihedralWords_map, List.min?_eq_some_iff]
    refine ⟨List.mem_map_of_mem hm, fun b hb => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
    rcases (hmin u hu).lt_or_eq with h | h
    · exact le_of_lt (lex_map (fun a ha b hb hab => hf ha hb hab) (hmem _ hm) (hmem _ hu) h)
    · rw [h]
  rw [dihedralMin, key, Option.getD_some]

namespace Necklaces

variable {N : ℕ}

/-- The canonical word of the depth-0 ranks of a cycle is the canonical word of its codes read
through the rank of codes among the root codes, given that the level ranks are the ranks of the
codes within their level (`levelRank_eq_rankIn`). -/
theorem dihedralMin_map_levelRank_of {X : Necklaces N} (hX : X.WellFormed)
    (hrank : ∀ v, X.forest.levelRank v = Rank.rankIn
      ((univ.filter fun w => X.forest.depth w = X.forest.depth v).image X.forest.code)
        (X.forest.code v))
    {c : List (Fin N)} (hc : c ∈ X.cycles) :
    dihedralMin (c.map X.forest.levelRank) =
      (X.cycleCode c).map (Rank.rankIn (X.forest.roots.image X.forest.code)) := by
  set F := X.forest
  set R := F.roots.image F.code
  have hroot : ∀ v ∈ c, F.parent v = none := fun v hv =>
    (hX.2.2.2 v).2 (List.mem_flatten.2 ⟨c, hc, hv⟩)
  have hlevel : ∀ v ∈ c, univ.filter (fun w => F.depth w = F.depth v) = F.roots := by
    intro v hv
    ext w
    rw [mem_filter, Forest.RForest.mem_roots, (Forest.RForest.depth_eq_zero_iff).2 (hroot v hv),
      Forest.RForest.depth_eq_zero_iff]
    simp
  have hmap : c.map F.levelRank = (c.map F.code).map (Rank.rankIn R) := by
    rw [List.map_map]
    refine List.map_congr_left fun v hv => ?_
    rw [hrank v, hlevel v hv]
    rfl
  rw [hmap, Necklaces.cycleCode]
  refine dihedralMin_map fun a ha b _ hab => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  exact (Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _
    (Forest.RForest.mem_roots.2 (hroot v hv)))).2 hab

/-! ### Canonical traversals -/

/-- A canonical traversal of a collection, unpacked: the cycles in an order of their canonical
words, each with a reading that realizes its word and canonical traversals of the attached
trees along the reading. -/
theorem IsTrav.unpack {X : Necklaces N} {τ : List (Fin N)} (h : X.IsTrav τ) :
    ∃ (cs : List (List (Fin N))) (ps : List (List (Fin N) × List (List (Fin N)))),
      cs.Perm X.cycles ∧
      (cs.map fun c => Lists.shortlexKey (X.cycleCode c)).Pairwise (· ≤ ·) ∧
      List.Forall₂ (fun c p => DihedralEquiv c p.1 ∧ p.1.map X.forest.code = X.cycleCode c ∧
        List.Forall₂ X.forest.IsCanonTrav p.1 p.2) cs ps ∧
      τ = (ps.map Prod.snd).flatten.flatten := by
  obtain ⟨cs, ts, hperm, hsort, htr, rfl⟩ := h
  obtain ⟨ps, hps, rfl⟩ := Forest.forall₂_exists_split
    (R := fun c (p : List (Fin N) × List (List (Fin N))) => DihedralEquiv c p.1 ∧
      p.1.map X.forest.code = X.cycleCode c ∧ List.Forall₂ X.forest.IsCanonTrav p.1 p.2)
    (f := fun p : List (Fin N) × List (List (Fin N)) => p.2.flatten)
    (htr.imp fun _ _ ⟨c', ts', h1, h2, h3, h4⟩ => ⟨(c', ts'), ⟨h1, h2, h3⟩, h4⟩)
  refine ⟨cs, ps, hperm, hsort, hps, ?_⟩
  rw [List.flatten_flatten, List.map_map]
  rfl

theorem exists_cycAdj_iff {X : Necklaces N} {cs : List (List (Fin N))}
    {ps : List (List (Fin N) × List (List (Fin N)))} (hperm : cs.Perm X.cycles)
    (h : List.Forall₂ (fun c p => DihedralEquiv c p.1) cs ps) {a b : Fin N} :
    (∃ c ∈ X.cycles, CycAdj c a b) ↔ ∃ c ∈ ps.map Prod.fst, CycAdj c a b := by
  constructor
  · rintro ⟨c, hc, hab⟩
    obtain ⟨p, hp, hcp⟩ := Forest.Forall₂.exists_mem_right h (hperm.mem_iff.2 hc)
    exact ⟨p.1, List.mem_map_of_mem hp, (cycAdj_of_dihedralEquiv hcp).2 hab⟩
  · rintro ⟨c', hc', hab⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨c, hc, hcp⟩ := Forest.Forall₂.exists_mem_left h hp
    exact ⟨c, hperm.mem_iff.1 hc, (cycAdj_of_dihedralEquiv hcp).1 hab⟩

theorem perm_flatten_of_forall₂ {cs : List (List (Fin N))}
    {ps : List (List (Fin N) × List (List (Fin N)))}
    (h : List.Forall₂ (fun c p => DihedralEquiv c p.1) cs ps) :
    (ps.map Prod.fst).flatten.Perm cs.flatten := by
  induction h with
  | nil => exact .nil
  | cons hcp _ ih => exact hcp.perm.append ih

theorem roots_of_readings {X : Necklaces N} (hX : X.WellFormed) {cs : List (List (Fin N))}
    {ps : List (List (Fin N) × List (List (Fin N)))} (hperm : cs.Perm X.cycles)
    (h : List.Forall₂ (fun c p => DihedralEquiv c p.1) cs ps) :
    (ps.map Prod.fst).flatten.Nodup ∧
      ∀ r, r ∈ (ps.map Prod.fst).flatten ↔ r ∈ X.forest.roots := by
  have hp := (perm_flatten_of_forall₂ h).trans hperm.flatten
  refine ⟨hp.nodup_iff.2 hX.1, fun r => ?_⟩
  rw [hp.mem_iff, Forest.RForest.mem_roots, hX.2.2.2]

theorem canonTravs_of_readings {X : Necklaces N} {cs : List (List (Fin N))}
    {ps : List (List (Fin N) × List (List (Fin N)))}
    (h : List.Forall₂ (fun c p => DihedralEquiv c p.1 ∧ p.1.map X.forest.code = X.cycleCode c ∧
      List.Forall₂ X.forest.IsCanonTrav p.1 p.2) cs ps) :
    List.Forall₂ X.forest.IsCanonTrav (ps.map Prod.fst).flatten (ps.map Prod.snd).flatten := by
  refine List.rel_flatten (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun p hp => ?_)))
  obtain ⟨c, -, hcp⟩ := Forest.Forall₂.exists_mem_left h hp
  exact hcp.2.2

/-- The labellings read off canonical traversals of two well-formed collections with equal
multisets of canonical cycle words give the same labelled graph, given the statements on rooted
codes. -/
theorem smul_eq_of_isTrav_of
    (hnm : ∀ F : Forest.RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : Forest.RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ',
      F.IsCanonTrav v τ → F'.IsCanonTrav w τ' →
        (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w))
    {X Y : Necklaces N} (hX : X.WellFormed) (hY : Y.WellFormed) {τ τ' : List (Fin N)}
    {π π' : Equiv.Perm (Fin N)} (hτ : X.IsTrav τ) (hτ' : Y.IsTrav τ')
    (hπ : Forest.TravLabels τ π) (hπ' : Forest.TravLabels τ' π') (hc : X.codes = Y.codes) :
    π • X.toMGraph = π' • Y.toMGraph := by
  obtain ⟨cs, ps, hperm, hsort, hps, rfl⟩ := hτ.unpack
  obtain ⟨cs', ps', hperm', hsort', hps', rfl⟩ := hτ'.unpack
  have hcodes : cs.map X.cycleCode = cs'.map Y.cycleCode := by
    have hp : (cs.map X.cycleCode).Perm (cs'.map Y.cycleCode) := by
      have h1 := hc
      unfold codes at h1
      exact ((hperm.map _).trans (Multiset.coe_eq_coe.1 h1)).trans (hperm'.map _).symm
    exact List.Perm.eq_of_pairwise (le := fun a b => Lists.shortlexKey a ≤ Lists.shortlexKey b)
      (fun a b _ _ h1 h2 => Lists.shortlexKey_injective (le_antisymm h1 h2))
      (List.pairwise_map.2 (List.pairwise_map.1 hsort))
      (List.pairwise_map.2 (List.pairwise_map.1 hsort')) hp
  have hcc := Forest.forall₂_of_map_eq hcodes
  have hpp : List.Forall₂ (fun p q => p.1.map X.forest.code = q.1.map Y.forest.code) ps ps' :=
    Forest.forall₂_square (fun _ _ _ _ h h' he => by rw [h.2.1, h'.2.1, he]) hps hps' hcc
  have hrc : List.Forall₂ (fun r r' => X.forest.code r = Y.forest.code r')
      (ps.map Prod.fst).flatten (ps'.map Prod.fst).flatten :=
    List.rel_flatten (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (hpp.imp fun _ _ h => Forest.forall₂_of_map_eq h)))
  have hdX := hps.imp fun _ _ h => h.1
  have hdY := hps'.imp fun _ _ h => h.1
  obtain ⟨hndX, hrX⟩ := roots_of_readings hX hperm hdX
  obtain ⟨hndY, hrY⟩ := roots_of_readings hY hperm' hdY
  obtain ⟨hσF, hσr⟩ := Forest.smul_eq_of_canonTravs hnm hlab hX.2.2.1 hY.2.2.1 hndX hndY hrX hrY
    (canonTravs_of_readings hps) (canonTravs_of_readings hps') hrc hπ hπ'
  set σ := π'⁻¹ * π
  have hcyc : (ps.map Prod.fst).map (List.map σ) = ps'.map Prod.fst := by
    refine Forest.eq_of_flatten_eq ?_ (by rw [← List.map_flatten, hσr])
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 (hpp.imp fun p q h => ?_)))
    rw [List.length_map, ← List.length_map (f := X.forest.code), h, List.length_map]
  have hσX : σ • X.toMGraph = Y.toMGraph := by
    refine Forest.MGraph.ext ?_ (funext fun v => ?_)
    · ext a b
      obtain ⟨a, rfl⟩ := σ.surjective a
      obtain ⟨b, rfl⟩ := σ.surjective b
      rw [Forest.MGraph.smul_graph, smul_adj_apply, adj_toMGraph, adj_toMGraph, ← hσF]
      simp only [Forest.RForest.parent_smul_apply, Option.map_eq_some_iff, σ.injective.eq_iff,
        exists_eq_right, σ.injective.ne_iff]
      refine and_congr Iff.rfl (or_congr ?_ Iff.rfl)
      rw [exists_cycAdj_iff hperm hdX, exists_cycAdj_iff hperm' hdY, ← hcyc]
      simp only [List.mem_map, exists_exists_and_eq_and, cycAdj_map_iff σ.injective]
    · show X.forest.mark (σ⁻¹ v) = Y.forest.mark v
      rw [← hσF]
      rfl
  rw [← hσX, ← mul_smul, mul_inv_cancel_left]

/-- Every well-formed collection has a canonical traversal, which enumerates the vertices once,
given canonical traversals of rooted subtrees. -/
theorem exists_isTrav_of
    (htrav : ∀ F : Forest.RForest N, F.Acyclic → ∀ v, ∃ τ, F.IsCanonTrav v τ)
    (hnm : ∀ F : Forest.RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    {X : Necklaces N} (hX : X.WellFormed) : ∃ τ, X.IsTrav τ ∧ τ.Nodup ∧ ∀ v, v ∈ τ := by
  classical
  set F := X.forest
  have hF : F.Acyclic := hX.2.2.1
  have hreal : ∀ c : List (Fin N), ∃ c', DihedralEquiv c c' ∧ c'.map F.code = X.cycleCode c := by
    intro c
    obtain ⟨i, hi | hi⟩ := dihedralEquiv_dihedralMin (c.map F.code)
    · exact ⟨c.rotate i, ⟨i, Or.inl rfl⟩, by rw [List.map_rotate, cycleCode, hi]⟩
    · exact ⟨c.reverse.rotate i, ⟨i, Or.inr rfl⟩,
        by rw [List.map_rotate, List.map_reverse, cycleCode, hi]⟩
  choose real hreal using hreal
  choose trav htr using htrav F hF
  set cs := X.cycles.mergeSort fun a b =>
    decide (Lists.shortlexKey (X.cycleCode a) ≤ Lists.shortlexKey (X.cycleCode b))
  have hperm : cs.Perm X.cycles := List.mergeSort_perm _ _
  set ps := cs.map fun c => (real c, (real c).map trav)
  have hps : List.Forall₂ (fun c p => DihedralEquiv c p.1 ∧ p.1.map F.code = X.cycleCode c ∧
      List.Forall₂ F.IsCanonTrav p.1 p.2) cs ps :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c _ => ⟨(hreal c).1, (hreal c).2,
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r _ => htr r)⟩)
  obtain ⟨hnd, hroots⟩ := roots_of_readings hX hperm (hps.imp fun _ _ h => h.1)
  have hnm' : List.Forall₂ (fun r u => u.Nodup ∧ ∀ w, w ∈ u ↔ w ∈ F.desc r)
      (ps.map Prod.fst).flatten (ps.map Prod.snd).flatten :=
    (canonTravs_of_readings hps).imp fun r u h => ⟨(hnm F hF r u h).1, (hnm F hF r u h).2.1⟩
  obtain ⟨hnd', hmem⟩ := Forest.RForest.nodup_flatten_of_forall₂ hF hnd
    (fun r hr => (hroots r).1 hr) hnm'
  refine ⟨(ps.map Prod.snd).flatten.flatten, ⟨cs, cs.map fun c => ((real c).map trav).flatten,
    hperm, List.pairwise_map.2 (Forest.pairwise_mergeSort_key _ _),
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c _ => ⟨real c, (real c).map trav,
      (hreal c).1, (hreal c).2, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r _ =>
        htr r), rfl⟩), ?_⟩, hnd', fun v => ?_⟩
  · rw [List.flatten_flatten, List.map_map, List.map_map]
    rfl
  · rw [hmem]
    obtain ⟨r, ⟨hr, hv⟩, -⟩ := Forest.RForest.existsUnique_root_mem_desc hF v
    exact ⟨r, (hroots r).2 hr, hv⟩

/-- Every well-formed collection has an admissible canonical labelling of its marked graph,
given canonical traversals of rooted subtrees. -/
theorem exists_canonRel_of
    (htrav : ∀ F : Forest.RForest N, F.Acyclic → ∀ v, ∃ τ, F.IsCanonTrav v τ)
    (hnm : ∀ F : Forest.RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    {X : Necklaces N} (hX : X.WellFormed) : ∃ π, canonRel X.toMGraph π := by
  obtain ⟨τ, hτ, hnd, hall⟩ := exists_isTrav_of htrav hnm hX
  obtain ⟨π, hπ⟩ := Forest.exists_travLabels hnd hall
  exact ⟨π, X, hX, rfl, τ, hτ, hπ⟩

/-- Two well-formed collections are isomorphic exactly when their multisets of canonical words
agree, given the statements on rooted codes and canonical traversals. -/
theorem iso_iff_codes_eq_of
    (htrav : ∀ F : Forest.RForest N, F.Acyclic → ∀ v, ∃ τ, F.IsCanonTrav v τ)
    (hnm : ∀ F : Forest.RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : Forest.RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ',
      F.IsCanonTrav v τ → F'.IsCanonTrav w τ' →
        (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w))
    {X Y : Necklaces N} (hX : X.WellFormed) (hY : Y.WellFormed) :
    (∃ σ : Equiv.Perm (Fin N), σ • X.toMGraph = Y.toMGraph) ↔ X.codes = Y.codes := by
  constructor
  · rintro ⟨σ, h⟩
    exact codes_eq_of_smul_eq hX hY h
  · intro hc
    obtain ⟨τ, hτ, hnd, hall⟩ := exists_isTrav_of htrav hnm hX
    obtain ⟨τ', hτ', hnd', hall'⟩ := exists_isTrav_of htrav hnm hY
    obtain ⟨π, hπ⟩ := Forest.exists_travLabels hnd hall
    obtain ⟨π', hπ'⟩ := Forest.exists_travLabels hnd' hall'
    have h := smul_eq_of_isTrav_of hnm hlab hX hY hτ hτ' hπ hπ' hc
    refine ⟨π'⁻¹ * π, ?_⟩
    rw [mul_smul, h, inv_smul_smul]

/-- The labellings read off canonical traversals of well-formed collections are canonical, given
the statements on rooted codes. -/
theorem canonRel_isCanonicalRel_of
    (hnm : ∀ F : Forest.RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : Forest.RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ',
      F.IsCanonTrav v τ → F'.IsCanonTrav w τ' →
        (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w)) :
    IsCanonicalRel (canonRel (N := N)) := by
  rintro σ π π' Y ⟨X, hX, rfl, τ, hτ, hπ⟩ ⟨X', hX', hX'Y, τ', hτ', hπ'⟩
  have hc := codes_eq_of_smul_eq hX hX' hX'Y.symm
  have h := smul_eq_of_isTrav_of hnm hlab hX hX' hτ hτ' hπ hπ' hc
  rw [hX'Y] at h
  exact h.symm

/-! ### The statements for necklaces -/

/-- Two collections are isomorphic exactly when their multisets of canonical words agree. -/
theorem iso_iff_codes_eq {X Y : Necklaces N} (hX : X.WellFormed) (hY : Y.WellFormed) :
    (∃ σ : Equiv.Perm (Fin N), σ • X.toMGraph = Y.toMGraph) ↔ X.codes = Y.codes :=
  iso_iff_codes_eq_of (fun _ hF v => Forest.RForest.exists_isCanonTrav hF v)
    (fun _ hF _ _ h => Forest.RForest.IsCanonTrav.nodup_mem hF h)
    (fun _ _ hF hF' _ _ _ _ h h' => Forest.RForest.labelled_eq_iff hF hF' h h') hX hY

/-- The labellings read off canonical traversals of collections of necklaces are canonical. -/
theorem canonRel_isCanonicalRel : IsCanonicalRel (canonRel (N := N)) :=
  canonRel_isCanonicalRel_of (fun _ hF _ _ h => Forest.RForest.IsCanonTrav.nodup_mem hF h)
    (fun _ _ hF hF' _ _ _ _ h h' => Forest.RForest.labelled_eq_iff hF hF' h h')

/-- Every well-formed collection has an admissible canonical labelling of its marked graph. -/
theorem exists_canonRel {X : Necklaces N} (hX : X.WellFormed) :
    ∃ π, canonRel X.toMGraph π :=
  exists_canonRel_of (fun _ hF v => Forest.RForest.exists_isCanonTrav hF v)
    (fun _ hF _ _ h => Forest.RForest.IsCanonTrav.nodup_mem hF h) hX

/-- The canonical word of the depth-0 ranks of a cycle (what the procedure computes) is the
canonical word of its codes read through the rank of codes among the root codes. -/
theorem dihedralMin_map_levelRank {X : Necklaces N} (hX : X.WellFormed) {c : List (Fin N)}
    (hc : c ∈ X.cycles) :
    dihedralMin (c.map X.forest.levelRank) =
      (X.cycleCode c).map (Rank.rankIn (X.forest.roots.image X.forest.code)) :=
  dihedralMin_map_levelRank_of hX (fun v => Forest.RForest.levelRank_eq_rankIn hX.2.2.1 v) hc

end Necklaces

end GraphLinear.Necklace
