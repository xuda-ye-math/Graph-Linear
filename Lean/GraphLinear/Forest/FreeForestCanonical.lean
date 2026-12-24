import GraphLinear.Forest.FreeForest

/-!
# Canonical labellings of forests of free trees

The decode route of records lem::forest for marked forests of free trees. Two canonical
traversals of rooted forests whose root sequences have equal codes position by position read off
labellings aligned by an isomorphism that also aligns the root sequences
(`smul_eq_of_canonTravs`). For forests of free trees the root sequence of a canonical traversal
is determined by the multiset of tree codes (sorted lists with equal multisets are equal), and
the blocks of centres are carried along. Hence the labellings read off canonical traversals of
forests with equal multisets of tree codes give the same labelled forest
(`smul_eq_of_isFreeForestTrav_of`): this is the canonicity of `freeForestCanonRel`
(`freeForestCanonRel_isCanonicalRel`) and the characterization of isomorphism by tree codes. The
`_of` forms take the statements on rooted codes (`isCode_code`, `IsCanonTrav.nodup_mem`,
`labelled_eq_iff`) as hypotheses.
-/

namespace GraphLinear.Forest

open Finset

variable {N : ℕ}

theorem Forall₂.exists_mem_right {α β : Type*} {R : α → β → Prop} {as : List α}
    {bs : List β} (h : List.Forall₂ R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, by simp [hb], hR⟩

theorem Forall₂.imp_mem {α β : Type*} {R S : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) (hS : ∀ a ∈ as, ∀ b ∈ bs, R a b → S a b) :
    List.Forall₂ S as bs := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (hS _ (by simp) _ (by simp) hab)
      (ih fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))

theorem forall₂_swap {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : List.Forall₂ (fun b a => R a b) bs as := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons hab ih

theorem forall₂_of_map_eq {α β γ : Type*} {f : α → γ} {g : β → γ} {as : List α} {bs : List β}
    (h : as.map f = bs.map g) : List.Forall₂ (fun a b => f a = g b) as bs := by
  have h' : List.Forall₂ (· = ·) (as.map f) (bs.map g) := by
    rw [List.forall₂_eq_eq_eq]
    exact h
  exact List.forall₂_map_right_iff.1 (List.forall₂_map_left_iff.1 h')

theorem map_eq_of_forall₂ {α β : Type*} {f : α → β} {as : List α} {bs : List β}
    (h : List.Forall₂ (fun a b => f a = b) as bs) : as.map f = bs := by
  have h' : List.Forall₂ (· = ·) (as.map f) bs := List.forall₂_map_left_iff.2 h
  rwa [List.forall₂_eq_eq_eq] at h'

/-! ### The decode core for rooted forests -/

/-- Canonical traversals of all the subtrees of two acyclic rooted forests, along root sequences
listing every root once with equal codes position by position, read off labellings aligned by an
isomorphism of the forests that also aligns the root sequences. -/
theorem smul_eq_of_canonTravs
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ', F.IsCanonTrav v τ →
      F'.IsCanonTrav w τ' → (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w))
    {F F' : RForest N} (hF : F.Acyclic) (hF' : F'.Acyclic) {rs rs' : List (Fin N)}
    {us us' : List (List (Fin N))} (hrs : rs.Nodup) (hrs' : rs'.Nodup)
    (hroots : ∀ r, r ∈ rs ↔ r ∈ F.roots) (hroots' : ∀ r, r ∈ rs' ↔ r ∈ F'.roots)
    (htr : List.Forall₂ F.IsCanonTrav rs us) (htr' : List.Forall₂ F'.IsCanonTrav rs' us')
    (hcodes : List.Forall₂ (fun r r' => F.code r = F'.code r') rs rs')
    {π π' : Equiv.Perm (Fin N)} (hπ : TravLabels us.flatten π) (hπ' : TravLabels us'.flatten π') :
    (π'⁻¹ * π) • F = F' ∧ rs.map (π'⁻¹ * π) = rs' := by
  set σ := π'⁻¹ * π
  have hnm₁ := htr.imp fun r u h => hnm F hF r u h
  have hnm₂ := htr'.imp fun r u h => hnm F' hF' r u h
  have hall : ∀ {F : RForest N} {rs : List (Fin N)} {us : List (List (Fin N))}, F.Acyclic →
      (∀ r, r ∈ rs ↔ r ∈ F.roots) → rs.Nodup →
      List.Forall₂ (fun r u => u.Nodup ∧ (∀ w, w ∈ u ↔ w ∈ F.desc r) ∧ u.head? = some r) rs us →
      us.flatten.Nodup ∧ (∀ w, w ∈ us.flatten) ∧ ∀ u ∈ us, F.ParentClosed u := by
    intro F rs us hF hroots hrs h
    obtain ⟨hnd, hmem⟩ := RForest.nodup_flatten_of_forall₂ hF hrs (fun r hr => (hroots r).1 hr)
      (h.imp fun _ _ h => ⟨h.1, h.2.1⟩)
    refine ⟨hnd, fun w => ?_, fun u hu => ?_⟩
    · obtain ⟨r, ⟨hr, hw⟩, -⟩ := RForest.existsUnique_root_mem_desc hF w
      exact (hmem w).2 ⟨r, (hroots r).2 hr, hw⟩
    · obtain ⟨r, hr, hru⟩ := Forall₂.exists_mem_left h hu
      exact RForest.parentClosed_of_mem_iff (RForest.mem_roots.1 ((hroots r).1 hr)) hru.2.1
  obtain ⟨hnd, hcov, hcl⟩ := hall hF hroots hrs hnm₁
  obtain ⟨hnd', hcov', hcl'⟩ := hall hF' hroots' hrs' hnm₂
  have hpieces : List.Forall₂ (fun u u' => F.labelled u = F'.labelled u') us us' :=
    forall₂_square (fun r u r' u' h h' hc => (hlab F F' hF hF' r r' u u' h h').2 hc) htr htr'
      hcodes
  have hl := RForest.labelled_flatten_eq hnd hnd' hcl hcl' hpieces
  have hσ : us.flatten.map σ = us'.flatten :=
    hπ.map_eq hπ' (length_eq_of_nodup hnd hcov) (length_eq_of_nodup hnd' hcov')
  refine ⟨RForest.smul_eq_of_labelled_eq_of_map hnd hcov hnd' hcov' hl hσ, ?_⟩
  have hus : us.map (List.map σ) = us' := by
    refine eq_of_flatten_eq (List.forall₂_map_left_iff.2 (hpieces.imp fun u u' h => ?_)) ?_
    · rw [List.length_map, ← RForest.length_labelled F, h, RForest.length_labelled]
    · rw [← List.map_flatten, hσ]
  have hhead : List.Forall₂ (fun r r' => σ r = r') rs rs' := by
    refine forall₂_square (R := fun (u : List (Fin N)) (r : Fin N) => u.head? = some r)
      (S := fun (u : List (Fin N)) (r : Fin N) => u.head? = some r)
      (T := fun u u' => u.map σ = u')
      (fun u r u' r' h h' he => ?_) (forall₂_swap (hnm₁.imp fun _ _ h => h.2.2))
      (forall₂_swap (hnm₂.imp fun _ _ h => h.2.2)) ?_
    · have : (u.map σ).head? = some (σ r) := by rw [List.head?_map, h]; rfl
      rw [he, h'] at this
      exact (Option.some_injective _ this).symm
    · rw [← hus]
      exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl)
  exact map_eq_of_forall₂ hhead

/-! ### Forests of free trees -/

/-- A canonical traversal of a marked forest of free trees, unpacked: blocks of centres sorted by
their free codes, each sorted by codes, and canonical traversals of the subtrees of the centres
in that order. -/
theorem IsFreeForestTrav.unpack {X : MGraph N} {τ : List (Fin N)} (h : IsFreeForestTrav X τ) :
    ∃ (cs : List (List (Fin N))) (uss : List (List (List (Fin N)))),
      IsCentreBlocks X.graph cs ∧
      (cs.map fun t => node 0 (t.map (rootedForest X).code : Multiset (List ℕ))).Pairwise
        (· ≤ ·) ∧
      (∀ t ∈ cs, (t.map (rootedForest X).code).Pairwise (· ≤ ·)) ∧
      List.Forall₂ (List.Forall₂ (rootedForest X).IsCanonTrav) cs uss ∧
      τ = uss.flatten.flatten := by
  obtain ⟨cs, ts, h1, h2, h3, h4, h5, rfl⟩ := h
  have hsort : ∀ t ∈ cs, (t.map (rootedForest X).code).Pairwise (· ≤ ·) := by
    intro t ht
    obtain ⟨τ, -, hτ⟩ := Forall₂.exists_mem_right h5 ht
    exact hτ.1
  obtain ⟨uss, huss, rfl⟩ := forall₂_exists_split (h5.imp fun t τ h => h.2)
  exact ⟨cs, uss, ⟨h1, h2, h3⟩, h4, hsort, huss, by rw [List.flatten_flatten]⟩

/-- The blocks of centres of canonical traversals of two forests with equal multisets of tree
codes have equal code lists, position by position. -/
theorem blockCodes_forall₂
    (hcode : ∀ F : RForest N, F.Acyclic → ∀ v, IsCode (F.code v))
    {X Y : MGraph N} {cs cs' : List (List (Fin N))}
    (hB : IsCentreBlocks X.graph cs) (hB' : IsCentreBlocks Y.graph cs')
    (hs : (cs.map fun t => node 0 (t.map (rootedForest X).code : Multiset (List ℕ))).Pairwise
      (· ≤ ·))
    (hs' : (cs'.map fun t => node 0 (t.map (rootedForest Y).code : Multiset (List ℕ))).Pairwise
      (· ≤ ·))
    (hb : ∀ t ∈ cs, (t.map (rootedForest X).code).Pairwise (· ≤ ·))
    (hb' : ∀ t ∈ cs', (t.map (rootedForest Y).code).Pairwise (· ≤ ·))
    (hc : treeCodes X = treeCodes Y) :
    List.Forall₂ (fun t t' => t.map (rootedForest X).code = t'.map (rootedForest Y).code)
      cs cs' := by
  have hF : (rootedForest X).Acyclic := (rootAt_forestCentre_spec (G := X.graph) X.mark).1
  have hF' : (rootedForest Y).Acyclic := (rootAt_forestCentre_spec (G := Y.graph) Y.mark).1
  have e := (blockCodes_eq_treeCodes hB).trans (hc.trans (blockCodes_eq_treeCodes hB').symm)
  have heq := (Multiset.coe_eq_coe.1 e).eq_of_pairwise' hs hs'
  refine Forall₂.imp_mem (forall₂_of_map_eq heq) fun t ht t' ht' h => ?_
  rw [node_inj (by simpa using fun c _ => hcode _ hF c)
    (by simpa using fun c _ => hcode _ hF' c)] at h
  exact (Multiset.coe_eq_coe.1 h.2).eq_of_pairwise' (hb t ht) (hb' t' ht')

/-- A marked forest is determined by its rooted forest and its blocks of centres. -/
theorem smul_eq_of_rootedForest {X Y : MGraph N} (hX : X.graph.IsAcyclic)
    (hY : Y.graph.IsAcyclic) {cs cs' : List (List (Fin N))} (hB : IsCentreBlocks X.graph cs)
    (hB' : IsCentreBlocks Y.graph cs') {σ : Equiv.Perm (Fin N)}
    (hF : σ • rootedForest X = rootedForest Y) (hcs : cs.map (List.map σ) = cs') :
    σ • X = Y := by
  have hC : forestCentre Y.graph = (forestCentre X.graph).map σ.toEmbedding := by
    rw [← (rootedForest_spec hY).2, ← hF, RForest.roots_smul, (rootedForest_spec hX).2]
  have hCm : ∀ a, σ a ∈ forestCentre Y.graph ↔ a ∈ forestCentre X.graph := by
    intro a
    rw [hC, mem_map_equiv]
    simp
  have hpar : ∀ a b, (rootedForest Y).parent (σ a) = some (σ b) ↔
      (rootedForest X).parent a = some b := by
    intro a b
    rw [← hF, RForest.parent_smul_apply, Option.map_eq_some_iff]
    exact ⟨fun ⟨c, hc, he⟩ => σ.injective he ▸ hc, fun h => ⟨b, h, rfl⟩⟩
  refine MGraph.ext ?_ (funext fun v => ?_)
  · ext a b
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [MGraph.smul_graph, smul_adj_apply, adj_iff_rootAt hX X.mark,
      adj_iff_rootAt hY Y.mark]
    change _ ↔ (rootedForest Y).parent (σ a) = some (σ b) ∨
      (rootedForest Y).parent (σ b) = some (σ a) ∨ _
    rw [hpar, hpar, hCm, hCm, σ.injective.ne_iff]
    refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor
    · rintro ⟨ha, hb, hr⟩
      refine ⟨ha, hb, (hB'.reachable_iff ((hCm a).2 ha) ((hCm b).2 hb)).2 ?_⟩
      obtain ⟨t, ht, hat, hbt⟩ := (hB.reachable_iff ha hb).1 hr
      exact ⟨t.map σ, hcs ▸ List.mem_map_of_mem ht, List.mem_map_of_mem hat,
        List.mem_map_of_mem hbt⟩
    · rintro ⟨ha, hb, hr⟩
      refine ⟨ha, hb, (hB.reachable_iff ha hb).2 ?_⟩
      obtain ⟨t', ht', hat, hbt⟩ := (hB'.reachable_iff ((hCm a).2 ha) ((hCm b).2 hb)).1 hr
      rw [← hcs] at ht'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      refine ⟨t, ht, ?_, ?_⟩
      · obtain ⟨x, hx, he⟩ := List.mem_map.1 hat
        exact σ.injective he ▸ hx
      · obtain ⟨x, hx, he⟩ := List.mem_map.1 hbt
        exact σ.injective he ▸ hx
  · have := congrArg (fun F : RForest N => F.mark v) hF
    simp only [RForest.smul_mark, rootedForest, rootAt] at this
    simp only [MGraph.smul_mark]
    omega

/-- The labellings read off canonical traversals of two marked forests of free trees with equal
multisets of tree codes give the same labelled forest, given the statements on rooted codes. -/
theorem smul_eq_of_isFreeForestTrav_of
    (hcode : ∀ F : RForest N, F.Acyclic → ∀ v, IsCode (F.code v))
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ', F.IsCanonTrav v τ →
      F'.IsCanonTrav w τ' → (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w))
    {X Y : MGraph N} (hX : X.graph.IsAcyclic) (hY : Y.graph.IsAcyclic) {τ τ' : List (Fin N)}
    {π π' : Equiv.Perm (Fin N)} (hτ : IsFreeForestTrav X τ) (hτ' : IsFreeForestTrav Y τ')
    (hπ : TravLabels τ π) (hπ' : TravLabels τ' π') (hc : treeCodes X = treeCodes Y) :
    π • X = π' • Y := by
  obtain ⟨cs, uss, hB, hs, hb, htr, rfl⟩ := hτ.unpack
  obtain ⟨cs', uss', hB', hs', hb', htr', rfl⟩ := hτ'.unpack
  obtain ⟨hF, hroots⟩ := rootedForest_spec hX
  obtain ⟨hF', hroots'⟩ := rootedForest_spec hY
  have hblk := blockCodes_forall₂ hcode hB hB' hs hs' hb hb' hc
  have hrc : List.Forall₂ (fun r r' => (rootedForest X).code r = (rootedForest Y).code r')
      cs.flatten cs'.flatten :=
    List.rel_flatten (hblk.imp fun t t' h => forall₂_of_map_eq h)
  obtain ⟨hσF, hσr⟩ := smul_eq_of_canonTravs hnm hlab hF hF' hB.1 hB'.1
    (fun r => by rw [hroots]; exact hB.2.1 r) (fun r => by rw [hroots']; exact hB'.2.1 r)
    (List.rel_flatten htr) (List.rel_flatten htr') hrc hπ hπ'
  have hcs : cs.map (List.map (π'⁻¹ * π)) = cs' := by
    refine eq_of_flatten_eq (List.forall₂_map_left_iff.2 (hblk.imp fun t t' h => ?_)) ?_
    · rw [List.length_map, ← List.length_map (f := (rootedForest X).code), h, List.length_map]
    · rw [← List.map_flatten, hσr]
  have hσX := smul_eq_of_rootedForest hX hY hB hB' hσF hcs
  rw [← hσX, ← mul_smul, mul_inv_cancel_left]

/-- Marked forests of free trees are isomorphic exactly when their multisets of tree codes agree,
given the statements on rooted codes and canonical traversals. -/
theorem iso_iff_treeCodes_eq_of
    (hcode : ∀ F : RForest N, F.Acyclic → ∀ v, IsCode (F.code v))
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ', F.IsCanonTrav v τ →
      F'.IsCanonTrav w τ' → (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w))
    (hex : ∀ X : MGraph N, X.graph.IsAcyclic → ∃ π, freeForestCanonRel X π)
    {X Y : MGraph N} (hX : X.graph.IsAcyclic) (hY : Y.graph.IsAcyclic) :
    (∃ σ : Equiv.Perm (Fin N), σ • X = Y) ↔ treeCodes X = treeCodes Y := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact (treeCodes_smul hX σ).symm
  · intro hc
    obtain ⟨π, -, τ, hτ, hπ⟩ := hex X hX
    obtain ⟨π', -, τ', hτ', hπ'⟩ := hex Y hY
    have h := smul_eq_of_isFreeForestTrav_of hcode hnm hlab hX hY hτ hτ' hπ hπ' hc
    refine ⟨π'⁻¹ * π, ?_⟩
    rw [mul_smul, h, inv_smul_smul]

/-- The labellings read off canonical traversals of marked forests of free trees are canonical,
given the statements on rooted codes. -/
theorem freeForestCanonRel_isCanonicalRel_of
    (hcode : ∀ F : RForest N, F.Acyclic → ∀ v, IsCode (F.code v))
    (hnm : ∀ F : RForest N, F.Acyclic → ∀ v τ, F.IsCanonTrav v τ →
      τ.Nodup ∧ (∀ w, w ∈ τ ↔ w ∈ F.desc v) ∧ τ.head? = some v)
    (hlab : ∀ F F' : RForest N, F.Acyclic → F'.Acyclic → ∀ v w τ τ', F.IsCanonTrav v τ →
      F'.IsCanonTrav w τ' → (F.labelled τ = F'.labelled τ' ↔ F.code v = F'.code w)) :
    IsCanonicalRel (freeForestCanonRel (N := N)) := by
  rintro σ π π' X ⟨hX, τ, hτ, hπ⟩ ⟨hσX, τ', hτ', hπ'⟩
  exact (smul_eq_of_isFreeForestTrav_of hcode hnm hlab hX hσX hτ hτ' hπ hπ'
    (treeCodes_smul hX σ).symm).symm

/-- The labellings read off canonical traversals of marked forests of free trees are
canonical. -/
theorem freeForestCanonRel_isCanonicalRel : IsCanonicalRel (freeForestCanonRel (N := N)) :=
  freeForestCanonRel_isCanonicalRel_of (fun _ hF v => RForest.isCode_code hF v)
    (fun _ hF _ _ h => RForest.IsCanonTrav.nodup_mem hF h)
    (fun _ _ hF hF' _ _ _ _ h h' => RForest.labelled_eq_iff hF hF' h h')

end GraphLinear.Forest
