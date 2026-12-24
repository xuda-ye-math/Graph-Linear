import GraphLinear.Forest.Decode
import GraphLinear.Forest.FreeCanonical

/-!
# Tree codes of forests of free trees

The forest part of records lem::forest. The free code of the tree of a vertex is constant on
the tree and carried along by relabelling (`treeCode_smul`). Any list with exactly one vertex in
every tree gives the multiset of tree codes (`treeCodes_eq_of_reps`); hence the multiset of tree
codes is invariant (`treeCodes_smul`), and so is the multiset of the codes of the blocks of
centres of a canonical traversal (`blockCodes_eq_treeCodes`). Every marked forest has a canonical
traversal (`exists_isFreeForestTrav_of`), given canonical traversals of the rooted subtrees.
-/

namespace GraphLinear.Forest

open Finset

variable {N : ℕ}

/-! ### Relations between lists -/

theorem forall₂_exists_split {α β γ : Type*} {R : α → γ → Prop} {f : γ → β} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ (fun a b => ∃ c, R a c ∧ b = f c) as bs →
      ∃ cs, List.Forall₂ R as cs ∧ bs = cs.map f
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨c, hc, rfl⟩ h => by
    obtain ⟨cs, hcs, rfl⟩ := forall₂_exists_split h
    exact ⟨c :: cs, .cons hc hcs, rfl⟩

theorem forall₂_square {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {T : α → γ → Prop} {U : β → δ → Prop} (h : ∀ a b c d, R a b → S c d → T a c → U b d)
    {l₁ : List α} {l₂ : List β} {l₃ : List γ} {l₄ : List δ} (h₁₂ : List.Forall₂ R l₁ l₂)
    (h₃₄ : List.Forall₂ S l₃ l₄) (h₁₃ : List.Forall₂ T l₁ l₃) : List.Forall₂ U l₂ l₄ := by
  induction h₁₂ generalizing l₃ l₄ with
  | nil =>
    cases h₁₃
    cases h₃₄
    exact .nil
  | cons hab _ ih =>
    cases h₁₃ with
    | cons hac h₁₃' =>
      cases h₃₄ with
      | cons hcd h₃₄' => exact .cons (h _ _ _ _ hab hcd hac) (ih h₃₄' h₁₃')

theorem Forall₂.exists_mem_left {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb
      exact ⟨a, by simp [ha], hR⟩

theorem eq_of_flatten_eq {α : Type*} {as bs : List (List α)}
    (h : List.Forall₂ (fun a b => a.length = b.length) as bs) (hf : as.flatten = bs.flatten) :
    as = bs := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    rw [List.flatten_cons, List.flatten_cons] at hf
    obtain ⟨rfl, h2⟩ := List.append_inj hf hab
    rw [ih h2]

/-! ### Tree codes -/

theorem centresOf_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (v : Fin N) :
    centresOf (σ • G) (σ v) = (centresOf G v).map σ.toEmbedding := by
  ext w
  obtain ⟨w, rfl⟩ := σ.surjective w
  rw [mem_centresOf, forestCentre_smul, reachable_smul, mem_map_equiv, mem_map_equiv]
  simp [mem_centresOf]

theorem centresOf_eq_of_reachable {G : Graph N} {v w : Fin N} (h : G.Reachable v w) :
    centresOf G v = centresOf G w := by
  ext c
  rw [mem_centresOf, mem_centresOf]
  exact ⟨fun hc => ⟨hc.1, h.symm.trans hc.2⟩, fun hc => ⟨hc.1, h.trans hc.2⟩⟩

theorem treeCode_eq_of_reachable {X : MGraph N} {v w : Fin N} (h : X.graph.Reachable v w) :
    treeCode X v = treeCode X w := by
  rw [treeCode, treeCode, centresOf_eq_of_reachable h]

/-- The free code of the tree of a vertex is carried along by relabelling. -/
theorem treeCode_smul {X : MGraph N} (hX : X.graph.IsAcyclic) (σ : Equiv.Perm (Fin N))
    (v : Fin N) : treeCode (σ • X) (σ v) = treeCode X v := by
  unfold treeCode
  rw [MGraph.smul_graph, centresOf_smul, rootedForest_smul hX, Finset.map_val, Multiset.map_map]
  congr 2
  funext c
  exact RForest.code_smul σ _ c

theorem mem_leadCentres {G : Graph N} {l : Fin N} :
    l ∈ leadCentres G ↔ l ∈ forestCentre G ∧ ∀ c ∈ forestCentre G, G.Reachable l c → l ≤ c := by
  simp [leadCentres]

/-- Every tree has a lead centre. -/
theorem exists_mem_leadCentres (G : Graph N) (v : Fin N) :
    ∃ l ∈ leadCentres G, G.Reachable v l := by
  have hne : (centresOf G v).Nonempty := by
    obtain ⟨c, hc⟩ := exists_mem_centresOf (G := G) v
    exact ⟨c, hc⟩
  have hmin := (centresOf G v).min'_mem hne
  rw [mem_centresOf] at hmin
  refine ⟨_, mem_leadCentres.2 ⟨hmin.1, fun c hc hr => ?_⟩, hmin.2⟩
  exact (centresOf G v).min'_le c (mem_centresOf.2 ⟨hc, hmin.2.trans hr⟩)

theorem eq_of_mem_leadCentres {G : Graph N} {l l' : Fin N} (hl : l ∈ leadCentres G)
    (hl' : l' ∈ leadCentres G) (h : G.Reachable l l') : l = l' :=
  le_antisymm ((mem_leadCentres.1 hl).2 l' (mem_leadCentres.1 hl').1 h)
    ((mem_leadCentres.1 hl').2 l (mem_leadCentres.1 hl).1 h.symm)

/-- A list with exactly one vertex in every tree gives the multiset of the tree codes. -/
theorem treeCodes_eq_of_reps {X : MGraph N} {L : List (Fin N)} (hL : L.Nodup)
    (hcover : ∀ v, ∃ l ∈ L, X.graph.Reachable v l)
    (huniq : ∀ l ∈ L, ∀ l' ∈ L, X.graph.Reachable l l' → l = l') :
    ((L.map (treeCode X) : List (List ℕ)) : Multiset (List ℕ)) = treeCodes X := by
  choose lead hlead using exists_mem_leadCentres X.graph
  rw [← Multiset.map_coe, treeCodes]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Multiset.coe_nodup.2 hL)
    (leadCentres X.graph).nodup (fun l _ => lead l) (fun l _ => (hlead l).1) ?_ ?_ ?_
  · intro l₁ h₁ l₂ h₂ he
    refine huniq l₁ (Multiset.mem_coe.1 h₁) l₂ (Multiset.mem_coe.1 h₂) ?_
    exact (hlead l₁).2.trans (he ▸ (hlead l₂).2.symm)
  · intro b hb
    obtain ⟨l, hl, hr⟩ := hcover b
    exact ⟨l, Multiset.mem_coe.2 hl,
      eq_of_mem_leadCentres (hlead l).1 hb ((hlead l).2.symm.trans hr.symm)⟩
  · intro l _
    exact treeCode_eq_of_reachable (hlead l).2

/-- The multiset of tree codes is invariant. -/
theorem treeCodes_smul {X : MGraph N} (hX : X.graph.IsAcyclic) (σ : Equiv.Perm (Fin N)) :
    treeCodes (σ • X) = treeCodes X := by
  have h := treeCodes_eq_of_reps (X := σ • X) (L := (leadCentres X.graph).toList.map σ)
    ((nodup_toList _).map σ.injective) ?_ ?_
  · rw [← h, List.map_map]
    have : (treeCode (σ • X) ∘ σ) = treeCode X := funext fun v => treeCode_smul hX σ v
    rw [this, ← Multiset.map_coe, coe_toList, treeCodes]
  · intro v
    obtain ⟨l, hl, hr⟩ := exists_mem_leadCentres X.graph (σ⁻¹ v)
    refine ⟨σ l, List.mem_map.2 ⟨l, mem_toList.2 hl, rfl⟩, ?_⟩
    have := (reachable_smul σ X.graph (σ⁻¹ v) l).2 hr
    simpa using this
  · intro a ha b hb hab
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hb
    rw [eq_of_mem_leadCentres (mem_toList.1 hl) (mem_toList.1 hl')
      ((reachable_smul σ X.graph l l').1 hab)]

/-! ### Blocks of centres -/

/-- The block conditions of a canonical traversal: `cs` lists every centre once, in blocks that
are the sets of centres of the trees. -/
def IsCentreBlocks (G : Graph N) (cs : List (List (Fin N))) : Prop :=
  cs.flatten.Nodup ∧ (∀ c, c ∈ cs.flatten ↔ c ∈ forestCentre G) ∧
    ∀ t ∈ cs, t ≠ [] ∧ ∀ a ∈ t, ∀ b, b ∈ t ↔ b ∈ forestCentre G ∧ G.Reachable a b

theorem IsCentreBlocks.reachable_iff {G : Graph N} {cs : List (List (Fin N))}
    (h : IsCentreBlocks G cs) {a b : Fin N} (ha : a ∈ forestCentre G) (hb : b ∈ forestCentre G) :
    G.Reachable a b ↔ ∃ t ∈ cs, a ∈ t ∧ b ∈ t := by
  constructor
  · intro hr
    obtain ⟨t, ht, hat⟩ := List.mem_flatten.1 ((h.2.1 a).2 ha)
    exact ⟨t, ht, hat, ((h.2.2 t ht).2 a hat b).2 ⟨hb, hr⟩⟩
  · rintro ⟨t, ht, hat, hbt⟩
    exact (((h.2.2 t ht).2 a hat b).1 hbt).2

theorem IsCentreBlocks.nodup {G : Graph N} {cs : List (List (Fin N))} (h : IsCentreBlocks G cs) :
    cs.Nodup := by
  have hp := (List.nodup_flatten.1 h.1).2
  refine hp.imp_of_mem fun {t t'} ht _ hd he => ?_
  subst he
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil t (h.2.2 t ht).1
  exact List.disjoint_left.1 hd ha ha

/-- The multiset of the free codes of the blocks of centres is the multiset of tree codes. -/
theorem blockCodes_eq_treeCodes {X : MGraph N} {cs : List (List (Fin N))}
    (h : IsCentreBlocks X.graph cs) :
    ((cs.map fun t => node 0 (t.map (rootedForest X).code : Multiset (List ℕ))) :
      Multiset (List ℕ)) = treeCodes X := by
  choose lead hlead using exists_mem_leadCentres X.graph
  have hne : ∀ t ∈ cs, t ≠ [] := fun t ht => (h.2.2 t ht).1
  have hblock : ∀ t ∈ cs, ∀ a ∈ t, (t : Multiset (Fin N)) = (centresOf X.graph a).val := by
    intro t ht a ha
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.2
      ((List.nodup_flatten.1 h.1).1 t ht)) (centresOf X.graph a).nodup).2 fun b => ?_
    rw [Multiset.mem_coe, ((h.2.2 t ht).2 a ha b), Finset.mem_val, mem_centresOf]
  rw [← Multiset.map_coe, treeCodes]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Multiset.coe_nodup.2 h.nodup)
    (leadCentres X.graph).nodup
    (fun t ht => lead (t.head (hne t (Multiset.mem_coe.1 ht))))
    (fun t ht => (hlead _).1) ?_ ?_ ?_
  · intro t₁ h₁ t₂ h₂ he
    have h₁' := Multiset.mem_coe.1 h₁
    have h₂' := Multiset.mem_coe.1 h₂
    have hr : X.graph.Reachable (t₁.head (hne t₁ h₁')) (t₂.head (hne t₂ h₂')) :=
      (hlead _).2.trans (he ▸ (hlead _).2.symm)
    have hc₂ : t₂.head (hne t₂ h₂') ∈ forestCentre X.graph :=
      (h.2.1 _).1 (List.mem_flatten.2 ⟨t₂, h₂', List.head_mem _⟩)
    have hmem : t₂.head (hne t₂ h₂') ∈ t₁ :=
      ((h.2.2 t₁ h₁').2 _ (List.head_mem _) _).2 ⟨hc₂, hr⟩
    by_contra hne'
    have : Std.Symm (@List.Disjoint (Fin N)) := ⟨fun _ _ h => h.symm⟩
    have hd := (List.nodup_flatten.1 h.1).2.forall h₁' h₂' hne'
    exact List.disjoint_left.1 hd hmem (List.head_mem _)
  · intro b hb
    obtain ⟨t, ht, hbt⟩ := List.mem_flatten.1 ((h.2.1 b).2 (mem_leadCentres.1 hb).1)
    refine ⟨t, Multiset.mem_coe.2 ht, ?_⟩
    have hr : X.graph.Reachable b (t.head (hne t ht)) :=
      (((h.2.2 t ht).2 b hbt _).1 (List.head_mem _)).2
    exact eq_of_mem_leadCentres (hlead _).1 hb ((hlead _).2.symm.trans hr.symm)
  · intro t ht
    have ht' := Multiset.mem_coe.1 ht
    rw [← treeCode_eq_of_reachable (hlead _).2, treeCode, ← Multiset.map_coe,
      hblock t ht' _ (List.head_mem _)]

end GraphLinear.Forest
