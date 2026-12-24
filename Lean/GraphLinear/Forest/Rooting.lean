import GraphLinear.Forest.Centre

/-!
# Rooting a forest at its centres

The rooting part of records lem::forest. In a forest rooted at its per-component centres the
parent of a vertex outside the centre is its unique neighbour closer to the centres of its tree
(`rootedForest_parent_eq_some_iff`); the parent pointers are acyclic and the roots are the
centres (`rootedForest_spec`). Uniqueness holds because paths are unique and two centres of one
tree are adjacent. The rooted forest is carried along by relabelling (`rootedForest_smul`). For a
tree, rooting at the per-component centre is rooting at the centre (`rootAt_centre`). Every edge
of a forest is a parent edge or joins the two centres of a tree (`adj_iff_rootAt`).
-/

namespace GraphLinear.Forest

open Finset SimpleGraph

variable {N : ℕ} {G : Graph N}

/-! ### Distances to a set -/

theorem setDist_le {C : Finset (Fin N)} {v c : Fin N} (hc : c ∈ C) (h : G.Reachable v c) :
    setDist G C v ≤ G.dist v c :=
  Nat.sInf_le ⟨c, ⟨hc, h⟩, rfl⟩

theorem exists_setDist_eq {C : Finset (Fin N)} {v : Fin N} (h : ∃ c ∈ C, G.Reachable v c) :
    ∃ c ∈ C, G.Reachable v c ∧ G.dist v c = setDist G C v := by
  obtain ⟨c, hc, hr⟩ := h
  obtain ⟨c', ⟨hc', hr'⟩, he⟩ := Nat.sInf_mem (s := (fun c => G.dist v c) ''
    {c | c ∈ C ∧ G.Reachable v c}) ⟨_, c, ⟨hc, hr⟩, rfl⟩
  exact ⟨c', hc', hr', he⟩

theorem setDist_eq_zero_iff {C : Finset (Fin N)} (hC : ∀ v, ∃ c ∈ C, G.Reachable v c)
    {v : Fin N} : setDist G C v = 0 ↔ v ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, hr, he⟩ := exists_setDist_eq (hC v)
    rw [h, dist_eq_zero_iff_eq_or_not_reachable] at he
    rcases he with rfl | he
    · exact hc
    · exact absurd hr he
  · intro h
    have := setDist_le h (Reachable.refl (G := G) v)
    rw [SimpleGraph.dist_self] at this
    omega

theorem setDist_lt {C : Finset (Fin N)} {v : Fin N} (h : ∃ c ∈ C, G.Reachable v c) :
    setDist G C v < N := by
  obtain ⟨c, hc, hr, he⟩ := exists_setDist_eq h
  obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

theorem setDist_smul (σ : Equiv.Perm (Fin N)) (G : Graph N) (C : Finset (Fin N)) (v : Fin N) :
    setDist (σ • G) (C.map σ.toEmbedding) (σ v) = setDist G C v := by
  unfold setDist
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨c', ⟨⟨c, hc, rfl⟩, hr⟩, rfl⟩
    exact ⟨c, ⟨hc, (reachable_smul σ G v c).1 hr⟩, (dist_smul σ G v c).symm⟩
  · rintro ⟨c, ⟨hc, hr⟩, rfl⟩
    exact ⟨σ c, ⟨⟨c, hc, rfl⟩, (reachable_smul σ G v c).2 hr⟩, dist_smul σ G v c⟩

/-! ### The parent pointers of `rootAt` -/

theorem rootAt_parent_eq_some {m : Fin N → ℕ} {C : Finset (Fin N)} {v w : Fin N}
    (h : (rootAt G m C).parent v = some w) :
    v ∉ C ∧ G.Adj v w ∧ setDist G C w < setDist G C v := by
  unfold rootAt at h
  dsimp only at h
  split_ifs at h with hv hex
  cases h
  exact ⟨hv, hex.choose_spec⟩

theorem rootAt_parent_eq_none_iff {m : Fin N → ℕ} {C : Finset (Fin N)} {v : Fin N} :
    (rootAt G m C).parent v = none ↔
      v ∈ C ∨ ¬ ∃ w, G.Adj v w ∧ setDist G C w < setDist G C v := by
  unfold rootAt
  dsimp only
  split_ifs with hv hex <;> simp_all

/-- With a unique closer neighbour, the parent is that neighbour. -/
theorem rootAt_parent_eq_some_iff_of_unique {m : Fin N → ℕ} {C : Finset (Fin N)} {v w : Fin N}
    (huniq : ∀ w₁ w₂, G.Adj v w₁ → setDist G C w₁ < setDist G C v → G.Adj v w₂ →
      setDist G C w₂ < setDist G C v → w₁ = w₂) :
    (rootAt G m C).parent v = some w ↔ v ∉ C ∧ G.Adj v w ∧ setDist G C w < setDist G C v := by
  refine ⟨rootAt_parent_eq_some, fun ⟨hv, hw, hd⟩ => ?_⟩
  cases hp : (rootAt G m C).parent v with
  | none =>
    rcases rootAt_parent_eq_none_iff.1 hp with h | h
    · exact absurd h hv
    · exact absurd ⟨w, hw, hd⟩ h
  | some u =>
    obtain ⟨-, hu, hdu⟩ := rootAt_parent_eq_some hp
    rw [huniq u w hu hdu hw hd]

/-- A rooted forest whose parent pointers decrease a bounded potential is acyclic. -/
theorem RForest.acyclic_of_lt {F : RForest N} (s : Fin N → ℕ) (hs : ∀ v, s v < N)
    (hpar : ∀ v w, F.parent v = some w → s w < s v) : F.Acyclic := by
  have key : ∀ k v u, F.anc v k = some u → s u + k ≤ s v := by
    intro k
    induction k with
    | zero =>
      intro v u h
      rw [RForest.anc_zero] at h
      cases h
      simp
    | succ k ih =>
      intro v u h
      rw [RForest.anc_succ] at h
      cases hk : F.anc v k with
      | none => simp [hk] at h
      | some x =>
        simp only [hk, Option.bind_some] at h
        have h1 := hpar x u h
        have h2 := ih v x hk
        omega
  intro v
  cases h : F.anc v N with
  | none => rfl
  | some u =>
    have h1 := key N v u h
    have h2 := hs v
    omega

/-! ### Forests rooted at their centres -/

/-- In a forest at most one neighbour of a vertex is closer to the centres of its tree. -/
theorem eq_of_setDist_lt (hG : G.IsAcyclic) {v w₁ w₂ : Fin N} (h₁ : G.Adj v w₁)
    (hd₁ : setDist G (forestCentre G) w₁ < setDist G (forestCentre G) v) (h₂ : G.Adj v w₂)
    (hd₂ : setDist G (forestCentre G) w₂ < setDist G (forestCentre G) v) : w₁ = w₂ := by
  obtain ⟨c₁, hc₁, hr₁, he₁⟩ := exists_setDist_eq (exists_mem_forestCentre_reachable (G := G) w₁)
  obtain ⟨c₂, hc₂, hr₂, he₂⟩ := exists_setDist_eq (exists_mem_forestCentre_reachable (G := G) w₂)
  have hv₁ := setDist_le hc₁ (h₁.reachable.trans hr₁)
  have hv₂ := setDist_le hc₂ (h₂.reachable.trans hr₂)
  by_cases hc : c₁ = c₂
  · subst hc
    exact eq_of_adj_of_dist_lt (x := c₁) hG h₁ h₂ (by omega) (by omega)
  · have hadj : G.Adj c₁ c₂ := adj_of_mem_forestCentre hG hc₁ hc₂
      (hr₁.symm.trans (h₁.symm.reachable.trans (h₂.reachable.trans hr₂))) hc
    have k₁ := dist_adj_eq hG h₁ (h₁.reachable.trans hr₁)
    have k₂ := dist_adj_eq hG h₂ (h₂.reachable.trans hr₂)
    have k := dist_adj_eq hG hadj (hr₁.symm.trans h₁.symm.reachable)
    rw [dist_comm (u := c₁), dist_comm (u := c₂)] at k
    omega

/-- Outside the centres some neighbour is closer to the centres of its tree. -/
theorem exists_adj_setDist_lt {v : Fin N} (hv : v ∉ forestCentre G) :
    ∃ w, G.Adj v w ∧ setDist G (forestCentre G) w < setDist G (forestCentre G) v := by
  obtain ⟨c, hc, hr, he⟩ := exists_setDist_eq (exists_mem_forestCentre_reachable (G := G) v)
  have hne : v ≠ c := by
    rintro rfl
    exact hv hc
  obtain ⟨w, hw, hd⟩ := exists_adj_dist_succ hr hne
  exact ⟨w, hw, (setDist_le hc (hw.symm.reachable.trans hr)).trans_lt (by omega)⟩

/-- In a forest rooted at its centres the parent of a vertex is its neighbour closer to the
centres of its tree. -/
theorem rootAt_forestCentre_parent_eq_some_iff (hG : G.IsAcyclic) (m : Fin N → ℕ)
    (v w : Fin N) :
    (rootAt G m (forestCentre G)).parent v = some w ↔
      v ∉ forestCentre G ∧ G.Adj v w ∧
        setDist G (forestCentre G) w < setDist G (forestCentre G) v :=
  rootAt_parent_eq_some_iff_of_unique fun _ _ h₁ hd₁ h₂ hd₂ => eq_of_setDist_lt hG h₁ hd₁ h₂ hd₂

theorem rootAt_forestCentre_spec (m : Fin N → ℕ) :
    (rootAt G m (forestCentre G)).Acyclic ∧
      (rootAt G m (forestCentre G)).roots = forestCentre G := by
  refine ⟨RForest.acyclic_of_lt (setDist G (forestCentre G))
    (fun v => setDist_lt (exists_mem_forestCentre_reachable v))
    (fun v w h => (rootAt_parent_eq_some h).2.2), ?_⟩
  ext v
  rw [RForest.mem_roots, rootAt_parent_eq_none_iff]
  constructor
  · rintro (h | h)
    · exact h
    · by_contra hv
      exact h (exists_adj_setDist_lt hv)
  · exact Or.inl

theorem rootedForest_spec {X : MGraph N} (_hX : X.graph.IsAcyclic) :
    (rootedForest X).Acyclic ∧ (rootedForest X).roots = forestCentre X.graph :=
  rootAt_forestCentre_spec X.mark

/-- In a forest rooted at its per-component centres the parent of a vertex is its neighbour
closer to the centres of its tree. -/
theorem rootedForest_parent_eq_some_iff {X : MGraph N} (hX : X.graph.IsAcyclic) (v w : Fin N) :
    (rootedForest X).parent v = some w ↔
      v ∉ forestCentre X.graph ∧ X.graph.Adj v w ∧
        setDist X.graph (forestCentre X.graph) w < setDist X.graph (forestCentre X.graph) v :=
  rootAt_forestCentre_parent_eq_some_iff hX X.mark v w

theorem isAcyclic_smul_iff (σ : Equiv.Perm (Fin N)) (G : Graph N) :
    (σ • G).IsAcyclic ↔ G.IsAcyclic :=
  (smulIso σ G).isAcyclic_iff.symm

theorem isTree_smul_iff (σ : Equiv.Perm (Fin N)) (G : Graph N) : (σ • G).IsTree ↔ G.IsTree :=
  (smulIso σ G).isTree_iff.symm

theorem rootAt_forestCentre_smul (hG : G.IsAcyclic) (m : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    rootAt (σ • G) (fun v => m (σ⁻¹ v)) (forestCentre (σ • G)) =
      σ • rootAt G m (forestCentre G) := by
  have hG' : (σ • G).IsAcyclic := (isAcyclic_smul_iff σ G).2 hG
  refine RForest.ext (funext fun v => Option.ext fun w => ?_) rfl
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨w, rfl⟩ := σ.surjective w
  rw [rootAt_forestCentre_parent_eq_some_iff hG', RForest.parent_smul_apply,
    Option.map_eq_some_iff]
  have e : (∃ a, (rootAt G m (forestCentre G)).parent v = some a ∧ σ a = σ w) ↔
      (rootAt G m (forestCentre G)).parent v = some w :=
    ⟨fun ⟨a, ha, he⟩ => σ.injective he ▸ ha, fun h => ⟨w, h, rfl⟩⟩
  rw [e, rootAt_forestCentre_parent_eq_some_iff hG, forestCentre_smul, setDist_smul,
    setDist_smul, smul_adj_apply, mem_map_equiv]
  simp

theorem rootedForest_smul {X : MGraph N} (hX : X.graph.IsAcyclic) (σ : Equiv.Perm (Fin N)) :
    rootedForest (σ • X) = σ • rootedForest X :=
  rootAt_forestCentre_smul hX X.mark σ

/-! ### Edges of a forest rooted at its centres -/

/-- Every edge of a forest is a parent edge or joins two centres of one tree. -/
theorem adj_iff_rootAt (hG : G.IsAcyclic) (m : Fin N → ℕ) (a b : Fin N) :
    G.Adj a b ↔ (rootAt G m (forestCentre G)).parent a = some b ∨
      (rootAt G m (forestCentre G)).parent b = some a ∨
        (a ≠ b ∧ a ∈ forestCentre G ∧ b ∈ forestCentre G ∧ G.Reachable a b) := by
  set C := forestCentre G
  have hC : ∀ v, ∃ c ∈ C, G.Reachable v c := exists_mem_forestCentre_reachable
  rw [rootAt_forestCentre_parent_eq_some_iff hG, rootAt_forestCentre_parent_eq_some_iff hG]
  constructor
  · intro h
    by_cases hab : a ∈ C ∧ b ∈ C
    · exact Or.inr (Or.inr ⟨G.ne_of_adj h, hab.1, hab.2, h.reachable⟩)
    rcases lt_trichotomy (setDist G C a) (setDist G C b) with hlt | heq | hlt
    · refine Or.inr (Or.inl ⟨fun hb => ?_, h.symm, hlt⟩)
      rw [← setDist_eq_zero_iff hC] at hb
      omega
    · exfalso
      have hd : setDist G C a ≠ 0 := fun h0 => hab ⟨(setDist_eq_zero_iff hC).1 h0,
        (setDist_eq_zero_iff hC).1 (heq ▸ h0)⟩
      obtain ⟨c, hc, hr, he⟩ := exists_setDist_eq (hC a)
      obtain ⟨c', hc', hr', he'⟩ := exists_setDist_eq (hC b)
      have hbc := setDist_le hc (h.symm.reachable.trans hr)
      have hac' := setDist_le hc' (h.reachable.trans hr')
      have k₁ := dist_adj_eq hG h hr
      have k₂ := dist_adj_eq hG h.symm hr'
      have hcc' : c ≠ c' := by
        rintro rfl
        omega
      have hadj : G.Adj c c' :=
        adj_of_mem_forestCentre hG hc hc' (hr.symm.trans (h.reachable.trans hr')) hcc'
      have hac : a ≠ c := by
        rintro rfl
        simp only [SimpleGraph.dist_self] at he
        omega
      obtain ⟨m', hm', hm'c⟩ := exists_adj_dist_succ hr hac
      have hbm' : b ≠ m' := by
        rintro rfl
        omega
      have k := dist_eq_add_of_steps_ne hG h hm' hbm' (x := c') (b := c) (by omega) (by omega)
      rw [dist_eq_one_iff_adj.2 hadj, dist_comm (u := c)] at k
      omega
    · refine Or.inl ⟨fun ha => ?_, h, hlt⟩
      rw [← setDist_eq_zero_iff hC] at ha
      omega
  · rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨hne, ha, hb, hr⟩)
    · exact h
    · exact h.symm
    · exact adj_of_mem_forestCentre hG ha hb hr hne

/-! ### Trees rooted at their centre -/

theorem rootAt_centre {G : Graph N} (hG : G.IsTree) (m : Fin N → ℕ) :
    (rootAt G m (centre G)).Acyclic ∧ (rootAt G m (centre G)).roots = centre G := by
  rw [← forestCentre_eq_centre hG]
  exact rootAt_forestCentre_spec m

/-- In a tree rooted at its centre the parent of a vertex is its neighbour closer to the
centre. -/
theorem rootAt_centre_parent_eq_some_iff {G : Graph N} (hG : G.IsTree) (m : Fin N → ℕ)
    (v w : Fin N) :
    (rootAt G m (centre G)).parent v = some w ↔
      v ∉ centre G ∧ G.Adj v w ∧ setDist G (centre G) w < setDist G (centre G) v := by
  rw [← forestCentre_eq_centre hG]
  exact rootAt_forestCentre_parent_eq_some_iff hG.isAcyclic m v w

theorem rootAt_centre_smul {G : Graph N} (hG : G.IsTree) (m : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    rootAt (σ • G) (fun v => m (σ⁻¹ v)) (centre (σ • G)) = σ • rootAt G m (centre G) := by
  rw [← forestCentre_eq_centre hG, ← forestCentre_eq_centre ((isTree_smul_iff σ G).2 hG)]
  exact rootAt_forestCentre_smul hG.isAcyclic m σ

/-- Every edge of a tree is a parent edge or joins the two centres. -/
theorem adj_iff_rootAt_centre {G : Graph N} (hG : G.IsTree) (m : Fin N → ℕ) (a b : Fin N) :
    G.Adj a b ↔ (rootAt G m (centre G)).parent a = some b ∨
      (rootAt G m (centre G)).parent b = some a ∨ (a ≠ b ∧ a ∈ centre G ∧ b ∈ centre G) := by
  rw [← forestCentre_eq_centre hG, adj_iff_rootAt hG.isAcyclic m]
  simp only [hG.connected.preconnected a b, and_true]

end GraphLinear.Forest
