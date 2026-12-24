import GraphLinear.Phases.Canonical
import GraphLinear.Canon.Compare

/-!
# The second procedure: existence of an output and exact comparison

An admissible output exists on every graph (`exists_indepOutput`): admissible orders of all the
phases combine into one numbering of the unnamed vertices, placed after the names. The decline
flag is an isomorphism invariant, and by model lem::exact_comparison two graphs are isomorphic
exactly when the labelled graphs of admissible outputs are equal (`indep_exact`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-! ### Existence of an output -/

/-- def::phases, existence: admissible orders of all phases combine into one injective
position function on the first active set, with values below its cardinality (the removed sets
are disjoint and cover it, `biUnion_removedAt`; `card_sdiff_actAt`; `Pieces.exists_isOrder`,
`Pieces.IsOrder.injOn`, `Pieces.IsOrder.image_eq`). -/
theorem exists_positions (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (A : Mat n)
    (s₀ : State n) :
    ∃ p : Fin n → ℕ, Set.InjOn p (s₀.act : Set (Fin n)) ∧ (∀ v ∈ s₀.act, p v < #s₀.act) ∧
      ∀ i, ∃ ρ : Fin n → ℕ,
        Pieces.IsOrder lc (cutAt A s₀ i) (lastAt A s₀ i) (removedAt A s₀ i) ρ ∧
          ∀ v ∈ removedAt A s₀ i, p v = #(s₀.act \ actAt A s₀ i) + ρ v := by
  have hex : ∀ i, ∃ ρ, Pieces.IsOrder lc (cutAt A s₀ i) (lastAt A s₀ i) (removedAt A s₀ i) ρ :=
    fun i => Pieces.exists_isOrder hlc _ _ _
  choose ρ hρ using hex
  -- every vertex is removed in exactly one phase
  have hph : ∀ v ∈ s₀.act, ∃ i, v ∈ removedAt A s₀ i := by
    intro v hv
    rw [← biUnion_removedAt A s₀, mem_biUnion] at hv
    obtain ⟨i, -, hi⟩ := hv
    exact ⟨i, hi⟩
  have huniq : ∀ {v : Fin n} {i i' : ℕ}, v ∈ removedAt A s₀ i → v ∈ removedAt A s₀ i' →
      i = i' := by
    intro v i i' hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Finset.disjoint_left.1 (disjoint_removedAt A s₀ h) hi hi'
    · exact Finset.disjoint_left.1 (disjoint_removedAt A s₀ h) hi' hi
  obtain ⟨off, hoff_def⟩ : ∃ off : ℕ → ℕ, ∀ i, off i = #(s₀.act \ actAt A s₀ i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : Fin n → ℕ, ∀ v, p v =
      ∑ i ∈ range (b n), if v ∈ removedAt A s₀ i then off i + ρ i v else 0 := ⟨_, fun _ => rfl⟩
  have hp : ∀ i, ∀ v ∈ removedAt A s₀ i, p v = off i + ρ i v := by
    intro i v hv
    have hib : i ∈ range (b n) := by
      rw [mem_range]
      by_contra hge
      rw [removedAt_eq_empty A s₀ (not_lt.1 hge)] at hv
      exact absurd hv (notMem_empty v)
    rw [hp_def, sum_eq_single_of_mem i hib]
    · simp only [hv, ↓reduceIte]
    · intro i' _ hne
      have hv' : v ∉ removedAt A s₀ i' := fun h' => hne (huniq h' hv)
      simp only [hv', ↓reduceIte]
  have hoff : ∀ i, off (i + 1) = off i + #(removedAt A s₀ i) := by
    intro i
    rw [hoff_def, hoff_def, card_sdiff_actAt, card_sdiff_actAt, sum_range_succ]
  have hoff_mono : ∀ {i i' : ℕ}, i ≤ i' → off i ≤ off i' := by
    intro i i' h
    rw [hoff_def, hoff_def]
    exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (actAt_antitone A s₀ h))
  have hoff_le : ∀ i, off i ≤ #s₀.act := fun i => by
    rw [hoff_def]
    exact card_le_card sdiff_subset
  have hlt' : ∀ i, ∀ v ∈ removedAt A s₀ i, ρ i v < #(removedAt A s₀ i) := by
    intro i v hv
    have hm : ρ i v ∈ (removedAt A s₀ i).image (ρ i) := mem_image_of_mem _ hv
    rw [(hρ i).image_eq, mem_range] at hm
    exact hm
  refine ⟨p, ?_, ?_, fun i => ⟨ρ i, hρ i, fun v hv => by rw [hp i v hv, hoff_def]⟩⟩
  · intro v hv w hw hvw
    obtain ⟨i, hi⟩ := hph v (mem_coe.1 hv)
    obtain ⟨i', hi'⟩ := hph w (mem_coe.1 hw)
    rw [hp i v hi, hp i' w hi'] at hvw
    have h1 := hlt' i v hi
    have h2 := hlt' i' w hi'
    rcases lt_trichotomy i i' with h | h | h
    · have h3 := hoff_mono (show i + 1 ≤ i' by omega)
      have h4 := hoff i
      omega
    · subst h
      exact (hρ i).injOn hi hi' (by omega)
    · have h3 := hoff_mono (show i' + 1 ≤ i by omega)
      have h4 := hoff i'
      omega
  · intro v hv
    obtain ⟨i, hi⟩ := hph v hv
    rw [hp i v hi]
    have h1 := hlt' i v hi
    have h4 := hoff i
    have h5 := hoff_le (i + 1)
    omega

/-- Distinct names and the unnamed vertices make up all vertices. -/
theorem length_add_card_rest {I : Residual.Input n} (hI : I.names.Nodup) :
    I.names.length + #(Residual.rest I) = n := by
  have h1 : Residual.rest I = univ \ I.names.toFinset := by
    ext v
    simp [Residual.rest]
  have h2 := card_sdiff_add_card_eq_card (subset_univ I.names.toFinset)
  rw [← h1, List.toFinset_card_of_nodup hI, card_univ, Fintype.card_fin] at h2
  omega

/-- def::phases, existence: the names in their order followed by an injective position
function on the unnamed vertices is a numbering. -/
theorem exists_perm_of_positions {I : Residual.Input n} (hI : I.names.Nodup) {p : Fin n → ℕ}
    (hinj : Set.InjOn p (Residual.rest I : Set (Fin n)))
    (hlt : ∀ v ∈ Residual.rest I, p v < #(Residual.rest I)) :
    ∃ π : Equiv.Perm (Fin n), (∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i) ∧
      ∀ v ∈ Residual.rest I, (π v : ℕ) = I.names.length + p v := by
  have hcard := length_add_card_rest hI
  have hidx : ∀ v, v ∈ I.names → ∃ i, ∃ h : i < I.names.length, I.names[i] = v :=
    fun v hv => List.mem_iff_getElem.1 hv
  choose idx hidx_lt hidx_eq using hidx
  have hget : ∀ (a b : ℕ) (ha : a < I.names.length) (hb : b < I.names.length), a = b →
      I.names[a] = I.names[b] := by
    intro a b ha hb hab
    subst hab
    rfl
  let g : Fin n → ℕ := fun v => if h : v ∈ I.names then idx v h else I.names.length + p v
  have hg_pos : ∀ v (h : v ∈ I.names), g v = idx v h := fun v h => by
    simp only [g, h, ↓reduceDIte]
  have hg_neg : ∀ v, v ∉ I.names → g v = I.names.length + p v := fun v h => by
    simp only [g, h, ↓reduceDIte]
  have hg_lt : ∀ v, g v < n := by
    intro v
    by_cases h : v ∈ I.names
    · rw [hg_pos v h]
      have := hidx_lt v h
      omega
    · rw [hg_neg v h]
      have := hlt v ((Residual.mem_rest_iff I v).2 h)
      omega
  have hg_inj : Function.Injective fun v => (⟨g v, hg_lt v⟩ : Fin n) := by
    intro v w hvw
    have hvw' : g v = g w := congrArg Fin.val hvw
    by_cases hv : v ∈ I.names <;> by_cases hw : w ∈ I.names
    · rw [hg_pos v hv, hg_pos w hw] at hvw'
      rw [← hidx_eq v hv, ← hidx_eq w hw]
      exact hget _ _ _ _ hvw'
    · rw [hg_pos v hv, hg_neg w hw] at hvw'
      have := hidx_lt v hv
      omega
    · rw [hg_neg v hv, hg_pos w hw] at hvw'
      have := hidx_lt w hw
      omega
    · rw [hg_neg v hv, hg_neg w hw] at hvw'
      exact hinj ((Residual.mem_rest_iff I v).2 hv) ((Residual.mem_rest_iff I w).2 hw) (by omega)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hg_inj), fun i hi => ?_,
    fun v hv => ?_⟩
  · have hmem : I.names[i] ∈ I.names := List.getElem_mem hi
    show g I.names[i] = i
    rw [hg_pos _ hmem]
    exact (List.Nodup.getElem_inj_iff hI).1 (hidx_eq _ hmem)
  · show g v = I.names.length + p v
    exact hg_neg v ((Residual.mem_rest_iff I v).1 hv)

/-- An admissible output exists on every graph with a naming whose names are distinct. -/
theorem exists_isOutput (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (G : Graph n)
    {I : Residual.Input n} (hI : I.names.Nodup) : ∃ π, IsOutput lc G I π := by
  obtain ⟨p, hinj, hlt, hp⟩ := exists_positions hlc (matOf G I) (stateOf G I)
  obtain ⟨π, h1, h2⟩ := exists_perm_of_positions hI hinj hlt
  refine ⟨π, h1, fun i => ?_⟩
  obtain ⟨ρ, hρ, hv⟩ := hp i
  refine ⟨ρ, hρ, fun v hv' => ?_⟩
  have hmem : v ∈ Residual.rest I :=
    actAt_subset (matOf G I) (stateOf G I) i (removedAt_subset _ _ i hv')
  rw [h2 v hmem, hv v hv']
  omega

/-- **An admissible output of the second procedure exists on every graph.** -/
theorem exists_indepOutput (N : NamingRule) (C : Relations.GraphCanonizer) (G : Graph n) :
    ∃ τ, IndepOutput N C G τ := by
  rcases hs : N.sides G with _ | I
  · exact ⟨_, Or.inr ⟨hs, rfl⟩⟩
  · obtain ⟨τ, hτ⟩ := exists_isOutput (lc := fun _ Y ρ => ρ = Relations.localCanon C Y)
      (fun _ _ => ⟨_, rfl⟩) G (N.nodup G I hs)
    exact ⟨τ, Or.inl ⟨I, hs, hτ⟩⟩

/-- On a decline the admissible output is the canonization of the whole graph. -/
theorem indepOutput_iff_of_fails (N : NamingRule) (C : Relations.GraphCanonizer) {G : Graph n}
    (h : Fails N G) (τ : Equiv.Perm (Fin n)) : IndepOutput N C G τ ↔ τ = C.canon n G := by
  unfold Fails at h
  simp [IndepOutput, h]

/-- On a decline the canonization of the whole graph is an admissible output. -/
theorem indepOutput_of_fails (N : NamingRule) (C : Relations.GraphCanonizer) {G : Graph n}
    (h : Fails N G) : IndepOutput N C G (C.canon n G) :=
  (indepOutput_iff_of_fails N C h _).2 rfl

/-- The decline flag is equivariant. -/
theorem fails_smul (N : NamingRule) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    Fails N (σ • G) ↔ Fails N G := by
  unfold Fails
  rw [N.sides_smul]
  cases N.sides G <;> simp

/-- **components thm::independent, "the decline flag is invariant"**. -/
theorem fails_iso (N : NamingRule) {G G' : Graph n} (φ : G ≃g G') :
    Fails N G' ↔ Fails N G := by
  rw [← φ.toEquiv_smul]
  exact fails_smul N _ G

/-- **components thm::independent (b), exact comparison**: for admissible outputs on two graphs,
the graphs are isomorphic exactly when the labelled graphs are equal. -/
theorem indep_exact (N : NamingRule) (C : Relations.GraphCanonizer) {G H : Graph n}
    {πG πH : Equiv.Perm (Fin n)} (hG : IndepOutput N C G πG) (hH : IndepOutput N C H πH) :
    (∃ σ : Equiv.Perm (Fin n), σ • G = H) ↔ πG • G = πH • H :=
  Compare.exact_comparison_rel (indepOutput_isCanonicalRel N C) hG hH

end GraphLinear.Phases
