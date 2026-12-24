import GraphLinear.Phases.Order
import GraphLinear.Residual.LocalCanon

/-!
# The second procedure is canonical

components lem::order, "undo the initial block changes of thin by the same argument"
(`sameLabelled_start`), and components thm::independent, "adjacency to the ordered `K` is part
of the initial colours of `J`" (`smul_eq_of_sameLabelled`): with the canonicity of the phases
(`claim_zero`), admissible outputs on isomorphic graphs give the same labelled graph
(`indepOutput_isCanonicalRel`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ} {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}

/-! ### Undoing the preparation -/

/-- lem::order, "undo the initial block changes of thin", equivariance: the first matrix
and the first state of an isomorphic coloured graph are a copy. -/
theorem isCopy_start {σ : Equiv.Perm (Fin n)} {J J' : Graph n} {V V' : Finset (Fin n)}
    {c₀ c₀' : Fin n → ℕ} (hV : V' = V.map σ.toEmbedding)
    (hJ : ∀ x ∈ V, ∀ y ∈ V, (J'.Adj (σ x) (σ y) ↔ J.Adj x y))
    (hc₀ : ∀ x ∈ V, c₀' (σ x) = c₀ x) :
    IsCopy σ (startMat J V c₀) (startMat J' V' c₀') (start J V c₀) (start J' V' c₀') := by
  have hS : V.image σ = V' := by rw [hV, map_eq_image]; rfl
  have hM : ∀ x ∈ V, ∀ y ∈ V, adjMat J x y = adjMat J' (σ x) (σ y) := fun x hx y hy => by
    unfold adjMat
    exact decide_eq_decide.2 (hJ x hx y hy).symm
  have hr : ∀ k, ∀ x ∈ V, prepCol J V c₀ k x = prepCol J' V' c₀' k (σ x) := fun k x hx =>
    roundsOn_map σ σ.injective.injOn hS hM (fun x hx => (hc₀ x hx).symm) k hx
  refine ⟨hV, fun x hx => (hr 5 x hx).symm, fun x hx y hy => ?_⟩
  exact (thin_map σ σ.injective.injOn hS hM (hr 3) hx hy).symm

/-- lem::order, undoing `Thin` ("undo the initial block changes of thin by the same argument"):
if two numberings give the same labelled `A` and first colours `P⁺⁺` on a coloured graph and on
its copy, they give the same labelled graph `J` and initial colours `c₀` (refinement lem::thin: `J`
and `A` differ by block changes on `P⁺⁺`; `P⁺⁺` refines `c₀`). -/
theorem sameLabelled_start {σ : Equiv.Perm (Fin n)} {J J' : Graph n} {V V' : Finset (Fin n)}
    {c₀ c₀' : Fin n → ℕ} (hV : V' = V.map σ.toEmbedding)
    (hJ : ∀ x ∈ V, ∀ y ∈ V, (J'.Adj (σ x) (σ y) ↔ J.Adj x y))
    (hc₀ : ∀ x ∈ V, c₀' (σ x) = c₀ x) {π π' : Equiv.Perm (Fin n)}
    (h : Claim π π' (startMat J V c₀) (startMat J' V' c₀') (start J V c₀) (start J' V' c₀') 0) :
    Pieces.SameLabelled (lab π) (lab π') V V' (adjMat J) (adjMat J') c₀ c₀' := by
  have hcopy := isCopy_start (J := J) (J' := J') (V := V) (V' := V') (c₀ := c₀) (c₀' := c₀')
    hV hJ hc₀
  have h' : Pieces.SameLabelled (lab π) (lab π') V V' (startMat J V c₀) (startMat J' V' c₀')
      (prepCol J V c₀ 5) (prepCol J' V' c₀' 5) := h
  have hBC := startMat_blockChange J V c₀
  refine ⟨h'.1, fun x hx x' hx' hxx => ?_⟩
  obtain ⟨hcol, hmat⟩ := h'.2 x hx x' hx' hxx
  have hx'' := hx'
  rw [hV, mem_map] at hx''
  obtain ⟨u, hu, hux⟩ := hx''
  have hux' : σ u = x' := hux
  subst hux'
  have e1 : prepCol J V c₀ 5 x = prepCol J V c₀ 5 u := hcol.trans (hcopy.col u hu)
  refine ⟨?_, fun y hy y' hy' hyy => ?_⟩
  · have e2 : c₀ x = c₀ u := roundsOn_refinesOn (adjMat J) V c₀ (Nat.zero_le 5) x hx u hu e1
    rw [e2]
    exact (hc₀ u hu).symm
  · obtain ⟨hcol2, -⟩ := h'.2 y hy y' hy' hyy
    have hy'' := hy'
    rw [hV, mem_map] at hy''
    obtain ⟨w, hw, hwy⟩ := hy''
    have hwy' : σ w = y' := hwy
    subst hwy'
    have e3 : prepCol J V c₀ 5 y = prepCol J V c₀ 5 w := hcol2.trans (hcopy.col w hw)
    have hb : xor (adjMat J x y) (startMat J V c₀ x y) =
        xor (adjMat J u w) (startMat J V c₀ u w) := hBC x hx u hu y hy w hw e1 e3
    have hA' : startMat J V c₀ x y = startMat J' V' c₀' (σ u) (σ w) := hmat y hy (σ w) hy' hyy
    have hAc : startMat J' V' c₀' (σ u) (σ w) = startMat J V c₀ u w := hcopy.mat u hu w hw
    have hJc : adjMat J' (σ u) (σ w) = adjMat J u w := by
      unfold adjMat
      exact decide_eq_decide.2 (hJ u hu w hw)
    rw [hJc]
    rw [hA', hAc] at hb
    revert hb
    cases adjMat J x y <;> cases adjMat J u w <;> cases startMat J V c₀ u w <;> simp

/-! ### The names -/

/-- thm::independent, the names ("adjacency to the ordered `K` is part of the initial colours of
`J`"): if the names are labelled by their positions and the two numberings give the same
labelled unnamed graph and the same labelled initial colours, they give the same labelled
graph. (Inside `K`: the names are equivariant. Between `K` and the rest: the initial colours are
ranks of the same set of signatures on both sides, and a signature lists the positions of the
named neighbours, `Residual.sigRank_eq_iff`. Inside the rest: the hypothesis.) -/
theorem smul_eq_of_sameLabelled {G : Graph n} {I : Residual.Input n}
    {σ π π' : Equiv.Perm (Fin n)}
    (hn : ∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i)
    (hn' : ∀ i (hi : i < I.names.length), (π' (σ I.names[i]) : ℕ) = i)
    (h : Pieces.SameLabelled (lab π) (lab π') (Residual.rest I) (Residual.rest (σ • I))
      (adjMat (Residual.restGraph G I)) (adjMat (Residual.restGraph (σ • G) (σ • I)))
      (Residual.sigRank G I) (Residual.sigRank (σ • G) (σ • I))) :
    π' • σ • G = π • G := by
  -- a named vertex is matched with its image
  have hnamed : ∀ x x', x ∈ I.names → lab π x = lab π' x' → x' = σ x := by
    intro x x' hx hxx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    refine (lab_injective π' ?_).symm
    show (π' (σ I.names[i]) : ℕ) = lab π' x'
    rw [hn' i hi, ← hxx]
    exact (hn i hi).symm
  -- an unnamed vertex is matched with the image of an unnamed vertex
  have hrest : ∀ x x', x ∈ Residual.rest I → lab π x = lab π' x' →
      ∃ u ∈ Residual.rest I, x' = σ u := by
    intro x x' hx hxx
    have hm : lab π x ∈ (Residual.rest (σ • I)).image (lab π') := by
      rw [← h.1]
      exact mem_image_of_mem _ hx
    obtain ⟨z, hz, hzx⟩ := mem_image.1 hm
    have hzx' : z = x' := lab_injective π' (hzx.trans hxx)
    rw [Residual.rest_smul, mem_map] at hz
    obtain ⟨u, hu, huz⟩ := hz
    exact ⟨u, hu, by rw [← hzx', ← huz]; rfl⟩
  -- a named vertex and an unnamed one: the initial colour records the named neighbours
  have hmix : ∀ x y y', x ∈ I.names → y ∈ Residual.rest I → lab π y = lab π' y' →
      ((σ • G).Adj (σ x) y' ↔ G.Adj x y) := by
    intro x y y' hx hy hyy
    obtain ⟨w, hw, rfl⟩ := hrest y y' hy hyy
    have hy' : σ w ∈ Residual.rest (σ • I) := (Residual.mem_rest_smul_iff σ I w).2 hw
    have hcol : Residual.sigRank G I y = Residual.sigRank G I w := by
      rw [(h.2 y hy (σ w) hy' hyy).1]
      exact Residual.sigRank_smul σ G I w
    have hadj := ((Residual.sigRank_eq_iff G I hy hw).1 hcol).2 x hx
    rw [smul_adj_apply, G.adj_comm x w, G.adj_comm x y]
    exact hadj.symm
  have key : ∀ x y x' y', lab π x = lab π' x' → lab π y = lab π' y' →
      ((σ • G).Adj x' y' ↔ G.Adj x y) := by
    intro x y x' y' hxx hyy
    by_cases hx : x ∈ I.names <;> by_cases hy : y ∈ I.names
    · rw [hnamed x x' hx hxx, hnamed y y' hy hyy]
      exact smul_adj_apply σ G x y
    · rw [hnamed x x' hx hxx]
      exact hmix x y y' hx ((Residual.mem_rest_iff I y).2 hy) hyy
    · rw [hnamed y y' hy hyy, (σ • G).adj_comm, G.adj_comm x y]
      exact hmix y x x' hy ((Residual.mem_rest_iff I x).2 hx) hxx
    · have hx0 := (Residual.mem_rest_iff I x).2 hx
      have hy0 := (Residual.mem_rest_iff I y).2 hy
      obtain ⟨u, hu, rfl⟩ := hrest x x' hx0 hxx
      obtain ⟨w, hw, rfl⟩ := hrest y y' hy0 hyy
      have hu' : σ u ∈ Residual.rest (σ • I) := (Residual.mem_rest_smul_iff σ I u).2 hu
      have hw' : σ w ∈ Residual.rest (σ • I) := (Residual.mem_rest_smul_iff σ I w).2 hw
      have hm := (h.2 x hx0 (σ u) hu' hxx).2 y hy0 (σ w) hw' hyy
      unfold adjMat at hm
      have hm' := decide_eq_decide.1 hm
      rw [Residual.restGraph_adj, Residual.restGraph_adj] at hm'
      have e1 := (Residual.mem_rest_iff (σ • I) (σ u)).1 hu'
      have e2 := (Residual.mem_rest_iff (σ • I) (σ w)).1 hw'
      constructor
      · intro hh
        exact (hm'.2 ⟨hh, e1, e2⟩).1
      · intro hh
        exact (hm'.1 ⟨hh, hx, hy⟩).1
  ext a b
  show (σ • G).Adj (π'⁻¹ a) (π'⁻¹ b) ↔ G.Adj (π⁻¹ a) (π⁻¹ b)
  exact key (π⁻¹ a) (π⁻¹ b) (π'⁻¹ a) (π'⁻¹ b) (by simp [lab]) (by simp [lab])

/-! ### Canonicity of the whole second procedure -/

/-- The fixed matrix of the phases is symmetric on the unnamed vertices. -/
theorem isSymmOn_matOf (G : Graph n) (I : Residual.Input n) :
    IsSymmOn (matOf G I) (stateOf G I).act :=
  startMat_isSymmOn (Residual.restGraph G I) (Residual.rest I) (Residual.sigRank G I)

/-- **thm::independent, "the names and the decline flag are invariant; adjacency to the ordered
`K` is part of the initial colours of `J`"**: the matrix and the first state of the phases of a
relabelled graph with the relabelled naming are a copy. -/
theorem isCopy_matOf (σ : Equiv.Perm (Fin n)) (G : Graph n) (I : Residual.Input n) :
    IsCopy σ (matOf G I) (matOf (σ • G) (σ • I)) (stateOf G I) (stateOf (σ • G) (σ • I)) :=
  isCopy_start (J := Residual.restGraph G I) (J' := Residual.restGraph (σ • G) (σ • I))
    (V := Residual.rest I) (V' := Residual.rest (σ • I)) (c₀ := Residual.sigRank G I)
    (c₀' := Residual.sigRank (σ • G) (σ • I)) (Residual.rest_smul σ I)
    (fun x _ y _ => by rw [Residual.restGraph_smul]; exact smul_adj_apply σ _ x y)
    (fun x _ => Residual.sigRank_smul σ G I x)

/-- **components thm::independent (a), canonicity on a successful naming**: admissible outputs
on a graph with a naming and on a relabelled copy with the relabelled naming give the same
labelled graph (from `claim_zero`, `sameLabelled_start` and `smul_eq_of_sameLabelled`). -/
theorem IsOutput.smul_eq (hlc : ∀ k, IsCanonicalRel (lc k)) {G : Graph n} {I : Residual.Input n}
    {σ π π' : Equiv.Perm (Fin n)} (h : IsOutput lc G I π)
    (h' : IsOutput lc (σ • G) (σ • I) π') : π' • σ • G = π • G := by
  have hlen : (σ • I).names.length = I.names.length := by
    rw [Residual.smul_names, List.length_map]
  have h2' : IsOrder lc (matOf (σ • G) (σ • I)) (stateOf (σ • G) (σ • I)) I.names.length π' := by
    rw [← hlen]
    exact h'.2
  have h0 : Claim π π' (matOf G I) (matOf (σ • G) (σ • I)) (stateOf G I)
      (stateOf (σ • G) (σ • I)) 0 :=
    claim_zero (A := matOf G I) (A' := matOf (σ • G) (σ • I)) (s₀ := stateOf G I)
      (s₀' := stateOf (σ • G) (σ • I)) hlc (isSymmOn_matOf G I) (isCopy_matOf σ G I) h.2 h2'
  have h4 : Pieces.SameLabelled (lab π) (lab π') (Residual.rest I) (Residual.rest (σ • I))
      (adjMat (Residual.restGraph G I)) (adjMat (Residual.restGraph (σ • G) (σ • I)))
      (Residual.sigRank G I) (Residual.sigRank (σ • G) (σ • I)) :=
    sameLabelled_start (J := Residual.restGraph G I) (J' := Residual.restGraph (σ • G) (σ • I))
      (V := Residual.rest I) (V' := Residual.rest (σ • I)) (c₀ := Residual.sigRank G I)
      (c₀' := Residual.sigRank (σ • G) (σ • I)) (Residual.rest_smul σ I)
      (fun x _ y _ => by rw [Residual.restGraph_smul]; exact smul_adj_apply σ _ x y)
      (fun x _ => Residual.sigRank_smul σ G I x) h0
  have h5 : ∀ i (hi : i < I.names.length), (π' (σ I.names[i]) : ℕ) = i := by
    intro i hi
    have h3 := h'.1 i (by rw [hlen]; exact hi)
    simp only [Residual.smul_names, List.getElem_map] at h3
    exact h3
  exact smul_eq_of_sameLabelled h.1 h5 h4

/-- **components thm::independent (a): the second procedure is a canonical labelling
relation**: all admissible outputs on isomorphic graphs give the same labelled graph. -/
theorem indepOutput_isCanonicalRel (N : NamingRule) (C : Relations.GraphCanonizer) :
    IsCanonicalRel (IndepOutput (n := n) N C) := by
  have hW := (isCanonical_iff_rel _).1 (C.isCanonical n)
  rintro σ π π' G (⟨I, hI, h⟩ | ⟨hI, rfl⟩) (⟨I', hI', h'⟩ | ⟨hI', h'⟩)
  · have hs := N.sides_smul σ G
    rw [hI, hI', Option.map_some] at hs
    obtain rfl : I' = σ • I := Option.some.inj hs
    exact IsOutput.smul_eq (fun k => Residual.localCanon_isCanonicalRel C k) h h'
  · have hs := N.sides_smul σ G
    rw [hI, hI'] at hs
    exact absurd hs (by simp)
  · have hs := N.sides_smul σ G
    rw [hI, hI'] at hs
    exact absurd hs (by simp)
  · exact hW σ _ _ G rfl h'

end GraphLinear.Phases
