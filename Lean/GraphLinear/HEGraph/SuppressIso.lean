import GraphLinear.HEGraph.Suppress

/-!
# Invariance of the suppression

An injective map of vertices together with a bijection of half-edges that commute with `vtx` and
`opp` induce an isomorphism of the suppressions: vertices outside the image have no half-edges,
so they are not kept. In particular isomorphic half-edge multigraphs have isomorphic
suppressions, and the kernel of the core graph, built on all vertices, is identified with the
kernel of a pairing on the core vertices.
-/

namespace GraphLinear.HEGraph

open Finset

variable {V H W K : Type*} {X : HEGraph V H} {Y : HEGraph W K}
variable [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K]
variable {f : V → W} {g : H ≃ K}

omit [DecidableEq H] [DecidableEq K] in
/-- Under an injective vertex map compatible with a half-edge bijection, degrees are kept. -/
theorem degree_eq_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (v : V) : Y.degree (f v) = X.degree v := by
  refine (card_equiv g fun h => ?_).symm
  simp only [mem_filter, mem_univ, true_and, hvtx]
  exact hf.eq_iff.symm

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq K] in
/-- Vertices outside the image of the vertex map have no half-edges. -/
theorem degree_eq_zero_of_equiv (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h)) {w : W}
    (hw : ∀ v, f v ≠ w) : Y.degree w = 0 := by
  rw [degree, card_eq_zero, filter_eq_empty_iff]
  intro k _ hk
  apply hw (X.vtx (g.symm k))
  rw [← hvtx, Equiv.apply_symm_apply, hk]

omit [DecidableEq H] [DecidableEq K] in
/-- Kept vertices correspond under an injective vertex map. -/
theorem kept_iff_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (v : V) : Y.Kept (f v) ↔ X.Kept v := by
  unfold Kept
  rw [degree_eq_of_equiv hf hvtx]

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq K] in
/-- Every kept vertex of the target lies in the image of the vertex map. -/
theorem exists_of_kept_of_equiv (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h)) {w : W}
    (hw : Y.Kept w) : ∃ v, f v = w := by
  by_contra hn
  push Not at hn
  exact hw.1 (degree_eq_zero_of_equiv hvtx hn)

/-- `other` commutes with the half-edge bijection. -/
theorem other_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (h : H) : Y.other (g h) = g (X.other h) := by
  by_cases hd : X.degree (X.vtx h) = 2
  · have hd' : Y.degree (Y.vtx (g h)) = 2 := by rw [hvtx, degree_eq_of_equiv hf hvtx]; exact hd
    rw [Y.other_eq_iff hd', hvtx, hvtx, vtx_other, Ne, g.apply_eq_iff_eq]
    exact ⟨rfl, X.other_ne hd⟩
  · have hd' : Y.degree (Y.vtx (g h)) ≠ 2 := by rw [hvtx, degree_eq_of_equiv hf hvtx]; exact hd
    rw [Y.other_of_degree_ne hd', X.other_of_degree_ne hd]

/-- The traversals correspond. -/
theorem arcSeq_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) (x : H) (k : ℕ) :
    Y.arcSeq (g x) k = g (X.arcSeq x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arcSeq_succ, arcSeq_succ, ih, hopp, other_of_equiv hf hvtx]

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
/-- Heads correspond. -/
theorem head_of_equiv (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) (h : H) : Y.head (g h) = f (X.head h) := by
  rw [head, hopp, hvtx, head]

/-- The lengths of the suppressed paths correspond. -/
theorem suppressLen_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) (x : H) :
    Y.suppressLen (g x) = X.suppressLen x := by
  have hp : ∀ k, Y.Kept (Y.head (Y.arcSeq (g x) k)) ↔ X.Kept (X.head (X.arcSeq x k)) :=
    fun k => by
      rw [arcSeq_of_equiv hf hvtx hopp, head_of_equiv hvtx hopp, kept_iff_of_equiv hf hvtx]
  classical
  unfold suppressLen
  by_cases hx : X.Reaches x
  · have hy : Y.Reaches (g x) := let ⟨k, hk⟩ := hx; ⟨k, (hp k).mpr hk⟩
    rw [dite_eq_left hx, dite_eq_left hy]
    exact Nat.find_congr' (hp _)
  · have hy : ¬ Y.Reaches (g x) := fun ⟨k, hk⟩ => hx ⟨k, (hp k).mp hk⟩
    rw [dite_eq_right hx, dite_eq_right hy]

/-- The suppressed matchings correspond. -/
theorem suppressOpp_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) (x : H) :
    Y.suppressOpp (g x) = g (X.suppressOpp x) := by
  rw [suppressOpp, suppressOpp, suppressLen_of_equiv hf hvtx hopp, arcSeq_of_equiv hf hvtx hopp,
    hopp]

variable (f g) in
/-- The isomorphism of the suppressions induced by an injective vertex map and a compatible
bijection of half-edges. -/
noncomputable def suppressIsoOfEquiv (hf : Function.Injective f)
    (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h)) (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) :
    X.suppress.Iso Y.suppress where
  vmap := Equiv.ofBijective (fun v => ⟨f v.1, (kept_iff_of_equiv hf hvtx v.1).mpr v.2⟩)
    ⟨fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)), fun w => by
      obtain ⟨v, hv⟩ := exists_of_kept_of_equiv hvtx w.2
      exact ⟨⟨v, (kept_iff_of_equiv hf hvtx v).mp (hv ▸ w.2)⟩, Subtype.ext hv⟩⟩
  hmap := g.subtypeEquiv fun h => by rw [hvtx, kept_iff_of_equiv hf hvtx]
  vtx_hmap h := Subtype.ext (hvtx h.1)
  opp_hmap h := Subtype.ext (suppressOpp_of_equiv hf hvtx hopp h.1)

variable (f g) in
/-- Suppression ignores vertices without half-edges: an injective map of vertices together with
a bijection of half-edges commuting with `vtx` and `opp` induces an isomorphism of the
suppressions (vertices of degree zero are not kept). This identifies the kernel of `G[C]`, built
on all vertices, with the kernel of a pairing on the core vertices. -/
theorem suppress_iso_of_equiv (hf : Function.Injective f) (hvtx : ∀ h, Y.vtx (g h) = f (X.vtx h))
    (hopp : ∀ h, Y.opp (g h) = g (X.opp h)) :
    ∃ ψ : X.suppress.Iso Y.suppress,
      (∀ v, (ψ.vmap v).1 = f v.1) ∧ ∀ h, (ψ.hmap h).1 = g h.1 :=
  ⟨suppressIsoOfEquiv f g hf hvtx hopp, fun _ => rfl, fun _ => rfl⟩

/-- Suppression is invariant: an isomorphism of half-edge multigraphs induces an isomorphism of
their suppressions over it. -/
theorem suppress_iso (φ : X.Iso Y) :
    ∃ ψ : X.suppress.Iso Y.suppress,
      (∀ v, (ψ.vmap v).1 = φ.vmap v.1) ∧ ∀ h, (ψ.hmap h).1 = φ.hmap h.1 :=
  suppress_iso_of_equiv φ.vmap φ.hmap φ.vmap.injective φ.vtx_hmap φ.opp_hmap

omit [DecidableEq H] [DecidableEq K] in
/-- Isomorphisms preserve kept vertices. -/
theorem Iso.kept_iff (φ : X.Iso Y) (v : V) : Y.Kept (φ.vmap v) ↔ X.Kept v :=
  kept_iff_of_equiv φ.vmap.injective φ.vtx_hmap v

end GraphLinear.HEGraph
