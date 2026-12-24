import GraphLinear.Forest.Canonical
import GraphLinear.Forest.Desc

/-!
# Extending a map of the roots to an automorphism of a rooted forest

In an acyclic rooted forest, an injective map of the roots into the roots that preserves the codes
of the rooted trees extends to a permutation of the vertices that carries parent pointers to parent
pointers: every tree is mapped onto the tree of the image root by an isomorphism of marked rooted
subtrees (records lem::forest, `code_eq_iff_subtreeIso`), and the trees of the fixed roots are
fixed pointwise.
-/

namespace GraphLinear.Forest.RForest

open Finset

variable {N : ℕ} {F : RForest N}

/-- An injective map `ρ` of the roots into the roots that preserves the codes extends to a
permutation of the vertices that carries every parent pointer to a parent pointer, agrees with `ρ`
on the roots and fixes every vertex of the tree of a root fixed by `ρ`. -/
theorem exists_perm_extend_roots (hF : F.Acyclic) (ρ : Fin N → Fin N)
    (hρ : ∀ r ∈ F.roots, ρ r ∈ F.roots) (hinj : Set.InjOn ρ F.roots)
    (hcode : ∀ r ∈ F.roots, F.code (ρ r) = F.code r) :
    ∃ σ : Equiv.Perm (Fin N), (∀ v, F.parent (σ v) = (F.parent v).map σ) ∧
      (∀ r ∈ F.roots, σ r = ρ r) ∧ ∀ r ∈ F.roots, ρ r = r → ∀ v ∈ F.desc r, σ v = v := by
  classical
  have hiso : ∀ r, r ∈ F.roots → ∃ g : F.desc r ≃ F.desc (ρ r),
      (∀ x : F.desc r, (x : Fin N) = r ↔ (g x : Fin N) = ρ r) ∧
      (∀ x y : F.desc r, F.parent x = some (y : Fin N) ↔ F.parent (g x) = some (g y : Fin N)) ∧
      (ρ r = r → ∀ x : F.desc r, (g x : Fin N) = x) := by
    intro r hr
    by_cases hfix : ρ r = r
    · refine ⟨Equiv.subtypeEquivRight fun x => by rw [hfix], fun x => ?_, fun x y => ?_,
        fun _ x => rfl⟩
      · simp [hfix]
      · simp
    · obtain ⟨g, hroot, -, hpar⟩ := (code_eq_iff_subtreeIso hF hF r (ρ r)).1 (hcode r hr).symm
      exact ⟨g, hroot, hpar, fun h => absurd h hfix⟩
  choose g hgroot hgpar hgfix using hiso
  choose rt hrt using fun v => (existsUnique_root_mem_desc hF v).exists
  have hrtu : ∀ v r, r ∈ F.roots → v ∈ F.desc r → rt v = r := fun v r hr hv =>
    (existsUnique_root_mem_desc hF v).unique (hrt v) ⟨hr, hv⟩
  let s : Fin N → Fin N := fun v => g (rt v) (hrt v).1 ⟨v, (hrt v).2⟩
  have hcongr : ∀ (v r₁ r₂ : Fin N), r₁ = r₂ → ∀ (h₁ : r₁ ∈ F.roots) (h₂ : r₂ ∈ F.roots)
      (hv₁ : v ∈ F.desc r₁) (hv₂ : v ∈ F.desc r₂),
      (g r₁ h₁ ⟨v, hv₁⟩ : Fin N) = g r₂ h₂ ⟨v, hv₂⟩ := by
    rintro v r₁ r₂ rfl h₁ h₂ hv₁ hv₂
    rfl
  have hs : ∀ v r (hr : r ∈ F.roots) (hv : v ∈ F.desc r), s v = g r hr ⟨v, hv⟩ :=
    fun v r hr hv => hcongr v _ _ (hrtu v r hr hv) _ _ _ _
  have hsroot : ∀ r ∈ F.roots, s r = ρ r := fun r hr => by
    rw [hs r r hr (mem_desc_self r)]
    exact (hgroot r hr ⟨r, mem_desc_self r⟩).1 rfl
  have hsinj : Function.Injective s := by
    intro v w hvw
    have hv : s v ∈ F.desc (ρ (rt v)) := (g _ _ _).2
    have hw : s w ∈ F.desc (ρ (rt w)) := (g _ _ _).2
    have hρeq : ρ (rt v) = ρ (rt w) := by
      by_contra hne
      exact disjoint_left.1 (disjoint_desc_roots hF (hρ _ (hrt v).1) (hρ _ (hrt w).1) hne) hv
        (hvw ▸ hw)
    have hr : rt v = rt w := hinj (hrt v).1 (hrt w).1 hρeq
    have hw' : w ∈ F.desc (rt v) := hr ▸ (hrt w).2
    rw [hs v (rt v) (hrt v).1 (hrt v).2, hs w (rt v) (hrt v).1 hw'] at hvw
    exact congrArg Subtype.val ((g _ _).injective (Subtype.ext hvw))
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsinj), fun v => ?_,
    fun r hr => hsroot r hr, fun r hr hfix v hv => ?_⟩
  · show F.parent (s v) = (F.parent v).map s
    by_cases hvr : v = rt v
    · have hroot : F.parent v = none := by
        rw [hvr]
        exact mem_roots.1 (hrt v).1
      rw [hroot, Option.map_none, ← mem_roots]
      have h := hsroot (rt v) (hrt v).1
      rw [← hvr] at h
      rw [h]
      exact hρ _ (hvr ▸ (hrt v).1)
    · obtain ⟨p, hp, hpm⟩ := exists_parent_mem_desc hF (hrt v).2 hvr
      rw [hp, Option.map_some, hs v (rt v) (hrt v).1 (hrt v).2, hs p (rt v) (hrt v).1 hpm]
      exact (hgpar (rt v) (hrt v).1 ⟨v, (hrt v).2⟩ ⟨p, hpm⟩).1 hp
  · show s v = v
    rw [hs v r hr hv]
    exact hgfix r hr hfix ⟨v, hv⟩

end GraphLinear.Forest.RForest
