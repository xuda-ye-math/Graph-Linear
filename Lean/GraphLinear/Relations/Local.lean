import GraphLinear.Canon.Rank
import GraphLinear.Canon.Coloured
import GraphLinear.Relations.Canonizer

/-!
# Local compression of colours

The colours of records lem::local_ranks. A local instance carries global colours; compression
replaces each kind of colour (vertex colours, pair colours) by its rank among the values used on
the instance, which bounds all colours by `u ^ 2 + 1` and commutes with relabelling. Compression
is injective for fixed dictionaries of used values but not in general (a one-vertex example), so
records must carry the global colours. `localCanon` labels a structure with arbitrary colours:
compress, then use the gadget with the colour bound `u ^ 2 + 1`. The canonical copy of a local
instance does not depend on the enumeration of its vertices (relocation).
-/

namespace GraphLinear

open Finset

/-- Reindexing a finite family by an equivalence does not change its set of values. -/
theorem image_univ_comp_equiv {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq γ]
    (f : ι → γ) (e : κ ≃ ι) : univ.image (fun k => f (e k)) = univ.image f := by
  ext b
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

namespace Relations

variable {u : ℕ}

/-- The vertex colours used (the vertex dictionary). -/
def vertexDict (X : Coloured u) : Finset ℕ := univ.image X.vc

/-- The pair colours used (the pair dictionary). -/
def pairDict (X : Coloured u) : Finset ℕ := univ.image (fun p : Fin u × Fin u => X.pc p.1 p.2)

/-- Replace each kind of colour by its rank among the values used on this instance. -/
def compress (X : Coloured u) : Coloured u :=
  ⟨fun v => Rank.rankIn (vertexDict X) (X.vc v),
    fun v w => Rank.rankIn (pairDict X) (X.pc v w)⟩

theorem vertexDict_smul (σ : Equiv.Perm (Fin u)) (X : Coloured u) :
    vertexDict (σ • X) = vertexDict X :=
  image_univ_comp_equiv X.vc (σ⁻¹ : Equiv.Perm (Fin u))

theorem pairDict_smul (σ : Equiv.Perm (Fin u)) (X : Coloured u) :
    pairDict (σ • X) = pairDict X :=
  image_univ_comp_equiv (fun p : Fin u × Fin u => X.pc p.1 p.2)
    (Equiv.prodCongr (σ⁻¹ : Equiv.Perm (Fin u)) (σ⁻¹ : Equiv.Perm (Fin u)))

theorem compress_smul (σ : Equiv.Perm (Fin u)) (X : Coloured u) :
    compress (σ • X) = σ • compress X := by
  ext v
  · simp only [compress, vertexDict_smul, Coloured.smul_vc]
  · rename_i w
    simp only [compress, pairDict_smul, Coloured.smul_pc]

theorem compress_bounded (X : Coloured u) : (compress X).Bounded (u ^ 2 + 1) := by
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · have h1 := Rank.rankIn_lt_card (mem_image_of_mem X.vc (mem_univ v))
    have h2 : #(vertexDict X) ≤ u := card_image_le.trans_eq (by simp)
    have h3 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
    exact (h1.trans_le h2).trans_le (h3.trans (Nat.le_succ _))
  · have h1 := Rank.rankIn_lt_card
      (mem_image_of_mem (fun p : Fin u × Fin u => X.pc p.1 p.2) (mem_univ (v, w)))
    have h2 : #(pairDict X) ≤ u ^ 2 := card_image_le.trans_eq (by simp [sq])
    exact (h1.trans_le h2).trans (Nat.lt_succ_self _)

/-- Compression is injective for fixed dictionaries. -/
theorem eq_of_compress_eq {X Y : Coloured u} (h : compress X = compress Y)
    (hv : vertexDict X = vertexDict Y) (hp : pairDict X = pairDict Y) : X = Y := by
  ext v
  · have := congrArg (fun Z => Z.vc v) h
    simp only [compress, hv] at this
    have hX : X.vc v ∈ vertexDict Y := hv ▸ mem_image_of_mem X.vc (mem_univ v)
    exact (Rank.rankIn_inj hX (mem_image_of_mem Y.vc (mem_univ v))).1 this
  · rename_i w
    have := congrArg (fun Z => Z.pc v w) h
    simp only [compress, hp] at this
    have hX : X.pc v w ∈ pairDict Y :=
      hp ▸ mem_image_of_mem (fun p : Fin u × Fin u => X.pc p.1 p.2) (mem_univ (v, w))
    exact (Rank.rankIn_inj hX
      (mem_image_of_mem (fun p : Fin u × Fin u => Y.pc p.1 p.2) (mem_univ (v, w)))).1 this

/-- Without the dictionaries compression is not injective: one-vertex structures with different
colours (Paper §3.3). Records must therefore carry the global colours. -/
theorem exists_compress_eq_ne : ∃ X Y : Coloured 1, compress X = compress Y ∧ X ≠ Y := by
  have h0 : ∀ (s : Finset ℕ) (b : ℕ), (∀ a ∈ s, b ≤ a) → Rank.rankIn s b = 0 := fun s b h =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha => not_lt.2 (h a ha))
  refine ⟨⟨fun _ => 0, fun _ _ => 0⟩, ⟨fun _ => 1, fun _ _ => 0⟩, ?_, fun h => ?_⟩
  · ext v
    · simp only [compress]
      rw [h0 _ _ (by simp [vertexDict]), h0 _ _ (by simp [vertexDict])]
    · simp only [compress]
      rw [h0 _ _ (by simp [pairDict]), h0 _ _ (by simp [pairDict])]
  · have := congrArg (fun Z => Z.vc 0) h
    simp at this

/-- A rule canonical on the structures with colours below `u ^ 2 + 1`, applied after compression,
is canonical on all structures: compression commutes with relabelling and is injective for fixed
dictionaries, which relabelling does not change. -/
theorem isCanonical_comp_compress {c : Coloured u → Equiv.Perm (Fin u)}
    (hc : IsCanonicalOn {X : Coloured u | X.Bounded (u ^ 2 + 1)} c) :
    IsCanonical (fun X => c (compress X)) := by
  intro σ X
  have h := hc σ (compress X) (compress_bounded X)
  apply eq_of_compress_eq
  · simp only [compress_smul]
    exact h
  · simp only [vertexDict_smul]
  · simp only [pairDict_smul]

/-- Canonical labelling of a structure with arbitrary colours: compress, then use the gadget with
the colour bound `u ^ 2 + 1`. -/
def localCanon (C : GraphCanonizer) (X : Coloured u) : Equiv.Perm (Fin u) :=
  colouredCanon C (u ^ 2 + 1) (compress X)

/-- Relocation: the canonical copy of a local instance depends only on the set of its vertices,
not on their enumeration. -/
theorem canonForm_restrict_eq {n : ℕ} {c : Coloured u → Equiv.Perm (Fin u)} (hc : IsCanonical c)
    (X : Coloured n) (ι ι' : Fin u → Fin n) (hι : Function.Injective ι)
    (hι' : Function.Injective ι') (hrange : Set.range ι = Set.range ι') :
    c (X.restrict ι') • X.restrict ι' = c (X.restrict ι) • X.restrict ι := by
  have hmem : ∀ a, ι' a ∈ Set.range ι := fun a => by
    rw [hrange]
    exact Set.mem_range_self a
  let f : Fin u → Fin u := fun a => (Equiv.ofInjective ι hι).symm ⟨ι' a, hmem a⟩
  have hf : ∀ a, ι (f a) = ι' a := fun a => Equiv.apply_ofInjective_symm hι _
  let τ : Equiv.Perm (Fin u) := Equiv.ofBijective f (Finite.injective_iff_bijective.1
    fun a b h => hι' (by rw [← hf a, ← hf b, h]))
  have hτ : ∀ a, ι (τ a) = ι' a := hf
  have h : X.restrict ι' = τ⁻¹ • X.restrict ι := by
    rw [← Coloured.restrict_comp_perm]
    congr 1
    funext a
    exact (hτ a).symm
  rw [h]
  exact hc τ⁻¹ (X.restrict ι)

end Relations

end GraphLinear
