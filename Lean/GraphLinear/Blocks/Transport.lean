import GraphLinear.Blocks.Thin
import GraphLinear.Blocks.Cut

/-!
# Transport of Thin and Cut

`Thin` and `Cut` commute with every map that is injective on the active set and maps it onto
the other active set: equivariance under permutations (the choices of the changes are invariant
under isomorphisms preserving the ordered colours), dependence on the entries and colours inside
the active set only, and the compressed instance on the points of the active set renumbered
`0, …, u - 1`.
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

section Transport

variable {m : ℕ} {M' : Mat m} {S' : Finset (Fin m)} {c' : Fin m → ℕ} {M : Mat n}
  {S : Finset (Fin n)} {c : Fin n → ℕ}

theorem cellOn_map (e : Fin m → Fin n) (hS : S'.image e = S) (hc : ∀ x ∈ S', c' x = c (e x))
    {x : Fin m} (hx : x ∈ S') : cellOn S c (e x) = (cellOn S' c' x).image e := by
  ext y
  simp only [mem_cellOn, mem_image, ← hS]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, by rw [hc z hz, hc x hx, h]⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, by rw [← hc z hz, ← hc x hx, h]⟩

theorem maj_image {D : Finset (Fin m)} (e : Fin m → Fin n) (he : Set.InjOn e D)
    (p : Fin n → Bool) : maj (D.image e) p = maj D fun z => p (e z) := by
  have h1 : (D.image e).filter (fun z => p z = true) = (D.filter fun z => p (e z) = true).image e :=
    filter_image
  have he' : Set.InjOn e (D.filter fun z => p (e z) = true) :=
    he.mono fun z hz => mem_coe.2 (mem_filter.1 (mem_coe.1 hz)).1
  rw [maj, maj, h1, card_image_of_injOn he, card_image_of_injOn he']

/-- Transport of a majority over a cell. -/
theorem maj_cell_map (e : Fin m → Fin n) (he : Set.InjOn e S') (hS : S'.image e = S)
    (hc : ∀ x ∈ S', c' x = c (e x)) {x : Fin m} (hx : x ∈ S') {p' : Fin m → Bool}
    {p : Fin n → Bool} (hp : ∀ z ∈ S', p' z = p (e z)) :
    maj (cellOn S' c' x) p' = maj (cellOn S c (e x)) p := by
  have he' : Set.InjOn e (cellOn S' c' x) :=
    he.mono fun z hz => mem_coe.2 (cellOn_subset S' c' x (mem_coe.1 hz))
  rw [cellOn_map e hS hc hx, maj_image e he']
  exact maj_congr fun z hz => hp z (cellOn_subset S' c' x hz)

variable (e : Fin m → Fin n) (he : Set.InjOn e S') (hS : S'.image e = S)
  (hM : ∀ x ∈ S', ∀ y ∈ S', M' x y = M (e x) (e y)) (hc : ∀ x ∈ S', c' x = c (e x))

include he hS hM hc

theorem thinR_map {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    thinR M' S' c' x y = thinR M S c (e x) (e y) := by
  unfold thinR
  rw [hM x hx y hy, maj_cell_map e he hS hc hx (p := fun z => M z (e y)) fun z hz => hM z hz y hy]

theorem thinU_map {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    thinU M' S' c' x y = thinU M S c (e x) (e y) := by
  unfold thinU
  rw [thinR_map e he hS hM hc hx hy,
    maj_cell_map e he hS (fun z hz => round_map e he hS hM hc hz) hy
      (p := fun z => thinR M S c (e x) z) fun z hz => thinR_map e he hS hM hc hx hz]

/-- **Transport of Thin** along a map that is injective on the active set `S'` and maps it onto
`S` (as `round_map`): equivariance under permutations, dependence on the entries inside `S × S`
and the colours of `S` only, and the compressed instance. The kept colours are transported by
`roundsOn_map`. -/
theorem thin_map {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    thin M' S' c' x y = thin M S c (e x) (e y) := by
  unfold thin symBy
  rw [roundsOn_map e he hS hM hc 2 hx, roundsOn_map e he hS hM hc 2 hy,
    thinU_map e he hS hM hc hx hy, thinU_map e he hS hM hc hy hx]

theorem cutR_map (t : ℕ) {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    cutR M' S' c' t x y = cutR M S c t (e x) (e y) := by
  unfold cutR
  rw [hM x hx y hy,
    maj_cell_map e he hS (fun z hz => roundsOn_map e he hS hM hc t hz) hy
      (p := fun z => M (e x) z) fun z hz => hM x hx z hz]

theorem cutFull_map (t : ℕ) {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    cutFull M' S' c' t x y = cutFull M S c t (e x) (e y) := by
  unfold cutFull
  refine decide_eq_decide.2 ?_
  rw [cellOn_map e hS (fun z hz => roundsOn_map e he hS hM hc (5 * t) hz) hy]
  constructor
  · intro h z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    rw [← cutR_map e he hS hM hc t hx (cellOn_subset _ _ _ hz')]
    exact h z' hz'
  · intro h z hz
    rw [cutR_map e he hS hM hc t hx (cellOn_subset _ _ _ hz)]
    exact h (e z) (mem_image_of_mem e hz)

theorem cutC_map (t : ℕ) {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    cutC M' S' c' t x y = cutC M S c t (e x) (e y) := by
  unfold cutC
  rw [cutR_map e he hS hM hc t hx hy, cutFull_map e he hS hM hc t hx hy]

/-- **Transport of Cut** (as `thin_map`). The kept colours are transported by `roundsOn_map`. -/
theorem cut_map (t : ℕ) {x y : Fin m} (hx : x ∈ S') (hy : y ∈ S') :
    cut M' S' c' t x y = cut M S c t (e x) (e y) := by
  unfold cut symBy
  rw [roundsOn_map e he hS hM hc (5 * t + 1) hx, roundsOn_map e he hS hM hc (5 * t + 1) hy,
    cutC_map e he hS hM hc t hx hy, cutC_map e he hS hM hc t hy hx]

end Transport

/-- Equivariance of Thin under a permutation of the points (model def::canonical: "the choice of
each change is invariant under isomorphisms preserving the ordered colors"). -/
theorem thin_perm (σ : Equiv.Perm (Fin n)) (J : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ)
    {x y : Fin n} (hx : σ x ∈ S) (hy : σ y ∈ S) :
    thin (fun a b => J (σ a) (σ b)) (S.image σ.symm) (fun a => c (σ a)) x y =
      thin J S c (σ x) (σ y) := by
  have hS : (S.image σ.symm).image σ = S := by
    rw [image_image, Equiv.self_comp_symm, image_id]
  exact thin_map σ σ.injective.injOn hS (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (mem_image.2 ⟨σ x, hx, σ.symm_apply_apply x⟩) (mem_image.2 ⟨σ y, hy, σ.symm_apply_apply y⟩)

/-- Equivariance of Cut under a permutation of the points. -/
theorem cut_perm (σ : Equiv.Perm (Fin n)) (A : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ)
    (t : ℕ) {x y : Fin n} (hx : σ x ∈ S) (hy : σ y ∈ S) :
    cut (fun a b => A (σ a) (σ b)) (S.image σ.symm) (fun a => c (σ a)) t x y =
      cut A S c t (σ x) (σ y) := by
  have hS : (S.image σ.symm).image σ = S := by
    rw [image_image, Equiv.self_comp_symm, image_id]
  exact cut_map σ σ.injective.injOn hS (fun _ _ _ _ => rfl) (fun _ _ => rfl) t
    (mem_image.2 ⟨σ x, hx, σ.symm_apply_apply x⟩) (mem_image.2 ⟨σ y, hy, σ.symm_apply_apply y⟩)

/-- Thin depends only on the entries inside `S × S` and the colours of `S`. -/
theorem thin_congr {J J' : Mat n} {S : Finset (Fin n)} {c c' : Fin n → ℕ}
    (hJ : ∀ x ∈ S, ∀ y ∈ S, J' x y = J x y) (hc : ∀ x ∈ S, c' x = c x) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) : thin J' S c' x y = thin J S c x y :=
  thin_map id (Set.injOn_id _) image_id hJ hc hx hy

/-- Cut depends only on the entries inside `S × S` and the colours of `S`. -/
theorem cut_congr {A A' : Mat n} {S : Finset (Fin n)} {c c' : Fin n → ℕ}
    (hA : ∀ x ∈ S, ∀ y ∈ S, A' x y = A x y) (hc : ∀ x ∈ S, c' x = c x) (t : ℕ) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) : cut A' S c' t x y = cut A S c t x y :=
  cut_map id (Set.injOn_id _) image_id hA hc t hx hy

/-! ### The compressed instance

The cost `O(u + h)` of refinement lem::thin and lem::cut is per call on the `u` active points, so
the machine works on the compressed instance: the points of `S` renumbered `0, …, u - 1` in
increasing order. The operations on the compressed instance are the operations on the active
set. -/

/-- The compressed matrix: the entries of `M` between the points of `S`, in increasing order. -/
def compressMat (M : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u) : Mat u := fun a b =>
  M (S.orderEmbOfFin hu a) (S.orderEmbOfFin hu b)

/-- The compressed colouring. -/
def compressCol (c : Fin n → ℕ) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u) : Fin u → ℕ :=
  fun a => c (S.orderEmbOfFin hu a)

/-- The rounds on the compressed instance are the rounds on the active set. -/
theorem roundsOn_compress (M : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u)
    (c : Fin n → ℕ) (k : ℕ) (a : Fin u) :
    roundsOn (compressMat M S hu) univ (compressCol c S hu) k a =
      roundsOn M S c k (S.orderEmbOfFin hu a) :=
  roundsOn_map (S.orderEmbOfFin hu) (S.orderEmbOfFin hu).injective.injOn
    (image_orderEmbOfFin_univ S hu) (fun _ _ _ _ => rfl) (fun _ _ => rfl) k (mem_univ a)

/-- `Thin` on the compressed instance is `Thin` on the active set. -/
theorem thin_compress (J : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u) (c : Fin n → ℕ)
    (a b : Fin u) :
    thin (compressMat J S hu) univ (compressCol c S hu) a b =
      thin J S c (S.orderEmbOfFin hu a) (S.orderEmbOfFin hu b) :=
  thin_map (S.orderEmbOfFin hu) (S.orderEmbOfFin hu).injective.injOn
    (image_orderEmbOfFin_univ S hu) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (mem_univ a)
    (mem_univ b)

/-- `Cut` on the compressed instance is `Cut` on the active set. -/
theorem cut_compress (A : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u) (c : Fin n → ℕ)
    (t : ℕ) (a b : Fin u) :
    cut (compressMat A S hu) univ (compressCol c S hu) t a b =
      cut A S c t (S.orderEmbOfFin hu a) (S.orderEmbOfFin hu b) :=
  cut_map (S.orderEmbOfFin hu) (S.orderEmbOfFin hu).injective.injOn
    (image_orderEmbOfFin_univ S hu) (fun _ _ _ _ => rfl) (fun _ _ => rfl) t (mem_univ a)
    (mem_univ b)

/-- The compressed instance has the ones of the active set. -/
theorem onesOn_compress (M : Mat n) (S : Finset (Fin n)) {u : ℕ} (hu : #S = u) :
    onesOn (compressMat M S hu) univ = onesOn M S := by
  have hS : ∀ f : Fin n → ℕ, ∑ x ∈ S, f x = ∑ a : Fin u, f (S.orderEmbOfFin hu a) := by
    intro f
    conv_lhs => rw [← image_orderEmbOfFin_univ S hu]
    exact sum_image (S.orderEmbOfFin hu).injective.injOn
  rw [onesOn_eq_between, onesOn_eq_between, between_eq_sum, between_eq_sum, hS]
  refine sum_congr rfl fun a _ => ?_
  rw [hS]
  rfl

end GraphLinear.Blocks
