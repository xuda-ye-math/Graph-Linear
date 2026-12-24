import GraphLinear.Relations.GadgetPoints

/-!
# Isomorphisms of gadgets

Model lem::relations: colour-preserving isomorphisms of coloured structures and isomorphisms of
their gadgets correspond. A permutation `σ` of the original vertices acts on the constructed
points and lifts to the slots, moving the block of `c` to the block of the image of `c` and
keeping the offsets in the blocks (`gadget_lift`); no bound on the colours is needed.

Conversely, for colours below `K` the leaves of the gadget are the vertices of degree one, the
points are the vertices of degree at least two, and the number of leaves at the point of `c` is
`code X c + 2`. An isomorphism of gadgets therefore maps points to points of the same type code,
original vertices to original vertices and the pair point of `(x, y)` to the pair point of the
image pair (`gadget_restrict`).
-/

namespace GraphLinear.Relations

open Finset CorePt

variable {u : ℕ}

namespace CorePt

/-- A permutation of the original vertices acting on the constructed points. -/
def map (σ : Equiv.Perm (Fin u)) : CorePt u → CorePt u
  | orig x => orig (σ x)
  | pair x y => pair (σ x) (σ y)
  | int1 x y => int1 (σ x) (σ y)
  | int2 x y => int2 (σ x) (σ y)

theorem map_inv_map (σ : Equiv.Perm (Fin u)) (c : CorePt u) : map σ⁻¹ (map σ c) = c := by
  cases c <;> simp [map]

theorem map_map_inv (σ : Equiv.Perm (Fin u)) (c : CorePt u) : map σ (map σ⁻¹ c) = c := by
  cases c <;> simp [map]

/-- The action on constructed points as a bijection. -/
def mapEquiv (σ : Equiv.Perm (Fin u)) : CorePt u ≃ CorePt u :=
  ⟨map σ, map σ⁻¹, map_inv_map σ, map_map_inv σ⟩

theorem map_injective (σ : Equiv.Perm (Fin u)) : Function.Injective (map σ) :=
  (mapEquiv σ).injective

theorem arc_map (σ : Equiv.Perm (Fin u)) (c d : CorePt u) :
    Arc (map σ c) (map σ d) ↔ Arc c d := by
  cases c <;> cases d <;> simp [map, Arc]

theorem code_map (σ : Equiv.Perm (Fin u)) (X : Coloured u) (c : CorePt u) :
    code (σ • X) (map σ c) = code X c := by
  cases c <;> simp [map, CorePt.code]

end CorePt

/-- The slots as pairs of a constructed point and an offset. -/
noncomputable def slotEquiv (K : ℕ) : CorePt u × Fin (blockSize K) ≃ Fin (gadgetSize u K) :=
  Equiv.ofBijective _ ⟨slot_injective K, fun i => by
    obtain ⟨c, r, h⟩ := exists_slot i
    exact ⟨(c, r), h⟩⟩

/-- The lift of a permutation of the original vertices: the block of `c` goes to the block of
`map σ c`, with the offsets fixed. -/
noncomputable def liftPerm (K : ℕ) (σ : Equiv.Perm (Fin u)) : Equiv.Perm (Fin (gadgetSize u K)) :=
  (slotEquiv K).symm.trans (((mapEquiv σ).prodCongr (Equiv.refl _)).trans (slotEquiv K))

theorem liftPerm_slot (K : ℕ) (σ : Equiv.Perm (Fin u)) (c : CorePt u) (r : Fin (blockSize K)) :
    liftPerm K σ (slot K c r) = slot K (map σ c) r := by
  have h : (slotEquiv K).symm (slot K c r) = (c, r) := (slotEquiv K).symm_apply_eq.2 rfl
  simp only [liftPerm, Equiv.trans_apply, h, Equiv.prodCongr_apply, Prod.map]
  rfl

/-- Every colour-preserving isomorphism lifts to the gadget and acts on original slots as
before. -/
theorem gadget_lift (K : ℕ) (X : Coloured u) (σ : Equiv.Perm (Fin u)) :
    ∃ τ : Equiv.Perm (Fin (gadgetSize u K)),
      (∀ x, τ (origSlot K x) = origSlot K (σ x)) ∧ τ • gadget K X = gadget K (σ • X) := by
  refine ⟨liftPerm K σ, fun x => ?_, ?_⟩
  · rw [origSlot_eq_pt, origSlot_eq_pt, pt, pt, liftPerm_slot]
    rfl
  · rw [smul_eq_iff_adj]
    intro i j
    obtain ⟨c, r, rfl⟩ := exists_slot i
    obtain ⟨d, s, rfl⟩ := exists_slot j
    rw [liftPerm_slot, liftPerm_slot, gadget_adj_slot, gadget_adj_slot, code_map, arc_map,
      arc_map, (map_injective σ).eq_iff]

/-! ### Degrees -/

section Counts

variable {N : ℕ}

/-- The number of neighbours of a vertex. -/
def nbrCount (G : Graph N) [DecidableRel G.Adj] (v : Fin N) : ℕ := #(univ.filter (G.Adj v))

/-- The number of neighbours of degree one. -/
def leafCount (G : Graph N) [DecidableRel G.Adj] (v : Fin N) : ℕ :=
  #(univ.filter fun w => G.Adj v w ∧ nbrCount G w = 1)

variable {G H : Graph N} [DecidableRel G.Adj] [DecidableRel H.Adj] {τ : Equiv.Perm (Fin N)}

theorem nbrCount_iso (h : ∀ i j, G.Adj i j ↔ H.Adj (τ i) (τ j)) (v : Fin N) :
    nbrCount H (τ v) = nbrCount G v :=
  (card_equiv τ fun w => by simp [h]).symm

theorem leafCount_iso (h : ∀ i j, G.Adj i j ↔ H.Adj (τ i) (τ j)) (v : Fin N) :
    leafCount H (τ v) = leafCount G v :=
  (card_equiv τ fun w => by simp [h, nbrCount_iso h]).symm

end Counts

theorem pt_injective (K : ℕ) : Function.Injective (pt (u := u) K) := fun _ _ h =>
  (slot_inj.1 h).1

/-- For colours below `K` every type code fits into a block. -/
theorem code_add_two_lt (K : ℕ) {X : Coloured u} (hX : X.Bounded K) (c : CorePt u) :
    code X c + 2 < blockSize K := by
  unfold blockSize
  cases c with
  | orig x => have := hX.1 x; simp only [CorePt.code]; omega
  | pair x y => have := hX.2 x y; simp only [CorePt.code]; omega
  | int1 x y => have := hX.1 x; simp only [CorePt.code]; omega
  | int2 x y => have := hX.1 x; simp only [CorePt.code]; omega

theorem gadget_adj_pt (K : ℕ) (X : Coloured u) (c d : CorePt u) :
    (gadget K X).Adj (pt K c) (pt K d) ↔ Arc c d ∨ Arc d c := by
  rw [pt, pt, gadget_adj_slot]
  simp

/-- A slot other than a point has no neighbour except the point of its block. -/
theorem eq_pt_of_adj {K : ℕ} {X : Coloured u} {c : CorePt u} {r : Fin (blockSize K)}
    (hr : (r : ℕ) ≠ 0) {j : Fin (gadgetSize u K)} (h : (gadget K X).Adj (slot K c r) j) :
    j = pt K c := by
  obtain ⟨d, s, rfl⟩ := exists_slot j
  rw [gadget_adj_slot] at h
  rcases h with ⟨rfl, ⟨h0, -⟩ | ⟨hs, -⟩⟩ | ⟨h0, -⟩
  · exact absurd h0 hr
  · exact congrArg (slot K c) (Fin.ext hs)
  · exact absurd h0 hr

theorem nbrCount_slot_le_one {K : ℕ} (X : Coloured u) (c : CorePt u) {r : Fin (blockSize K)}
    (hr : (r : ℕ) ≠ 0) : nbrCount (gadget K X) (slot K c r) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  rw [mem_filter] at ha hb
  rw [eq_pt_of_adj hr ha.2, eq_pt_of_adj hr hb.2]

theorem nbrCount_slot_eq_one {K : ℕ} (X : Coloured u) (c : CorePt u) {r : Fin (blockSize K)}
    (hr : 1 ≤ (r : ℕ)) (hr' : (r : ℕ) ≤ code X c + 2) :
    nbrCount (gadget K X) (slot K c r) = 1 := by
  refine card_eq_one.2 ⟨pt K c, ext fun j => ?_⟩
  rw [mem_filter, mem_singleton]
  refine ⟨fun h => eq_pt_of_adj (by omega) h.2, ?_⟩
  rintro rfl
  refine ⟨mem_univ _, ?_⟩
  rw [pt, gadget_adj_slot]
  exact Or.inl ⟨rfl, Or.inr ⟨rfl, hr, hr'⟩⟩

/-- The point of a block has at least two neighbours (two of its leaves). -/
theorem two_le_nbrCount_pt (K : ℕ) (X : Coloured u) (c : CorePt u) :
    2 ≤ nbrCount (gadget K X) (pt K c) := by
  have hB : 2 < blockSize K := by unfold blockSize; omega
  have hc := one_le_code X c
  refine one_lt_card.2 ⟨slot K c ⟨1, by omega⟩, ?_, slot K c ⟨2, hB⟩, ?_, ?_⟩
  · rw [mem_filter, pt, gadget_adj_slot]
    exact ⟨mem_univ _, Or.inl ⟨rfl, Or.inl ⟨rfl, le_refl _, by rw [Fin.val_mk]; omega⟩⟩⟩
  · rw [mem_filter, pt, gadget_adj_slot]
    exact ⟨mem_univ _, Or.inl ⟨rfl, Or.inl ⟨rfl, by rw [Fin.val_mk]; omega,
      by rw [Fin.val_mk]; omega⟩⟩⟩
  · intro h
    have := congrArg Fin.val (slot_inj.1 h).2
    simp at this

/-- The leaves at the point of `c` are its first `code X c + 2` slots. -/
theorem leafCount_pt {K : ℕ} {X : Coloured u} (c : CorePt u) (hc : code X c + 2 < blockSize K) :
    leafCount (gadget K X) (pt K c) = code X c + 2 := by
  rw [leafCount, ← card_range (code X c + 2)]
  symm
  refine card_bij (fun a ha => slot K c ⟨a + 1, by rw [mem_range] at ha; omega⟩) ?_ ?_ ?_
  · intro a ha
    rw [mem_range] at ha
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, nbrCount_slot_eq_one X c (by simp) (by rw [Fin.val_mk]; omega)⟩
    rw [pt, gadget_adj_slot]
    exact Or.inl ⟨rfl, Or.inl ⟨rfl, by simp, by rw [Fin.val_mk]; omega⟩⟩
  · intro a _ b _ h
    have := Fin.mk.inj_iff.1 (slot_inj.1 h).2
    omega
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨d, s, rfl⟩ := exists_slot j
    obtain ⟨-, hadj, hone⟩ := hj
    by_cases hs : (s : ℕ) = 0
    · have h2 := two_le_nbrCount_pt K X d
      rw [pt, show (⟨0, blockSize_pos K⟩ : Fin (blockSize K)) = s from Fin.ext hs.symm] at h2
      omega
    rw [pt, gadget_adj_slot] at hadj
    rcases hadj with ⟨rfl, ⟨-, h1, h2⟩ | ⟨h0, -⟩⟩ | ⟨-, h0, -⟩
    · refine ⟨(s : ℕ) - 1, by rw [mem_range]; omega, ?_⟩
      congr 1
      ext
      rw [Fin.val_mk]
      omega
    · exact absurd h0 hs
    · exact absurd h0 hs

/-- Every isomorphism of gadgets maps original slots to original slots, and its restriction is
a colour-preserving isomorphism. -/
theorem gadget_restrict {K : ℕ} {X Y : Coloured u} (hX : X.Bounded K) (hY : Y.Bounded K)
    (τ : Equiv.Perm (Fin (gadgetSize u K))) (h : τ • gadget K X = gadget K Y) :
    ∃ σ : Equiv.Perm (Fin u), σ • X = Y ∧ ∀ x, τ (origSlot K x) = origSlot K (σ x) := by
  have hadj := (smul_eq_iff_adj τ _ _).1 h
  have hpt : ∀ c, ∃ d, τ (pt K c) = pt K d := by
    intro c
    obtain ⟨d, r, hdr⟩ := exists_slot (τ (pt K c))
    have h2 := two_le_nbrCount_pt K X c
    rw [← nbrCount_iso hadj, ← hdr] at h2
    have hr : (r : ℕ) = 0 := by
      by_contra hr
      have := nbrCount_slot_le_one Y d hr
      omega
    exact ⟨d, by rw [← hdr, pt]; exact congrArg (slot K d) (Fin.ext hr)⟩
  choose κ hκ using hpt
  have hcode : ∀ c, code Y (κ c) = code X c := by
    intro c
    have := leafCount_iso hadj (pt K c)
    rw [hκ, leafCount_pt _ (code_add_two_lt K hY _), leafCount_pt _ (code_add_two_lt K hX _)]
      at this
    omega
  have harc : ∀ c d, (Arc c d ∨ Arc d c) ↔ (Arc (κ c) (κ d) ∨ Arc (κ d) (κ c)) := by
    intro c d
    rw [← gadget_adj_pt, ← gadget_adj_pt, hadj, hκ, hκ]
  have hκinj : Function.Injective κ := by
    intro c d hcd
    have : τ (pt K c) = τ (pt K d) := by rw [hκ, hκ, hcd]
    exact pt_injective K (τ.injective this)
  have horig : ∀ x, ∃ z, κ (orig x) = orig z := by
    intro x
    have := hcode (orig x)
    rcases hk : κ (orig x) with z | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [hk] at this <;> simp only [CorePt.code] at this
    all_goals first | exact ⟨_, rfl⟩ | omega
  have hint1 : ∀ x y, ∃ a b, κ (int1 x y) = int1 a b := by
    intro x y
    have := hcode (int1 x y)
    rcases hk : κ (int1 x y) with z | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [hk] at this <;> simp only [CorePt.code] at this
    all_goals first | exact ⟨_, _, rfl⟩ | omega
  have hint2 : ∀ x y, ∃ a b, κ (int2 x y) = int2 a b := by
    intro x y
    have := hcode (int2 x y)
    rcases hk : κ (int2 x y) with z | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [hk] at this <;> simp only [CorePt.code] at this
    all_goals first | exact ⟨_, _, rfl⟩ | omega
  have hpair : ∀ x y, ∃ a b, κ (pair x y) = pair a b := by
    intro x y
    have := hcode (pair x y)
    rcases hk : κ (pair x y) with z | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [hk] at this <;> simp only [CorePt.code] at this
    all_goals first | exact ⟨_, _, rfl⟩ | omega
  choose σ0 hσ0 using horig
  have hσinj : Function.Injective σ0 := by
    intro x y hxy
    have : κ (orig x) = κ (orig y) := by rw [hσ0, hσ0, hxy]
    simpa using hκinj this
  let σ : Equiv.Perm (Fin u) := Equiv.ofBijective σ0 (Finite.injective_iff_bijective.1 hσinj)
  have hκpair : ∀ x y, κ (pair x y) = pair (σ0 x) (σ0 y) := by
    intro x y
    obtain ⟨a, b, hab⟩ := hpair x y
    obtain ⟨a1, b1, h1⟩ := hint1 x y
    obtain ⟨a2, b2, h2⟩ := hint2 x y
    have e1 := (harc (pair x y) (int1 x y)).1 (Or.inl ⟨rfl, rfl⟩)
    have e2 := (harc (int1 x y) (orig x)).1 (Or.inl rfl)
    have e3 := (harc (pair x y) (int2 x y)).1 (Or.inl ⟨rfl, rfl⟩)
    have e4 := (harc (int2 x y) (orig y)).1 (Or.inl rfl)
    rw [hab, h1] at e1
    rw [h1, hσ0] at e2
    rw [hab, h2] at e3
    rw [h2, hσ0] at e4
    simp only [Arc, or_false] at e1 e2 e3 e4
    rw [hab, e2, e4, e1.1, e3.2]
  refine ⟨σ, (Coloured.smul_eq_iff σ X Y).2 ⟨fun x => ?_, fun x y => ?_⟩, fun x => ?_⟩
  · have := hcode (orig x)
    rw [hσ0] at this
    simp only [CorePt.code] at this
    show Y.vc (σ0 x) = X.vc x
    omega
  · have := hcode (pair x y)
    rw [hκpair] at this
    simp only [CorePt.code] at this
    show Y.pc (σ0 x) (σ0 y) = X.pc x y
    omega
  · rw [origSlot_eq_pt, origSlot_eq_pt, hκ, hσ0]
    rfl

end GraphLinear.Relations
