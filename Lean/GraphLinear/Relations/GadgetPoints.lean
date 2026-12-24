import GraphLinear.Relations.Gadget

/-!
# The points and slots of the gadget

The gadget `gadget K X` of model lem::relations described through its constructed points: the
original vertices `orig x` and, for every ordered pair `(x, y)`, the pair point `pair x y`, the
first intermediate `int1 x y` and the second intermediate `int2 x y`. The index `CorePt.idx` is a
bijection onto the constructed indices `[0, coreCount u)`, the type code of `c` is `code X c`,
and the core arcs are `pair x y → int1 x y → orig x` and `pair x y → int2 x y → orig y`
(`CorePt.Arc`). Every vertex of the gadget is a slot `slot K c r` of the block of a constructed
point `c`; the point itself is `pt K c`. In these terms the adjacency of the gadget is explicit
(`gadget_adj_slot`): a point is joined to the next `code X c + 2` slots of its block, and points
are joined along the core arcs.
-/

namespace GraphLinear.Relations

variable {u : ℕ}

/-- The constructed points of the gadget. -/
inductive CorePt (u : ℕ) where
  /-- The original vertex `x`. -/
  | orig (x : Fin u)
  /-- The pair point of the ordered pair `(x, y)`. -/
  | pair (x y : Fin u)
  /-- The first intermediate of `(x, y)`, joined to the pair point and to `x`. -/
  | int1 (x y : Fin u)
  /-- The second intermediate of `(x, y)`, joined to the pair point and to `y`. -/
  | int2 (x y : Fin u)
  deriving DecidableEq

namespace CorePt

/-- The index `u x + y` of an ordered pair. -/
def pairIdx (x y : Fin u) : ℕ := u * x + y

theorem pairIdx_lt (x y : Fin u) : pairIdx x y < u ^ 2 := by
  have hx := x.isLt
  have hy := y.isLt
  calc u * x + y < u * x + u := by omega
    _ = u * (x + 1) := by ring
    _ ≤ u * u := Nat.mul_le_mul_left _ hx
    _ = u ^ 2 := (sq u).symm

theorem pairIdx_div (x y : Fin u) : pairIdx x y / u = x := by
  have hu : 0 < u := Nat.zero_lt_of_lt x.isLt
  rw [pairIdx, Nat.mul_add_div hu, Nat.div_eq_of_lt y.isLt, Nat.add_zero]

theorem pairIdx_mod (x y : Fin u) : pairIdx x y % u = y := by
  rw [pairIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

theorem pairIdx_inj {x y x' y' : Fin u} : pairIdx x y = pairIdx x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [← pairIdx_div x y, h, pairIdx_div]
    · rw [← pairIdx_mod x y, h, pairIdx_mod]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The index of a constructed point: the original vertices first, then the pair point and the
two intermediates of every ordered pair. -/
def idx : CorePt u → ℕ
  | orig x => x
  | pair x y => u + 3 * pairIdx x y
  | int1 x y => u + 3 * pairIdx x y + 1
  | int2 x y => u + 3 * pairIdx x y + 2

@[simp] theorem idx_orig (x : Fin u) : (orig x).idx = x := rfl

@[simp] theorem idx_pair (x y : Fin u) : (pair x y).idx = u + 3 * pairIdx x y := rfl

@[simp] theorem idx_int1 (x y : Fin u) : (int1 x y).idx = u + 3 * pairIdx x y + 1 := rfl

@[simp] theorem idx_int2 (x y : Fin u) : (int2 x y).idx = u + 3 * pairIdx x y + 2 := rfl

theorem idx_lt (c : CorePt u) : c.idx < coreCount u := by
  unfold coreCount
  cases c with
  | orig x => simp only [idx]; omega
  | pair x y => have := pairIdx_lt x y; simp only [idx]; omega
  | int1 x y => have := pairIdx_lt x y; simp only [idx]; omega
  | int2 x y => have := pairIdx_lt x y; simp only [idx]; omega

theorem idx_injective : Function.Injective (idx (u := u)) := by
  intro c d h
  cases c <;> cases d <;> simp only [idx, reduceCtorEq, orig.injEq, pair.injEq, int1.injEq,
    int2.injEq] at h ⊢ <;>
    first
    | exact Fin.ext h
    | omega
    | exact pairIdx_inj.1 (by omega)

theorem idx_inj {c d : CorePt u} : c.idx = d.idx ↔ c = d := idx_injective.eq_iff

/-- Every constructed index is the index of a constructed point. -/
theorem exists_idx {p : ℕ} (hp : p < coreCount u) : ∃ c : CorePt u, c.idx = p := by
  unfold coreCount at hp
  by_cases hpu : p < u
  · exact ⟨orig ⟨p, hpu⟩, rfl⟩
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; omega
    · exact h
  set t := (p - u) / 3 with ht
  have htu : t < u * u := by rw [← sq]; omega
  have hx : t / u < u := (Nat.div_lt_iff_lt_mul hu).2 htu
  have hy : t % u < u := Nat.mod_lt _ hu
  have hpair : pairIdx (⟨t / u, hx⟩ : Fin u) ⟨t % u, hy⟩ = t := Nat.div_add_mod t u
  have hr : (p - u) % 3 = 0 ∨ (p - u) % 3 = 1 ∨ (p - u) % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · exact ⟨pair ⟨t / u, hx⟩ ⟨t % u, hy⟩, by simp only [idx, hpair]; omega⟩
  · exact ⟨int1 ⟨t / u, hx⟩ ⟨t % u, hy⟩, by simp only [idx, hpair]; omega⟩
  · exact ⟨int2 ⟨t / u, hx⟩ ⟨t % u, hy⟩, by simp only [idx, hpair]; omega⟩

/-- The type code of a constructed point. -/
def code (X : Coloured u) : CorePt u → ℕ
  | orig x => 4 * X.vc x + 1
  | pair x y => 4 * X.pc x y + 2
  | int1 _ _ => 3
  | int2 _ _ => 4

theorem one_le_code (X : Coloured u) (c : CorePt u) : 1 ≤ code X c := by
  cases c <;> simp only [code] <;> omega

theorem coreCode_idx (X : Coloured u) (c : CorePt u) : coreCode X c.idx = code X c := by
  cases c with
  | orig x => simp [coreCode, idx, code, vcN, x.isLt]
  | pair x y =>
    have h1 : (u + 3 * pairIdx x y - u) % 3 = 0 := by omega
    have h2 : (u + 3 * pairIdx x y - u) / 3 = pairIdx x y := by omega
    have h0 : ¬ u + 3 * pairIdx x y < u := by omega
    simp [coreCode, code, h0, pairIdx_div, pairIdx_mod, pcN]
  | int1 x y =>
    have h0 : ¬ u + 3 * pairIdx x y + 1 < u := by omega
    have h1 : (u + 3 * pairIdx x y + 1 - u) % 3 = 1 := by omega
    simp [coreCode, code, h0, h1]
  | int2 x y =>
    have h0 : ¬ u + 3 * pairIdx x y + 2 < u := by omega
    have h1 : (u + 3 * pairIdx x y + 2 - u) % 3 = 2 := by omega
    simp [coreCode, code, h0, h1]

/-- The core arcs: from a pair point to its two intermediates, and from the intermediates of
`(x, y)` to `x` and to `y`. -/
def Arc : CorePt u → CorePt u → Prop
  | pair x y, int1 x' y' => x = x' ∧ y = y'
  | pair x y, int2 x' y' => x = x' ∧ y = y'
  | int1 x _, orig z => z = x
  | int2 _ y, orig z => z = y
  | _, _ => False

theorem coreArc_idx (c d : CorePt u) : coreArc u c.idx d.idx ↔ Arc c d := by
  cases c with
  | orig x =>
    have : ¬ u ≤ (x : ℕ) := by have := x.isLt; omega
    cases d <;> simp [coreArc, Arc, this]
  | pair x y =>
    have h1 : (u + 3 * pairIdx x y - u) % 3 = 0 := by omega
    have e1 : u + 3 * pairIdx x y + 1 = (int1 x y).idx := rfl
    have e2 : u + 3 * pairIdx x y + 2 = (int2 x y).idx := rfl
    have h : coreArc u (pair x y).idx d.idx ↔
        d.idx = u + 3 * pairIdx x y + 1 ∨ d.idx = u + 3 * pairIdx x y + 2 := by
      simp only [coreArc, idx_pair, h1]
      constructor
      · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> first | exact h | omega
      · intro h; exact ⟨by omega, Or.inl ⟨trivial, h⟩⟩
    rw [h, e1, e2, idx_inj, idx_inj]
    cases d <;> simp [Arc, eq_comm]
  | int1 x y =>
    have h1 : (u + 3 * pairIdx x y + 1 - u) % 3 = 1 := by omega
    have h2 : (u + 3 * pairIdx x y + 1 - u) / 3 = pairIdx x y := by omega
    have h : coreArc u (int1 x y).idx d.idx ↔ d.idx = (orig x).idx := by
      simp only [coreArc, idx_int1, h1, h2, pairIdx_div, idx_orig]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩⟩ <;> first | exact h | omega
      · intro h; exact ⟨by omega, Or.inr (Or.inl ⟨trivial, h⟩)⟩
    rw [h, idx_inj]
    cases d <;> simp [Arc, eq_comm]
  | int2 x y =>
    have h1 : (u + 3 * pairIdx x y + 2 - u) % 3 = 2 := by omega
    have h2 : (u + 3 * pairIdx x y + 2 - u) / 3 = pairIdx x y := by omega
    have h : coreArc u (int2 x y).idx d.idx ↔ d.idx = (orig y).idx := by
      simp only [coreArc, idx_int2, h1, h2, pairIdx_mod, idx_orig]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩⟩ <;> first | exact h | omega
      · intro h; exact ⟨by omega, Or.inr (Or.inr ⟨trivial, h⟩)⟩
    rw [h, idx_inj]
    cases d <;> simp [Arc, eq_comm]

theorem not_arc_self (c : CorePt u) : ¬ Arc c c := by
  cases c <;> simp [Arc]

end CorePt

open CorePt

theorem blockSize_pos (K : ℕ) : 0 < blockSize K := by
  unfold blockSize
  omega

/-- The slot `r` of the block of the constructed point `c`. -/
def slot (K : ℕ) (c : CorePt u) (r : Fin (blockSize K)) : Fin (gadgetSize u K) :=
  ⟨c.idx * blockSize K + r, by
    have h2 := r.isLt
    have h3 : (c.idx + 1) * blockSize K ≤ coreCount u * blockSize K :=
      Nat.mul_le_mul_right _ c.idx_lt
    rw [Nat.add_mul, Nat.one_mul] at h3
    unfold gadgetSize
    omega⟩

/-- The point of the block of `c`. -/
def pt (K : ℕ) (c : CorePt u) : Fin (gadgetSize u K) := slot K c ⟨0, blockSize_pos K⟩

theorem slot_div (K : ℕ) (c : CorePt u) (r : Fin (blockSize K)) :
    (slot K c r : ℕ) / blockSize K = c.idx := by
  rw [slot, Fin.val_mk, Nat.mul_comm, Nat.mul_add_div (blockSize_pos K),
    Nat.div_eq_of_lt r.isLt, Nat.add_zero]

theorem slot_mod (K : ℕ) (c : CorePt u) (r : Fin (blockSize K)) :
    (slot K c r : ℕ) % blockSize K = r := by
  rw [slot, Fin.val_mk, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

theorem slot_inj {K : ℕ} {c d : CorePt u} {r s : Fin (blockSize K)} :
    slot K c r = slot K d s ↔ c = d ∧ r = s := by
  constructor
  · intro h
    have h1 := slot_div K c r
    have h2 := slot_mod K c r
    rw [h, slot_div] at h1
    rw [h, slot_mod] at h2
    exact ⟨idx_injective h1.symm, Fin.ext h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem slot_injective (K : ℕ) :
    Function.Injective (fun q : CorePt u × Fin (blockSize K) => slot K q.1 q.2) := by
  rintro ⟨c, r⟩ ⟨d, s⟩ h
  obtain ⟨rfl, rfl⟩ := slot_inj.1 h
  rfl

/-- Every vertex of the gadget is a slot. -/
theorem exists_slot {K : ℕ} (i : Fin (gadgetSize u K)) :
    ∃ (c : CorePt u) (r : Fin (blockSize K)), slot K c r = i := by
  have hB := blockSize_pos K
  have hi : (i : ℕ) / blockSize K < coreCount u :=
    (Nat.div_lt_iff_lt_mul hB).2 i.isLt
  obtain ⟨c, hc⟩ := exists_idx hi
  refine ⟨c, ⟨(i : ℕ) % blockSize K, Nat.mod_lt _ hB⟩, Fin.ext ?_⟩
  simp only [slot, Fin.val_mk, hc]
  exact Nat.div_add_mod' _ _

theorem origSlot_eq_pt (K : ℕ) (x : Fin u) : origSlot K x = pt K (orig x) := by
  ext
  simp [origSlot, pt, slot, idx]

theorem gadgetArc_slot (K : ℕ) (X : Coloured u) (c d : CorePt u)
    (r s : Fin (blockSize K)) :
    gadgetArc K X (slot K c r) (slot K d s) ↔
      (c = d ∧ (r : ℕ) = 0 ∧ 1 ≤ (s : ℕ) ∧ (s : ℕ) ≤ code X c + 2) ∨
        ((r : ℕ) = 0 ∧ (s : ℕ) = 0 ∧ Arc c d) := by
  rw [gadgetArc, slot_div, slot_div, slot_mod, slot_mod, idx_inj, coreCode_idx, coreArc_idx]

/-- The adjacency of the gadget in terms of slots: a point and the next `code X c + 2` slots of
its block, and points along the core arcs. -/
theorem gadget_adj_slot (K : ℕ) (X : Coloured u) (c d : CorePt u) (r s : Fin (blockSize K)) :
    (gadget K X).Adj (slot K c r) (slot K d s) ↔
      (c = d ∧ (((r : ℕ) = 0 ∧ 1 ≤ (s : ℕ) ∧ (s : ℕ) ≤ code X c + 2) ∨
          ((s : ℕ) = 0 ∧ 1 ≤ (r : ℕ) ∧ (r : ℕ) ≤ code X c + 2))) ∨
        ((r : ℕ) = 0 ∧ (s : ℕ) = 0 ∧ (Arc c d ∨ Arc d c)) := by
  rw [gadget_adj, gadgetArc_slot, gadgetArc_slot, Ne, slot_inj]
  constructor
  · rintro ⟨-, (⟨rfl, h⟩ | h) | (⟨rfl, h⟩ | h)⟩
    · exact Or.inl ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨h.1, h.2.1, Or.inl h.2.2⟩
    · exact Or.inl ⟨rfl, Or.inr h⟩
    · exact Or.inr ⟨h.2.1, h.1, Or.inr h.2.2⟩
  · rintro (⟨rfl, h | h⟩ | ⟨hr, hs, h | h⟩)
    · refine ⟨fun h' => ?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
      have := congrArg Fin.val h'.2
      omega
    · refine ⟨fun h' => ?_, Or.inr (Or.inl ⟨rfl, h⟩)⟩
      have := congrArg Fin.val h'.2
      omega
    · refine ⟨fun h' => ?_, Or.inl (Or.inr ⟨hr, hs, h⟩)⟩
      rw [h'.1] at h
      exact not_arc_self d h
    · refine ⟨fun h' => ?_, Or.inr (Or.inr ⟨hs, hr, h⟩)⟩
      rw [h'.1] at h
      exact not_arc_self d h

end GraphLinear.Relations
