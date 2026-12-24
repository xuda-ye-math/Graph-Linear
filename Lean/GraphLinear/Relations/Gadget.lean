import GraphLinear.Canon.Coloured
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-!
# The gadget from coloured structures to graphs

The construction of model lem::relations. A coloured structure `X` on `Fin u` with colours
below `K` becomes a simple graph `gadget K X` on `Fin (gadgetSize u K)`:
* the constructed points are the `u` original vertices and, for every ordered pair `(x, y)` with
  `t = x * u + y`, the pair point `u + 3 t`, the first intermediate `u + 3 t + 1` (joined to the
  pair point and to `x`) and the second intermediate `u + 3 t + 2` (joined to the pair point and
  to `y`); the diagonal pairs are included;
* every constructed point `p` has a type code `coreCode X p`: `4 c + 1` for an original vertex of
  colour `c`, `4 c + 2` for a pair point of colour `c`, `3` and `4` for the intermediates; the
  point with code `i` gets `i + 2` private leaves;
* every constructed point owns a block of `blockSize K = 4 K + 5` slots: the point, its leaves and
  isolated padding, so that the order of the gadget does not depend on the colours.

Isolated padding changes no isomorphism, and for the compressed colour bound `K = u ^ 2 + 1` the
order is at most `27 (u + 1) ^ 4`. The original vertices sit at the slots `origSlot K x`;
`readOff g` lists them in increasing order of their labels under `g`.
-/

namespace GraphLinear.Relations

variable {u : ℕ}

/-- The number of constructed points: `u` original vertices and three points per ordered pair. -/
def coreCount (u : ℕ) : ℕ := u + 3 * u ^ 2

/-- Every constructed point owns a block of slots: slot `0` is the point, the next slots are its
private leaves, the remaining slots are isolated padding. -/
def blockSize (K : ℕ) : ℕ := 4 * K + 5

/-- The number of vertices of the gadget for colours below `K`. -/
def gadgetSize (u K : ℕ) : ℕ := coreCount u * blockSize K

/-- The vertex colour at a natural index (`0` outside `[0, u)`). -/
def vcN (X : Coloured u) (a : ℕ) : ℕ := if h : a < u then X.vc ⟨a, h⟩ else 0

/-- The pair colour at natural indices (`0` outside `[0, u)²`). -/
def pcN (X : Coloured u) (a b : ℕ) : ℕ :=
  if h : a < u ∧ b < u then X.pc ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- The type code of a constructed point, a positive integer; the residue modulo `4` gives the
kind (original `1`, pair point `2`, first intermediate `3`, second intermediate `0`) and the
quotient gives the colour. The point with code `i` has `i + 2` private leaves. -/
def coreCode (X : Coloured u) (p : ℕ) : ℕ :=
  if p < u then 4 * vcN X p + 1
  else if (p - u) % 3 = 0 then 4 * pcN X ((p - u) / 3 / u) ((p - u) / 3 % u) + 2
  else if (p - u) % 3 = 1 then 3
  else 4

/-- The arcs between constructed points (symmetrized in `gadget`). -/
def coreArc (u p q : ℕ) : Prop :=
  u ≤ p ∧ (((p - u) % 3 = 0 ∧ (q = p + 1 ∨ q = p + 2)) ∨
    ((p - u) % 3 = 1 ∧ q = (p - u) / 3 / u) ∨ ((p - u) % 3 = 2 ∧ q = (p - u) / 3 % u))

instance (u p q : ℕ) : Decidable (coreArc u p q) := by
  unfold coreArc
  infer_instance

/-- The arcs of the gadget on slot indices: a point to each of its leaves, and the core arcs. -/
def gadgetArc (K : ℕ) (X : Coloured u) (i j : ℕ) : Prop :=
  (i / blockSize K = j / blockSize K ∧ i % blockSize K = 0 ∧ 1 ≤ j % blockSize K ∧
      j % blockSize K ≤ coreCode X (i / blockSize K) + 2) ∨
    (i % blockSize K = 0 ∧ j % blockSize K = 0 ∧ coreArc u (i / blockSize K) (j / blockSize K))

instance (K : ℕ) (X : Coloured u) (i j : ℕ) : Decidable (gadgetArc K X i j) := by
  unfold gadgetArc
  infer_instance

/-- The gadget graph of a coloured structure with colours below `K`. -/
def gadget (K : ℕ) (X : Coloured u) : Graph (gadgetSize u K) :=
  SimpleGraph.fromRel (fun i j => gadgetArc K X i.val j.val)

theorem gadget_adj (K : ℕ) (X : Coloured u) (i j : Fin (gadgetSize u K)) :
    (gadget K X).Adj i j ↔ i ≠ j ∧ (gadgetArc K X i.val j.val ∨ gadgetArc K X j.val i.val) :=
  SimpleGraph.fromRel_adj _ i j

instance (K : ℕ) (X : Coloured u) : DecidableRel (gadget K X).Adj := fun i j =>
  decidable_of_iff _ (gadget_adj K X i j).symm

/-- The slot of an original vertex. -/
def origSlot (K : ℕ) (x : Fin u) : Fin (gadgetSize u K) :=
  ⟨x.val * blockSize K,
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _))
      (by unfold blockSize; omega)⟩

@[simp] theorem origSlot_val (K : ℕ) (x : Fin u) : (origSlot K x : ℕ) = x.val * blockSize K :=
  rfl

theorem origSlot_injective (K : ℕ) : Function.Injective (origSlot (u := u) K) := by
  intro x y h
  have h' : x.val * blockSize K = y.val * blockSize K := congrArg Fin.val h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by unfold blockSize; omega) h')

/-- The order of the original vertices by their labels under `g`: `readOff g x` is the position
of `x` when the original vertices are sorted by `g` (ties, which do not occur for injective `g`,
by index). -/
def readOff {M : ℕ} (g : Fin u → Fin M) : Equiv.Perm (Fin u) := (Tuple.sort g).symm

/-- The size bound `O((u + 1)^4)` for compressed colours. -/
theorem gadgetSize_le (u : ℕ) : gadgetSize u (u ^ 2 + 1) ≤ 27 * (u + 1) ^ 4 := by
  unfold gadgetSize coreCount blockSize
  exact Nat.le.intro (k := 15 * u ^ 4 + 104 * u ^ 3 + 135 * u ^ 2 + 99 * u + 27) (by ring)

end GraphLinear.Relations
