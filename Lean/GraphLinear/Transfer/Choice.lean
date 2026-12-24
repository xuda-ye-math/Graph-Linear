import GraphLinear.Anchors.Layers
import GraphLinear.Transfer.Rows
import GraphLinear.Trials.Counts

/-!
# The layers and the choice of the transfer (`anchors prop::transfer`)

A fresh representation of the law by the layers of `anchors lem::tree` with `s = n`: auxiliary
bits of rate `d' / n`, `d' = 4000 / η` (`dMark`), a mask of rate `a / n`, `a = 12288 / η²`
(`aMark`), with the threshold `k = ⌊η n / 16⌋` of the mask property (`kMask`). The exposed data
are the choice (`Choice`): the degree parities, the outcome of the naming and the masked pairs
between the names of the two sides. A good choice has a connected piece of the mask between the
names (`Choice.IsTree`, `Good`); its free positions are the rows from the unnamed vertices to
the tree names of the other side and the fair bits of the tree. Every free pair has a named end,
so the residual graph does not depend on them (`restGraph_congr_free`); two unnamed vertices of
the same initial colour collide (`collEv_of_sigRank`). The error of the rows (`errRows`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open Anchors (Bits graphOf layerGraph layerPos graphOf_adj_congr)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- `d' = 4000 / η`: the mean of the auxiliary layer is `d' / n`. -/
def dMark : ℕ := 4000 * Naming.etaInv

/-- The mask has rate `a / n` with `a = 12288 / η²`, so that `a ε² ≥ 48 ≥ 10 + 4 ln 3` for the
threshold `ε = η / 16` of `kMask` (the outline takes `ε = η / 100`). -/
def aMark : ℕ := 12288 * Naming.etaInv ^ 2

/-- The threshold `ε n` of the mask property, `ε = η / 16`. -/
def kMask (n : ℕ) : ℕ := n / (16 * Naming.etaInv)

/-- The rate of the auxiliary bits. -/
def alpha (n : ℕ) : ℝ := (dMark : ℝ) / n

/-- The rate of the mask. -/
def beta (n : ℕ) : ℝ := (aMark : ℝ) / n

/-- The rates of the four layers for the edge probabilities `pe`: the layers of
`anchors lem::tree` with `s = n`, `α = d' / n`, `β = a / n`. -/
def rates (pe : Sym2 (Fin n) → ℝ) : Layer × Pair n → ℝ := Anchors.rates (alpha n) (beta n) pe

/-- The rates are probabilities: for `D ≥ d' + a` and a law of the range. -/
theorem rates_spec {D : ℝ} (hD : (dMark : ℝ) + aMark ≤ D) {pe : Sym2 (Fin n) → ℝ}
    (hpe : HetRange D n pe) (hn : 2 ≤ n) :
    IsRates (rates pe) ∧ 2 * layerBase (alpha n) (beta n) ≠ 1 ∧ 0 ≤ alpha n ∧
      alpha n ≤ 1 / 2 ∧ 0 ≤ beta n ∧ beta n ≤ 1 := by
  have h2 := hpe.two_mul_le hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd0 : (0 : ℝ) ≤ dMark := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) < aMark := by
    have h : 0 < aMark := Nat.mul_pos (by norm_num) (pow_pos Naming.etaInv_pos 2)
    exact_mod_cast h
  have hα0 : 0 ≤ alpha n := div_nonneg hd0 hn0.le
  have hβ0 : 0 < beta n := div_pos ha0 hn0
  have hsum : alpha n + beta n ≤ D / n := by
    unfold alpha beta
    rw [← add_div]
    exact div_le_div_of_nonneg_right hD hn0.le
  have hDn : D / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  have hα1 : alpha n ≤ 1 / 2 := by linarith
  have hq1 : layerBase (alpha n) (beta n) < 1 / 2 := by
    unfold layerBase
    nlinarith [mul_nonneg hα0 hβ0.le]
  have hq2 : layerBase (alpha n) (beta n) ≤ D / n := by
    unfold layerBase
    nlinarith [mul_nonneg hα0 hβ0.le]
  refine ⟨?_, fun h => by linarith, hα0, hα1, hβ0.le, by linarith⟩
  unfold rates Anchors.rates
  refine isRates_layerRates ⟨hα0, by linarith⟩ ⟨hβ0.le, by linarith⟩ fun e => ?_
  exact templateRate_mem_Icc hq1
    ⟨hq2.trans (hpe e.1 e.2).1, (hpe e.1 e.2).2.trans (by linarith)⟩

/-- The fresh representation: the law of independent edges is the law of the graph of four
independent layers of bits. -/
theorem hetProb_eq_prob_rates (hq : 2 * layerBase (alpha n) (beta n) ≠ 1)
    (pe : Sym2 (Fin n) → ℝ) (S : Set (Graph n)) :
    hetProb pe S = prob (rates pe) {y : Bits n | graphOf y ∈ S} :=
  Anchors.hetProb_eq_prob_rates hq pe S

/-- The pairs of `M` between `X` and `Y`. -/
def bip (M : Graph n) (X Y : Finset (Fin n)) : Graph n :=
  SimpleGraph.fromRel fun a b => a ∈ X ∧ b ∈ Y ∧ M.Adj a b

/-- The pairs of `M` inside `C`. -/
def treeGraph (M : Graph n) (C : Finset (Fin n)) : Graph n :=
  SimpleGraph.fromRel fun a b => M.Adj a b ∧ a ∈ C ∧ b ∈ C

/-- The names of side `i`. -/
def namesOf (sd : Fin n → ℕ) (I : Residual.Input n) (i : ℕ) : Finset (Fin n) :=
  univ.filter fun v => v ∈ I.names ∧ sd v = i

/-- The exposed data: the degree parities, the outcome of the naming and the
masked pairs between the names of the two sides. -/
@[ext] structure Choice (n : ℕ) where
  /-- The degree parities (the sides). -/
  par : Fin n → ℕ
  /-- The outcome of the naming. -/
  out : Option (Residual.Input n)
  /-- The masked pairs between the names of the two sides. -/
  mask : Graph n

namespace Choice

variable (c : Choice n)

/-- The names and colours (empty after a decline). -/
def inp : Residual.Input n := c.out.getD ⟨[], fun _ => 0⟩

/-- `C` carries a connected piece of the mask between the names that misses fewer than `k`
names of each side (`anchors lem::tree`, part 1). -/
def IsTree (k : ℕ) (C : Finset (Fin n)) : Prop :=
  C ⊆ namesOf c.par c.inp 0 ∪ namesOf c.par c.inp 1 ∧
    (∀ a ∈ C, ∀ b ∈ C, (treeGraph c.mask C).Reachable a b) ∧
    ∀ i < 2, #(namesOf c.par c.inp i \ C) < k

/-- The chosen piece of the mask ("the tree choice depends only on data already seen"). The
whole connected piece is kept, not a spanning tree. -/
def comp (k : ℕ) : Finset (Fin n) := if h : ∃ C, c.IsTree k C then h.choose else ∅

/-- `L_i`: the names of side `i` on the tree. -/
def lset (k i : ℕ) : Finset (Fin n) := c.comp k ∩ namesOf c.par c.inp i

/-- The fair bits of the tree. -/
def treeBits (k : ℕ) : Finset (Layer × Pair n) := layerPos Layer.fair (treeGraph c.mask (c.comp k))

/-- The row of an unnamed vertex `v`: the auxiliary bits from `v` to the tree names of the
other side. -/
def rowBits (k : ℕ) (v : Fin n) : Finset (Layer × Pair n) :=
  univ.filter fun z => z.1 = Layer.aux ∧ v ∈ Residual.rest c.inp ∧
    ∃ u ∈ c.lset k (1 - c.par v), z.2.1 = s(v, u)

/-- All rows. -/
def allRows (k : ℕ) : Finset (Layer × Pair n) := (Residual.rest c.inp).biUnion (c.rowBits k)

/-- The free positions of the choice: the rows and the fair bits of the tree. -/
def free (k : ℕ) : Finset (Layer × Pair n) := c.allRows k ∪ c.treeBits k

/-- The requirement on a vertex: its prescribed degree parity. -/
def okSet (v : Fin n) : Set (Bits n) := {y | Naming.sideOf (graphOf y) v = c.par v}

/-- The row of `v` is good, it has at least twelve auxiliary ones. -/
def goodSet (k : ℕ) (v : Fin n) : Set (Bits n) := {y | 12 ≤ count (c.rowBits k v) y}

/-- `v` and `w` are on the same side and agree on that side's reserved columns. -/
def collEv (k : ℕ) (v w : Fin n) : Set (Bits n) :=
  {y | c.par v = c.par w ∧
    ∀ u ∈ c.lset k (1 - c.par v), ((graphOf y).Adj v u ↔ (graphOf y).Adj w u)}

/-- The rows of the choice with the outside `x`: every event is taken at the outcome patched
with `x` outside the rows. -/
def rows (k : ℕ) (x : Bits n) : Rows (Layer × Pair n) n where
  act := Residual.rest c.inp
  row := c.rowBits k
  ok v := {y | patch (c.allRows k) x y ∈ c.okSet v}
  good v := {y | patch (c.allRows k) x y ∈ c.goodSet k v}
  coll v w := {y | patch (c.allRows k) x y ∈ c.collEv k v w}

/-- The sample of the vertices with a good row. -/
def goodS (k : ℕ) (y : Bits n) : Sample n :=
  fun v => decide (v ∈ Residual.rest c.inp → y ∈ c.goodSet k v)

/-- `a` vertex-disjoint ordered pairs of unnamed vertices collide, each with a good first
row. -/
def pairedSet (k a : ℕ) : Set (Bits n) :=
  {y | ∃ prs : List (Fin n × Fin n), prs.length = a ∧ Refine.IsPairing prs ∧
    ∀ p ∈ prs, p.1 ∈ Residual.rest c.inp ∧ p.2 ∈ Residual.rest c.inp ∧
      y ∈ c.goodSet k p.1 ∧ y ∈ c.collEv k p.1 p.2}

end Choice

/-- The choice of an outcome of the bits. -/
def choice (y : Bits n) : Choice n where
  par := Naming.sideOf (graphOf y)
  out := Naming.sides (graphOf y)
  mask := bip (layerGraph Layer.mask y)
    (namesOf (Naming.sideOf (graphOf y)) ((Naming.sides (graphOf y)).getD ⟨[], fun _ => 0⟩) 0)
    (namesOf (Naming.sideOf (graphOf y)) ((Naming.sides (graphOf y)).getD ⟨[], fun _ => 0⟩) 1)

/-- The good choices: the naming succeeded and the mask between the names has a tree. -/
def Good (k : ℕ) : Set (Choice n) :=
  {c | (∃ y, choice y = c) ∧ c.out.isSome = true ∧ ∃ C, c.IsTree k C}
/-- The tree consists of names. -/
theorem Choice.mem_names_of_mem_comp (c : Choice n) (k : ℕ) {v : Fin n} (hv : v ∈ c.comp k) :
    v ∈ c.inp.names := by
  have hsub : c.comp k ⊆ namesOf c.par c.inp 0 ∪ namesOf c.par c.inp 1 := by
    unfold Choice.comp
    split_ifs with h
    · exact h.choose_spec.1
    · exact empty_subset _
  rcases mem_union.1 (hsub hv) with h | h
  · exact (mem_filter.1 h).2.1
  · exact (mem_filter.1 h).2.1

/-- Every free position is on a pair with a named end. -/
theorem Choice.named_of_mem_free (c : Choice n) (k : ℕ) {z : Layer × Pair n}
    (hz : z ∈ c.free k) : ∃ u ∈ c.inp.names, u ∈ z.2.1 := by
  rcases mem_union.1 hz with h | h
  · obtain ⟨v, -, hv⟩ := mem_biUnion.1 h
    obtain ⟨-, -, -, u, hu, he⟩ := mem_filter.1 hv
    exact ⟨u, c.mem_names_of_mem_comp k (mem_inter.1 hu).1, by rw [he]; simp⟩
  · obtain ⟨-, -, he⟩ := mem_filter.1 h
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep z.2.1
    have hab' : z.2.1 = s(a, b) := hab.symm
    rw [hab'] at he
    have hadj : (treeGraph c.mask (c.comp k)).Adj a b := he
    rw [treeGraph, SimpleGraph.fromRel_adj] at hadj
    have ha : a ∈ c.comp k := by
      rcases hadj.2 with h1 | h1
      · exact h1.2.1
      · exact h1.2.2
    exact ⟨a, c.mem_names_of_mem_comp k ha, by rw [hab']; simp⟩

/-- The residual graph does not depend on the free positions (every free pair has a named
end). -/
theorem restGraph_congr_free {k : ℕ} {c : Choice n} {x y : Bits n}
    (hxy : ∀ z, z ∉ c.free k → y z = x z) :
    Residual.restGraph (graphOf y) c.inp = Residual.restGraph (graphOf x) c.inp := by
  have key : ∀ a b : Fin n, a ∉ c.inp.names → b ∉ c.inp.names →
      ((graphOf y).Adj a b ↔ (graphOf x).Adj a b) := by
    intro a b ha hb
    refine graphOf_adj_congr fun l e he => hxy (l, e) fun hz => ?_
    obtain ⟨u, hu, hmem⟩ := c.named_of_mem_free k hz
    have hmem' : u ∈ (s(a, b) : Sym2 (Fin n)) := by
      rw [← he]
      exact hmem
    rcases Sym2.mem_iff.1 hmem' with rfl | rfl
    · exact ha hu
    · exact hb hu
  ext a b
  simp only [Residual.restGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨(key a b h.2.1 h.2.2).1 h.1, h.2⟩⟩
    · exact ⟨hne, Or.inr ⟨(key b a h.2.1 h.2.2).1 h.1, h.2⟩⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨(key a b h.2.1 h.2.2).2 h.1, h.2⟩⟩
    · exact ⟨hne, Or.inr ⟨(key b a h.2.1 h.2.2).2 h.1, h.2⟩⟩

/-- Deterministic (`Naming.sides_sigRank_eq_iff`): two unnamed vertices with the same
initial colour are on the same side and agree on that side's reserved columns. -/
theorem collEv_of_sigRank {k : ℕ} {y : Bits n} {c : Choice n} (hy : choice y = c)
    (hc : c ∈ Good k) {v w : Fin n} (hv : v ∈ Residual.rest c.inp)
    (hw : w ∈ Residual.rest c.inp)
    (h : Residual.sigRank (graphOf y) c.inp v = Residual.sigRank (graphOf y) c.inp w) :
    y ∈ c.collEv k v w := by
  subst hy
  obtain ⟨-, hsome, -⟩ := hc
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hsome
  have hI' : Naming.sides (graphOf y) = some I := hI
  have hinp : (choice y).inp = I := by
    unfold Choice.inp
    rw [hI]
    rfl
  rw [hinp] at hv hw h
  obtain ⟨h1, h2⟩ := (Naming.sides_sigRank_eq_iff hI' hv hw).1 h
  refine ⟨h1, fun u hu => h2 u ?_⟩
  have hu' := (mem_inter.1 hu).2
  rw [hinp] at hu'
  exact (mem_filter.1 hu').2.1

/-- `l = b^(j+1)`, the number of collisions that is allowed. -/
def lCol (j n : ℕ) : ℕ := b n ^ (j + 1)

/-- The error of the rows of one choice: the erased marks and the collisions. -/
def errRows (j : ℕ) (c₀ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ lCol j n * (100 : ℝ) ^ (4 * lCol j n) * exp (-c₀ * (L j n : ℝ)) +
    ((n : ℝ) ^ 2 + 1) ^ (lCol j n / 3 + 1) * (3 * alpha n ^ 12) ^ (lCol j n / 3 + 1)

theorem errRows_nonneg (j : ℕ) (c₀ : ℝ) (n : ℕ) : 0 ≤ errRows j c₀ n := by
  have h : (0 : ℝ) ≤ alpha n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold errRows
  positivity
/-- Two negligible errors add up to a negligible error. -/
theorem exp_add_exp_le {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ j : ℕ,
      exp (-c₁ * (b n : ℝ) ^ (j + 2)) + exp (-c₂ * (b n : ℝ) ^ (j + 2)) ≤
        exp (-c' * (b n : ℝ) ^ (j + 2)) := by
  have hm0 : 0 < min c₁ c₂ := lt_min h1 h2
  refine ⟨min c₁ c₂ / 2, by positivity, 2 ^ ⌈2 / min c₁ c₂⌉₊, fun n hn j => ?_⟩
  have hb : (⌈2 / min c₁ c₂⌉₊ : ℝ) < b n := by exact_mod_cast lt_b_of_two_pow_le hn
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast one_le_b n
  have hBb : (b n : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by
    calc (b n : ℝ) = (b n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b n : ℝ) ^ (j + 2) := pow_le_pow_right₀ hb1 (by omega)
  have hB0 : (0 : ℝ) ≤ (b n : ℝ) ^ (j + 2) := by positivity
  have h2m : 2 / min c₁ c₂ ≤ (b n : ℝ) ^ (j + 2) := (Nat.le_ceil _).trans (hb.le.trans hBb)
  have hmB : 2 ≤ min c₁ c₂ * (b n : ℝ) ^ (j + 2) := by
    rw [div_le_iff₀ hm0] at h2m
    linarith
  have e1 : exp (-c₁ * (b n : ℝ) ^ (j + 2)) ≤ exp (-min c₁ c₂ * (b n : ℝ) ^ (j + 2)) :=
    exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hB0])
  have e2 : exp (-c₂ * (b n : ℝ) ^ (j + 2)) ≤ exp (-min c₁ c₂ * (b n : ℝ) ^ (j + 2)) :=
    exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hB0])
  have h3 : exp (-min c₁ c₂ * (b n : ℝ) ^ (j + 2)) =
      exp (-(min c₁ c₂ / 2) * (b n : ℝ) ^ (j + 2)) *
        exp (-(min c₁ c₂ / 2) * (b n : ℝ) ^ (j + 2)) := by
    rw [← exp_add]
    congr 1
    ring
  have h4 : exp (-(min c₁ c₂ / 2) * (b n : ℝ) ^ (j + 2)) ≤ exp (-1) :=
    exp_le_exp.2 (by linarith)
  have h5 : exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [exp_neg]
    have h6 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h7 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h6
    linarith
  have h6 := exp_pos (-(min c₁ c₂ / 2) * (b n : ℝ) ^ (j + 2))
  rw [h3] at e1 e2
  nlinarith


end

end Transfer

end GraphLinear
