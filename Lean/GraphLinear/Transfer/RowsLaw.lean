import GraphLinear.Anchors.AbsorbFair
import GraphLinear.Transfer.Choice
import GraphLinear.Trials.ParityCount

/-!
# The conditional law of the rows (`anchors prop::transfer`, step X4)

The absorption with `S = univ` (`condExpect_parity_tree`, `anchors lem::tree` part 2): given all
bits except the fair bits of a connected graph `H` of masked pairs on `C`, the degree parities
are prescribed with a conditional probability that is a constant times the indicator of the
prescription outside `C`. For a good choice every free pair joins the two sides and has its
ends in the tree or among the unnamed vertices (`RowsLaw.free_pair`); so on the fibre of an
outcome with the choice, the choice is read off the degree parities, the parities of the
named vertices outside the tree are fixed, and the fair bits of the tree absorb the parities of
the tree. Given the choice and all other entries, the rows are independent, each conditioned on
its own parity requirement (`rows_law`).
-/

namespace GraphLinear

open Finset

namespace Transfer

open Random Samples Trials Real Scales
open Anchors (Bits graphOf layerGraph layerPos graphOf_adj_congr)
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- `anchors lem::tree`, part 2, for the transfer (absorption with `S = univ`): let `H` be a
connected graph of masked pairs on the vertex set `C`. Given all bits except the fair bits of
`H`, the conditional probability that the degree parities are `sd` is a constant `κ` (depending
on `H`, `C`, `sd` only) if the parities of the vertices outside `C` are those of `sd`, and zero
otherwise. -/
theorem condExpect_parity_tree {θ : Layer × Pair n → ℝ}
    (hfair : ∀ e, θ (Layer.fair, e) = 1 / 2) (H : Graph n) (C : Finset (Fin n))
    (hC : ∀ a b, H.Adj a b → a ∈ C ∧ b ∈ C) (hconn : ∀ a ∈ C, ∀ b ∈ C, H.Reachable a b)
    (sd : Fin n → ℕ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ y : Bits n,
      (∀ e : Pair n, e.1 ∈ H.edgeSet → y (Layer.mask, e) = true) →
      condExpect θ (layerPos Layer.fair H)
          (({y' | ∀ v, Naming.sideOf (graphOf y') v = sd v} : Set (Bits n)).indicator 1) y =
        κ * ({y' | ∀ v, v ∉ C → Naming.sideOf (graphOf y') v = sd v} :
          Set (Bits n)).indicator 1 y := by
  have hfair' : ∀ z ∈ layerPos Layer.fair H, θ z = 1 / 2 := by
    rintro ⟨l, e⟩ hz
    have hl : l = Layer.fair := (Anchors.mem_layerPos.1 hz).1
    subst hl
    exact hfair e
  by_cases hsd : ∀ v, sd v < 2
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · -- no edges: nothing is integrated out
      have hH : layerPos Layer.fair H = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨a, b, hab⟩ : ∃ a b, z.2.1 = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) z.2.1
        have hz' := (Anchors.mem_layerPos.1 hz).2
        rw [hab, SimpleGraph.mem_edgeSet] at hz'
        exact Finset.notMem_empty a (hC a b hz').1
      refine ⟨1, zero_le_one, fun y _ => ?_⟩
      rw [hH, condExpect_empty, one_mul]
      congr 1
      ext y'
      simp
    · set A : Finset (Fin n) := univ.filter fun v => sd v = 0 with hA
      have hpar : ∀ (G : Graph n) (v : Fin n),
          (Even (Refine.nbrCount G univ v) ↔ v ∈ A) ↔ Naming.sideOf G v = sd v := by
        intro G v
        have e : Refine.nbrCount G univ v = Refine.deg G v := rfl
        have hv := hsd v
        rw [e, Naming.sideOf, Nat.even_iff, hA, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        omega
      have hconn' : Anchors.ConnectedOn H C := ⟨hne, hC, hconn⟩
      refine ⟨(1 / 2) ^ #(layerPos Layer.fair H) * Anchors.absorbConst H C univ A,
        mul_nonneg (by positivity) (Anchors.absorbConst_nonneg _ _ _ _), fun y hy => ?_⟩
      have hmask : y ∈ Anchors.MaskEv H := by
        intro u v huv
        have hd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by simpa using H.ne_of_adj huv
        exact (mem_edgeSet_ofBits (fun e => y (Layer.mask, e)) ⟨s(u, v), hd⟩).2
          (hy ⟨s(u, v), hd⟩ huv)
      have e1 : ({y' | ∀ v, Naming.sideOf (graphOf y') v = sd v} : Set (Bits n)) =
          Anchors.ParEv univ A := by
        ext y'
        simp only [Set.mem_ofPred_eq, Anchors.ParEv, Anchors.Par, Finset.mem_univ, true_imp_iff]
        exact forall_congr' fun v => (hpar _ v).symm
      have e2 : ({y' | ∀ v, v ∉ C → Naming.sideOf (graphOf y') v = sd v} : Set (Bits n)) =
          Anchors.ExtEv univ A C := by
        ext y'
        simp only [Set.mem_ofPred_eq, Anchors.ExtEv, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact forall_congr' fun v => imp_congr_right fun _ => (hpar _ v).symm
      rw [e1, e2, condExpect_eq_mul_fibreSum θ _ hfair',
        Anchors.fibreSum_fair hconn' (Finset.subset_univ C) A y hmask]
      ring
  · simp only [not_forall, not_lt] at hsd
    obtain ⟨v, hv⟩ := hsd
    refine ⟨0, le_rfl, fun y _ => ?_⟩
    have hempty : ({y' | ∀ v, Naming.sideOf (graphOf y') v = sd v} : Set (Bits n)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y' hy' => ?_
      have h1 : Naming.sideOf (graphOf y') v = sd v := hy' v
      have h2 : Naming.sideOf (graphOf y') v < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rw [hempty, Set.indicator_empty, zero_mul]
    unfold condExpect
    simp

namespace RowsLaw

theorem treeGraph_le (M : Graph n) (C : Finset (Fin n)) : treeGraph M C ≤ M := by
  intro a b h
  rw [treeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h.1
  · exact h.1.symm

theorem bip_le (M : Graph n) (X Y : Finset (Fin n)) : bip M X Y ≤ M := by
  intro a b h
  rw [bip, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h.2.2
  · exact h.2.2.symm

theorem treeGraph_adj_mem {M : Graph n} {C : Finset (Fin n)} {a b : Fin n}
    (h : (treeGraph M C).Adj a b) : a ∈ C ∧ b ∈ C := by
  rw [treeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact ⟨h.2.1, h.2.2⟩
  · exact ⟨h.2.2, h.2.1⟩

/-- The chosen piece of a good choice carries a connected piece of the mask. -/
theorem isTree_comp {k : ℕ} {c : Choice n} (hc : c ∈ Good k) : c.IsTree k (c.comp k) := by
  obtain ⟨-, -, h⟩ := hc
  simp only [Choice.comp, h, ↓reduceDIte]
  exact h.choose_spec

/-- The sides of a good choice are Boolean. -/
theorem par_lt_two {k : ℕ} {c : Choice n} (hc : c ∈ Good k) (v : Fin n) : c.par v < 2 := by
  obtain ⟨⟨y, rfl⟩, -, -⟩ := hc
  exact Nat.mod_lt _ (by norm_num)

/-- A masked pair of a good choice joins the two sides. -/
theorem mask_adj {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {a b : Fin n} (h : c.mask.Adj a b) :
    c.par a ≠ c.par b := by
  obtain ⟨⟨y, rfl⟩, -, -⟩ := hc
  simp only [choice, bip, SimpleGraph.fromRel_adj, namesOf, mem_filter, mem_univ,
    true_and] at h
  show Naming.sideOf (graphOf y) a ≠ Naming.sideOf (graphOf y) b
  rcases h.2 with h | h
  · rw [h.1.2, h.2.1.2]
    omega
  · rw [h.1.2, h.2.1.2]
    omega

/-- No free position is a bit of the mask. -/
theorem layer_ne_mask {k : ℕ} {c : Choice n} {z : Layer × Pair n} (hz : z ∈ c.free k) :
    z.1 ≠ Layer.mask := by
  rcases mem_union.1 hz with h | h
  · obtain ⟨v, -, hzv⟩ := mem_biUnion.1 h
    rw [(mem_filter.1 hzv).2.1]
    exact fun h' => Layer.noConfusion h'
  · rw [(Anchors.mem_layerPos.1 h).1]
    exact fun h' => Layer.noConfusion h'

/-- The rows and the fair bits of the tree are disjoint. -/
theorem disjoint_rows_tree (c : Choice n) (k : ℕ) : Disjoint (c.allRows k) (c.treeBits k) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨v, -, hzv⟩ := mem_biUnion.1 h1
  have e1 := (mem_filter.1 hzv).2.1
  have e2 := (Anchors.mem_layerPos.1 h2).1
  rw [e1] at e2
  exact Layer.noConfusion e2

/-- Every free pair of a good choice joins the two sides, and each of its ends is on the tree or
unnamed. -/
theorem free_pair {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {z : Layer × Pair n}
    (hz : z ∈ c.free k) {a b : Fin n} (hab : z.2.1 = s(a, b)) :
    c.par a ≠ c.par b ∧ (a ∈ c.comp k ∨ a ∉ c.inp.names) := by
  rcases mem_union.1 hz with h | h
  · obtain ⟨v, hv, hzv⟩ := mem_biUnion.1 h
    obtain ⟨-, -, -, u, hu, he⟩ := mem_filter.1 hzv
    have hu' := mem_inter.1 hu
    have hpu : c.par u = 1 - c.par v := (mem_filter.1 hu'.2).2.2
    have hpv := par_lt_two hc v
    have hvn : v ∉ c.inp.names := (mem_filter.1 hv).2
    rw [hab] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, Or.inr hvn⟩
    · exact ⟨by omega, Or.inl hu'.1⟩
  · have hadj : (treeGraph c.mask (c.comp k)).Adj a b := by
      have h' := (Anchors.mem_layerPos.1 h).2
      rw [hab] at h'
      exact h'
    exact ⟨mask_adj hc (treeGraph_le _ _ hadj), Or.inl (treeGraph_adj_mem hadj).1⟩

/-- Outside the free positions two outcomes have the same pairs inside each side. -/
theorem adj_congr_side {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {y x : Bits n}
    (hyx : ∀ z, z ∉ c.free k → y z = x z) {a b : Fin n} (hab : c.par a = c.par b) :
    (graphOf y).Adj a b ↔ (graphOf x).Adj a b := by
  refine graphOf_adj_congr fun l e he => hyx (l, e) fun hz => ?_
  exact (free_pair hc hz he).1 hab

/-- Outside the free positions two outcomes give a named vertex off the tree the same side. -/
theorem side_congr_named {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {y x : Bits n}
    (hyx : ∀ z, z ∉ c.free k → y z = x z) {v : Fin n} (hvn : v ∈ c.inp.names)
    (hvC : v ∉ c.comp k) : Naming.sideOf (graphOf y) v = Naming.sideOf (graphOf x) v := by
  have h : Refine.nbrs (graphOf y) v = Refine.nbrs (graphOf x) v := by
    ext w
    simp only [Refine.nbrs, mem_filter, mem_univ, true_and]
    refine graphOf_adj_congr fun l e he => hyx (l, e) fun hz => ?_
    rcases (free_pair hc hz he).2 with h' | h'
    · exact hvC h'
    · exact h' hvn
  simp only [Naming.sideOf, Refine.deg, h]

/-- On the fibre of an outcome with the choice `c`, the choice is `c` exactly when the degree
parities are those of `c`. -/
theorem choice_eq_of_par {k : ℕ} {c : Choice n} (hc : c ∈ Good k) {x' y : Bits n}
    (hx' : choice x' = c) (hyx : ∀ z, z ∉ c.free k → y z = x' z)
    (hpar : ∀ v, Naming.sideOf (graphOf y) v = c.par v) : choice y = c := by
  have hpx : Naming.sideOf (graphOf x') = c.par := by
    rw [← hx']
    rfl
  have hp : Naming.sideOf (graphOf y) = Naming.sideOf (graphOf x') := by
    rw [hpx]
    exact funext hpar
  have hs : Naming.sides (graphOf y) = Naming.sides (graphOf x') := by
    refine Naming.sides_congr (fun v => by rw [hp]) fun a b hab => ?_
    rw [hpar, hpar] at hab
    exact adj_congr_side hc hyx hab
  have hm : layerGraph Layer.mask y = layerGraph Layer.mask x' := by
    unfold layerGraph
    congr 1
    funext e
    exact hyx (Layer.mask, e) fun hz => layer_ne_mask hz rfl
  rw [← hx']
  unfold choice
  rw [hp, hs, hm]

/-- The pairs of the tree of a choice of an outcome are masked at that outcome. -/
theorem mask_of_tree {k : ℕ} {c : Choice n} {x' : Bits n} (hx' : choice x' = c) (e : Pair n)
    (he : e.1 ∈ (treeGraph c.mask (c.comp k)).edgeSet) : x' (Layer.mask, e) = true := by
  have h1 : e.1 ∈ c.mask.edgeSet := SimpleGraph.edgeSet_mono (treeGraph_le _ _) he
  rw [← hx'] at h1
  have h2 : e.1 ∈ (layerGraph Layer.mask x').edgeSet :=
    SimpleGraph.edgeSet_mono (bip_le _ _ _) h1
  exact (mem_edgeSet_ofBits _ e).1 h2

end RowsLaw

open RowsLaw

/-- **Step X4 (the conditional law of the rows)**: for a good choice `c` there are a constant
`κ` and an event `A` of the bits outside the free positions such that, for every function `h`
that does not depend on the fair bits of the tree and every outside `x`, the conditional
expectation of `1[choice = c] h` over the free positions is `κ 1_A(x)` times the expectation
of `h` over the rows weighted by the indicator that every row meets its prescribed parity.
That is: given the choice and all other entries, the rows are independent, each conditioned on
its own parity requirement. -/
theorem rows_law {θ : Layer × Pair n → ℝ} (_hθ : IsRates θ)
    (hfair : ∀ e, θ (Layer.fair, e) = 1 / 2) (k : ℕ) (c : Choice n) (hc : c ∈ Good k) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ A : Set (Bits n), ∀ h : Bits n → ℝ, DetBy (↑(c.treeBits k))ᶜ h →
      ∀ x, condExpect θ (c.free k)
          (fun y => ({y | choice y = c} : Set (Bits n)).indicator 1 y * h y) x =
        κ * A.indicator 1 x *
          expect θ (fun y => (c.rows k x).okAll y * h (patch (c.allRows k) x y)) := by
  have htree := isTree_comp hc
  obtain ⟨κ, hκ, hlaw⟩ := condExpect_parity_tree hfair (treeGraph c.mask (c.comp k)) (c.comp k)
    (fun a b h => treeGraph_adj_mem h) htree.2.1 c.par
  let A : Set (Bits n) := {x | (∃ x', (∀ z, z ∉ c.free k → x' z = x z) ∧ choice x' = c) ∧
    ∀ v, v ∈ c.inp.names → v ∉ c.comp k → Naming.sideOf (graphOf x) v = c.par v}
  refine ⟨κ, hκ, A, fun h hh x => ?_⟩
  have key : ∀ y : Bits n, (∀ z, z ∉ c.allRows k → y z = x z) →
      condExpect θ (c.treeBits k) (({y | choice y = c} : Set (Bits n)).indicator 1) y =
        κ * A.indicator 1 x * ∏ v ∈ Residual.rest c.inp, (c.okSet v).indicator 1 y := by
    intro y hy
    have hyx : ∀ z, z ∉ c.free k → y z = x z := fun z hz =>
      hy z fun h' => hz (mem_union_left _ h')
    by_cases hA : x ∈ A
    · obtain ⟨⟨x', hx', hx'c⟩, hnamed⟩ := hA
      rw [Set.indicator_of_mem (show x ∈ A from ⟨⟨x', hx', hx'c⟩, hnamed⟩), Pi.one_apply,
        mul_one]
      have hyx' : ∀ z, z ∉ c.free k → y z = x' z := fun z hz => (hyx z hz).trans (hx' z hz).symm
      have e3 : condExpect θ (c.treeBits k)
          (({y | choice y = c} : Set (Bits n)).indicator 1) y =
          condExpect θ (c.treeBits k)
            (({y' | ∀ v, Naming.sideOf (graphOf y') v = c.par v} : Set (Bits n)).indicator 1)
            y := by
        refine condExpect_congr θ _ y fun y'' hy'' => ?_
        have hy''x' : ∀ z, z ∉ c.free k → y'' z = x' z := fun z hz =>
          (hy'' z fun h' => hz (mem_union_right _ h')).trans (hyx' z hz)
        have hiff : choice y'' = c ↔ ∀ v, Naming.sideOf (graphOf y'') v = c.par v :=
          ⟨fun h1 v => by rw [← h1]; rfl, fun h1 => choice_eq_of_par hc hx'c hy''x' h1⟩
        by_cases h1 : choice y'' = c
        · rw [Set.indicator_of_mem (show y'' ∈ {y | choice y = c} from h1),
            Set.indicator_of_mem (show y'' ∈ {y' | ∀ v, Naming.sideOf (graphOf y') v = c.par v}
              from hiff.1 h1)]
        · rw [Set.indicator_of_notMem (show y'' ∉ {y | choice y = c} from h1),
            Set.indicator_of_notMem (show y'' ∉ {y' | ∀ v, Naming.sideOf (graphOf y') v = c.par v}
              from fun h2 => h1 (hiff.2 h2))]
      have hmask : ∀ e : Pair n, e.1 ∈ (treeGraph c.mask (c.comp k)).edgeSet →
          y (Layer.mask, e) = true := fun e he =>
        (hyx' (Layer.mask, e) fun hz => layer_ne_mask hz rfl).trans (mask_of_tree hx'c e he)
      refine e3.trans ((hlaw y hmask).trans ?_)
      congr 1
      by_cases hall : ∀ v ∈ Residual.rest c.inp, y ∈ c.okSet v
      · rw [prod_eq_one fun v hv => by rw [Set.indicator_of_mem (hall v hv), Pi.one_apply]]
        refine Set.indicator_of_mem (show y ∈ {y' | ∀ v, v ∉ c.comp k →
          Naming.sideOf (graphOf y') v = c.par v} from fun v hvC => ?_) _
        by_cases hvn : v ∈ c.inp.names
        · rw [side_congr_named hc hyx hvn hvC]
          exact hnamed v hvn hvC
        · exact hall v (mem_filter.2 ⟨mem_univ _, hvn⟩)
      · push Not at hall
        obtain ⟨v, hv, hvn⟩ := hall
        rw [prod_eq_zero hv (Set.indicator_of_notMem hvn _)]
        refine Set.indicator_of_notMem (show y ∉ {y' | ∀ v, v ∉ c.comp k →
          Naming.sideOf (graphOf y') v = c.par v} from fun h' => hvn (h' v fun hvC => ?_)) _
        exact (mem_filter.1 hv).2 (c.mem_names_of_mem_comp k hvC)
    · rw [Set.indicator_of_notMem hA, mul_zero, zero_mul]
      have e4 : condExpect θ (c.treeBits k)
          (({y | choice y = c} : Set (Bits n)).indicator 1) y =
          condExpect θ (c.treeBits k) (fun _ => 0) y := by
        refine condExpect_congr θ _ y fun y'' hy'' => ?_
        refine Set.indicator_of_notMem (fun h1 => hA ?_) _
        have hy''x : ∀ z, z ∉ c.free k → y'' z = x z := fun z hz =>
          (hy'' z fun h' => hz (mem_union_right _ h')).trans (hyx z hz)
        have h1' : choice y'' = c := h1
        refine ⟨⟨y'', hy''x, h1'⟩, fun v hvn hvC => ?_⟩
        rw [← side_congr_named hc hy''x hvn hvC, ← h1']
        rfl
      rw [e4]
      unfold condExpect
      simp
  rw [show c.free k = c.allRows k ∪ c.treeBits k from rfl,
    condExpect_union θ (disjoint_rows_tree c k)]
  have e1 : condExpect θ (c.allRows k) (condExpect θ (c.treeBits k)
      (fun y => ({y | choice y = c} : Set (Bits n)).indicator 1 y * h y)) x =
      condExpect θ (c.allRows k) (fun y => h y * (κ * A.indicator 1 x *
        ∏ v ∈ Residual.rest c.inp, (c.okSet v).indicator 1 y)) x := by
    refine condExpect_congr θ _ x fun y hy => ?_
    have e5 : (fun y => ({y | choice y = c} : Set (Bits n)).indicator 1 y * h y) =
        fun y => h y * ({y | choice y = c} : Set (Bits n)).indicator 1 y :=
      funext fun _ => mul_comm _ _
    rw [e5, condExpect_mul_of_detBy θ _ hh, key y hy]
  have e6 : ∀ y, ∏ v ∈ Residual.rest c.inp, (c.okSet v).indicator 1 (patch (c.allRows k) x y) =
      (c.rows k x).okAll y := by
    intro y
    unfold Rows.okAll
    refine Finset.prod_congr rfl fun v _ => ?_
    show _ = ({y | patch (c.allRows k) x y ∈ c.okSet v} : Set (Bits n)).indicator 1 y
    rw [indicator_preimage]
  rw [e1, condExpect_eq_expect_patch]
  unfold Trials.expect wexpect
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only []
  rw [e6 y]
  ring

end

end Transfer

end GraphLinear
