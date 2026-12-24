import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.List.Chain

/-!
# Half-edge multigraphs

A half-edge multigraph has vertices, half-edges, the vertex of every half-edge and a
fixed-point-free involution pairing the two half-edges of an edge. Loops and parallel edges are
allowed. A half-edge is also read as an arc from its vertex to the vertex of the opposite
half-edge. This file has degrees, walks as lists of arcs, nonbacktracking walks, cycles,
isomorphisms and the dart multigraph of a simple graph.
-/

namespace GraphLinear

open Finset

/-- A half-edge multigraph: every half-edge `h` sits at the vertex `vtx h`, and the fixed-point-free
involution `opp` pairs the two half-edges of an edge. Loops and parallel edges are allowed; a loop
contributes two half-edges at its vertex. A half-edge is also read as the arc from `vtx h` to
`vtx (opp h)`. -/
structure HEGraph (V H : Type*) where
  /-- The vertex of a half-edge (the tail of the arc). -/
  vtx : H → V
  /-- The opposite half-edge (the reverse arc). -/
  opp : H → H
  opp_opp : ∀ h, opp (opp h) = h
  opp_ne : ∀ h, opp h ≠ h

namespace HEGraph

variable {V H : Type*} (X : HEGraph V H)

/-- The head of the arc `h`: the vertex of the opposite half-edge. -/
def head (h : H) : V := X.vtx (X.opp h)

@[simp] theorem head_opp (h : H) : X.head (X.opp h) = X.vtx h := by
  rw [head, X.opp_opp]

/-- The opposite half-edge map is injective. -/
theorem opp_injective : Function.Injective X.opp := fun a b h => by
  rw [← X.opp_opp a, h, X.opp_opp]

section Finite

variable [Fintype V] [DecidableEq V] [Fintype H]

/-- The degree of `v`: the number of half-edges at `v` (a loop counts twice). -/
def degree (v : V) : ℕ := #{h | X.vtx h = v}

/-- The maximum degree, zero for an empty vertex type. -/
def maxDegree : ℕ := univ.sup X.degree

/-- Every degree is at most the maximum degree. -/
theorem degree_le_maxDegree (v : V) : X.degree v ≤ X.maxDegree :=
  le_sup (f := X.degree) (mem_univ v)

/-- The maximum degree is at most any bound on all degrees. -/
theorem maxDegree_le {k : ℕ} (h : ∀ v, X.degree v ≤ k) : X.maxDegree ≤ k :=
  Finset.sup_le fun v _ => h v

omit [Fintype V] in
/-- The vertex of a half-edge has positive degree. -/
theorem degree_vtx_pos (h : H) : 0 < X.degree (X.vtx h) :=
  card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ h, rfl⟩⟩

end Finite

/-! ### Walks -/

/-- `X.WalkFromTo v w x`: the list of arcs `w` is a walk from `v` to `x` (the head of each arc is
the tail of the next one; the empty walk stays at `v = x`). -/
def WalkFromTo : V → List H → V → Prop
  | v, [], x => v = x
  | v, a :: w, x => X.vtx a = v ∧ WalkFromTo (X.head a) w x

/-- A list of arcs is nonbacktracking when no arc is immediately followed by its reverse. -/
def IsNonbacktracking (w : List H) : Prop := w.IsChain fun a b => b ≠ X.opp a

/-- A cycle: a nonempty closed walk that is nonbacktracking also across its end and whose arcs
have pairwise distinct tails. A loop is a cycle of length one, a pair of parallel edges gives a
cycle of length two. -/
def IsCycle (c : List H) : Prop :=
  c ≠ [] ∧ (∃ v, X.WalkFromTo v c v) ∧ X.IsNonbacktracking c ∧
    (∀ a b, c.getLast? = some a → c.head? = some b → b ≠ X.opp a) ∧ (c.map X.vtx).Nodup

@[simp] theorem walkFromTo_nil {v x : V} : X.WalkFromTo v [] x ↔ v = x := Iff.rfl

@[simp] theorem walkFromTo_cons {v x : V} {a : H} {w : List H} :
    X.WalkFromTo v (a :: w) x ↔ X.vtx a = v ∧ X.WalkFromTo (X.head a) w x := Iff.rfl

/-- A concatenation is a walk exactly when it splits into two walks. -/
theorem walkFromTo_append {v x : V} {w₁ w₂ : List H} :
    X.WalkFromTo v (w₁ ++ w₂) x ↔ ∃ y, X.WalkFromTo v w₁ y ∧ X.WalkFromTo y w₂ x := by
  induction w₁ generalizing v with
  | nil => simp
  | cons a w ih =>
    simp only [List.cons_append, walkFromTo_cons, ih]
    exact ⟨fun ⟨h1, y, h2, h3⟩ => ⟨y, ⟨h1, h2⟩, h3⟩, fun ⟨y, ⟨h1, h2⟩, h3⟩ => ⟨h1, y, h2, h3⟩⟩

/-- A walk extended by one arc at its end. -/
theorem walkFromTo_concat {v x : V} {w : List H} {a : H} :
    X.WalkFromTo v (w ++ [a]) x ↔ X.WalkFromTo v w (X.vtx a) ∧ X.head a = x := by
  rw [walkFromTo_append]
  simp only [walkFromTo_cons, walkFromTo_nil]
  exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩, fun ⟨h1, h2⟩ => ⟨_, h1, rfl, h2⟩⟩

/-- Read backwards, with every arc reversed, a walk from `v` to `x` is a walk from `x` to `v`. -/
theorem WalkFromTo.reverse {v x : V} {w : List H} (hw : X.WalkFromTo v w x) :
    X.WalkFromTo x (w.reverse.map X.opp) v := by
  induction w generalizing v with
  | nil => exact hw.symm
  | cons a w ih =>
    rw [List.reverse_cons, List.map_append, walkFromTo_append]
    refine ⟨X.head a, ih hw.2, ?_⟩
    simp only [List.map_cons, List.map_nil, walkFromTo_cons, walkFromTo_nil, head_opp]
    exact ⟨rfl, hw.1⟩

/-- Reversal preserves nonbacktracking walks. -/
theorem IsNonbacktracking.reverse {w : List H} (hw : X.IsNonbacktracking w) :
    X.IsNonbacktracking (w.reverse.map X.opp) := by
  unfold IsNonbacktracking at hw ⊢
  rw [List.isChain_map, List.isChain_reverse]
  refine List.IsChain.imp (fun a b hab h => hab ?_) hw
  rw [X.opp_opp] at h
  exact h.symm

/-! ### Isomorphisms -/

/-- An isomorphism of half-edge multigraphs: bijections of vertices and half-edges that commute
with `vtx` and `opp`. -/
structure Iso {W K : Type*} (X : HEGraph V H) (Y : HEGraph W K) where
  /-- The vertex bijection. -/
  vmap : V ≃ W
  /-- The half-edge bijection. -/
  hmap : H ≃ K
  vtx_hmap : ∀ h, Y.vtx (hmap h) = vmap (X.vtx h)
  opp_hmap : ∀ h, Y.opp (hmap h) = hmap (X.opp h)

namespace Iso

variable {X} {W K : Type*} {Y : HEGraph W K}

/-- The identity isomorphism. -/
def refl (X : HEGraph V H) : X.Iso X :=
  ⟨Equiv.refl V, Equiv.refl H, fun _ => rfl, fun _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (φ : X.Iso Y) : Y.Iso X where
  vmap := φ.vmap.symm
  hmap := φ.hmap.symm
  vtx_hmap k := by
    apply φ.vmap.injective
    rw [Equiv.apply_symm_apply, ← φ.vtx_hmap, Equiv.apply_symm_apply]
  opp_hmap k := by
    apply φ.hmap.injective
    rw [Equiv.apply_symm_apply, ← φ.opp_hmap, Equiv.apply_symm_apply]

/-- The composition of isomorphisms. -/
def trans {W' K' : Type*} {Z : HEGraph W' K'} (φ : X.Iso Y) (ψ : Y.Iso Z) : X.Iso Z where
  vmap := φ.vmap.trans ψ.vmap
  hmap := φ.hmap.trans ψ.hmap
  vtx_hmap h := by simp [ψ.vtx_hmap, φ.vtx_hmap]
  opp_hmap h := by simp [ψ.opp_hmap, φ.opp_hmap]

/-- Isomorphisms commute with heads. -/
theorem head_hmap (φ : X.Iso Y) (h : H) : Y.head (φ.hmap h) = φ.vmap (X.head h) := by
  rw [head, φ.opp_hmap, φ.vtx_hmap, head]

/-- Isomorphisms carry walks to walks. -/
theorem walkFromTo_map_iff (φ : X.Iso Y) {v x : V} {w : List H} :
    Y.WalkFromTo (φ.vmap v) (w.map φ.hmap) (φ.vmap x) ↔ X.WalkFromTo v w x := by
  induction w generalizing v with
  | nil => simp
  | cons a w ih => simp [φ.vtx_hmap, φ.head_hmap, ih]

/-- Isomorphisms carry nonbacktracking walks to nonbacktracking walks. -/
theorem isNonbacktracking_map_iff (φ : X.Iso Y) {w : List H} :
    Y.IsNonbacktracking (w.map φ.hmap) ↔ X.IsNonbacktracking w := by
  unfold IsNonbacktracking
  rw [List.isChain_map]
  refine ⟨List.IsChain.imp fun a b hab h => hab (by rw [h, φ.opp_hmap]),
    List.IsChain.imp fun a b hab h => hab (φ.hmap.injective (by rw [h, φ.opp_hmap]))⟩

/-- Isomorphisms carry cycles to cycles. -/
theorem isCycle_map_iff (φ : X.Iso Y) {c : List H} : Y.IsCycle (c.map φ.hmap) ↔ X.IsCycle c := by
  have hv : (c.map φ.hmap).map Y.vtx = (c.map X.vtx).map φ.vmap := by
    simp [List.map_map, Function.comp_def, φ.vtx_hmap]
  unfold IsCycle
  rw [hv, List.nodup_map_iff φ.vmap.injective, φ.isNonbacktracking_map_iff, Ne,
    List.map_eq_nil_iff]
  refine and_congr Iff.rfl (and_congr ⟨fun ⟨v, hv⟩ => ⟨φ.vmap.symm v, ?_⟩,
    fun ⟨v, hv⟩ => ⟨φ.vmap v, (φ.walkFromTo_map_iff).mpr hv⟩⟩ (and_congr Iff.rfl
    (and_congr ⟨fun h a b ha hb => ?_, fun h a b ha hb => ?_⟩ Iff.rfl)))
  · rw [← φ.walkFromTo_map_iff, Equiv.apply_symm_apply]
    exact hv
  · intro hab
    refine h (φ.hmap a) (φ.hmap b) (by simp [ha]) (by simp [hb]) ?_
    rw [hab, φ.opp_hmap]
  · simp only [List.getLast?_map, List.head?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [φ.opp_hmap]
    exact fun hab => h a' b' ha' hb' (φ.hmap.injective hab)

/-- An isomorphism carries a filter of the half-edges to the corresponding filter. -/
theorem filter_univ_eq [Fintype H] [Fintype K] (φ : X.Iso Y) {p : H → Prop} {q : K → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ h, q (φ.hmap h) ↔ p h) :
    univ.filter q = (univ.filter p).map φ.hmap.toEmbedding := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hk
    exact ⟨φ.hmap.symm k, (hpq _).mp (by rwa [Equiv.apply_symm_apply]), by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact (hpq a).mpr ha

section Finite

variable [DecidableEq V] [Fintype H] [DecidableEq W] [Fintype K]

/-- Isomorphisms preserve degrees. -/
theorem degree_eq (φ : X.Iso Y) (v : V) : Y.degree (φ.vmap v) = X.degree v := by
  refine (card_equiv φ.hmap fun h => ?_).symm
  simp [φ.vtx_hmap]

/-- Isomorphisms preserve the maximum degree. -/
theorem maxDegree_eq [Fintype V] [Fintype W] (φ : X.Iso Y) : Y.maxDegree = X.maxDegree := by
  refine le_antisymm (Y.maxDegree_le fun w => ?_) (X.maxDegree_le fun v => ?_)
  · rw [← φ.vmap.apply_symm_apply w, φ.degree_eq]
    exact X.degree_le_maxDegree _
  · rw [← φ.degree_eq]
    exact Y.degree_le_maxDegree _

end Finite

end Iso

/-! ### The dart multigraph of a simple graph -/

/-- The half-edge multigraph of a simple graph: half-edges are darts, `opp` reverses a dart. -/
def ofGraph {W : Type*} (G : SimpleGraph W) : HEGraph W G.Dart where
  vtx d := d.toProd.1
  opp d := d.symm
  opp_opp := SimpleGraph.Dart.symm_symm
  opp_ne := SimpleGraph.Dart.symm_ne

/-- The degree in the dart multigraph is the degree in the graph. -/
theorem ofGraph_degree {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : (ofGraph G).degree v = G.degree v :=
  G.dart_fst_fiber_card_eq_degree v

/-- The darts of isomorphic graphs correspond. -/
def dartEquiv {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    G.Dart ≃ G'.Dart where
  toFun d := ⟨Prod.map e e d.toProd, e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨Prod.map e.symm e.symm d.toProd, e.symm.map_adj_iff.mpr d.adj⟩
  left_inv _ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv _ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

/-- A graph isomorphism induces an isomorphism of the dart multigraphs. -/
def ofGraphIso {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    (ofGraph G).Iso (ofGraph G') where
  vmap := e.toEquiv
  hmap := dartEquiv e
  vtx_hmap _ := rfl
  opp_hmap _ := rfl

/-- A graph isomorphism induces an isomorphism of the dart multigraphs. -/
theorem ofGraph_iso {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    ∃ φ : (ofGraph G).Iso (ofGraph G'),
      (∀ v, φ.vmap v = e v) ∧ ∀ d, (φ.hmap d).toProd = Prod.map e e d.toProd :=
  ⟨ofGraphIso e, fun _ => rfl, fun _ => rfl⟩

end HEGraph

end GraphLinear
