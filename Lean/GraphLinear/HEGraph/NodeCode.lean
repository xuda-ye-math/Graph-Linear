import GraphLinear.Forest.Code
import GraphLinear.HEGraph.TreeCode

/-!
# Ball types in the format of rooted codes

The type of a vertex of a half-edge multigraph (`kernel def::seeds`) in the code format of records
lem::forest: the code `Forest.node` of the marked rooted unfolding of depth `a` through
nonbacktracking continuations (`nodeCode`), compared lexicographically. These codes have the same
equalities as the codes `rootCode` of the half-edge multigraph layer at every vertex
(`nodeCode_eq_iff_rootCode_eq`), so on tree balls they decide marked ball isomorphism
(`nodeCode_eq_iff_markedBallIso`); isomorphisms that preserve the marks preserve them.
-/

namespace GraphLinear

open Finset

/-- Two maps with the same equalities give the same equalities of mapped multisets. -/
theorem Multiset.map_eq_map_iff_of_eq_iff {α β γ : Type*} [Inhabited β] [Inhabited γ]
    {f : α → β} {g : α → γ} (hfg : ∀ a b, f a = f b ↔ g a = g b) {s t : Multiset α} :
    s.map f = t.map f ↔ s.map g = t.map g := by
  classical
  have h1 : ∃ φ : γ → β, ∀ a, f a = φ (g a) := by
    refine ⟨fun y => if hy : ∃ a, g a = y then f hy.choose else default, fun a => ?_⟩
    dsimp only
    split_ifs with hy
    · exact (hfg _ _).2 hy.choose_spec.symm
    · exact absurd ⟨a, rfl⟩ hy
  have h2 : ∃ ψ : β → γ, ∀ a, g a = ψ (f a) := by
    refine ⟨fun y => if hy : ∃ a, f a = y then g hy.choose else default, fun a => ?_⟩
    dsimp only
    split_ifs with hy
    · exact (hfg _ _).1 hy.choose_spec.symm
    · exact absurd ⟨a, rfl⟩ hy
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨ψ, hψ⟩ := h2
  have ef : ∀ u : _root_.Multiset α, u.map f = (u.map g).map φ := fun u => by
    rw [_root_.Multiset.map_map]
    exact _root_.Multiset.map_congr rfl fun a _ => hφ a
  have eg : ∀ u : _root_.Multiset α, u.map g = (u.map f).map ψ := fun u => by
    rw [_root_.Multiset.map_map]
    exact _root_.Multiset.map_congr rfl fun a _ => hψ a
  constructor
  · intro h
    rw [eg s, eg t, h]
  · intro h
    rw [ef s, ef t, h]

/-- `Bool.toNat` is injective. -/
theorem Bool.toNat_eq_toNat_iff (a b : _root_.Bool) : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> decide

namespace HEGraph

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The code, in the format of `Forest.node`, of the marked tree of the nonbacktracking
continuations of depth `d` below the arc `h`: the mark of its head, the number of continuations,
then the codes of the continuations in increasing lexicographic order, concatenated. -/
def arcNodeCode (mark : V → ℕ) : ℕ → H → List ℕ
  | 0, h => Forest.node (mark (X.head h)) 0
  | d + 1, h => Forest.node (mark (X.head h))
      ((univ.filter fun k => X.vtx k = X.head h ∧ k ≠ X.opp h).val.map (arcNodeCode mark d))

/-- The code, in the format of `Forest.node` (records lem::forest), of the marked rooted unfolding
of depth `a` at `v`: the mark of `v`, its degree, then the codes of the subtrees below its arcs in
increasing lexicographic order, concatenated. On tree balls this is the type of a candidate
(`kernel def::seeds`, `nodeCode_eq_iff_markedBallIso`); codes compare lexicographically. -/
def nodeCode (mark : V → ℕ) : ℕ → V → List ℕ
  | 0, v => Forest.node (mark v) 0
  | d + 1, v => Forest.node (mark v)
      ((univ.filter fun h => X.vtx h = v).val.map (X.arcNodeCode mark d))

theorem isCode_arcNodeCode (mark : V → ℕ) : ∀ (d : ℕ) (h : H),
    Forest.IsCode (X.arcNodeCode mark d h)
  | 0, h => by
    simp only [arcNodeCode]
    exact Forest.isCode_node (by simp)
  | d + 1, h => by
    simp only [arcNodeCode]
    refine Forest.isCode_node fun c hc => ?_
    obtain ⟨k, -, rfl⟩ := _root_.Multiset.mem_map.1 hc
    exact isCode_arcNodeCode mark d k

theorem isCode_nodeCode (mark : V → ℕ) (a : ℕ) (v : V) : Forest.IsCode (X.nodeCode mark a v) := by
  cases a with
  | zero =>
    simp only [nodeCode]
    exact Forest.isCode_node (by simp)
  | succ d =>
    simp only [nodeCode]
    refine Forest.isCode_node fun c hc => ?_
    obtain ⟨k, -, rfl⟩ := _root_.Multiset.mem_map.1 hc
    exact X.isCode_arcNodeCode mark d k

/-- The records codes of arcs and the library codes `arcCode` have the same equalities. -/
theorem arcNodeCode_eq_iff (mark : V → _root_.Bool) : ∀ (d : ℕ) (h h' : H),
    X.arcNodeCode (fun v => (mark v).toNat) d h = X.arcNodeCode (fun v => (mark v).toNat) d h' ↔
      X.arcCode mark d h = X.arcCode mark d h'
  | 0, h, h' => by
    simp only [arcNodeCode, arcCode, Encodable.encode_inj, Prod.mk.injEq, and_true]
    rw [Forest.node_inj (by simp) (by simp), Bool.toNat_eq_toNat_iff]
    simp
  | d + 1, h, h' => by
    have hc : ∀ (k : H), ∀ c ∈ (univ.filter fun j => X.vtx j = X.head k ∧ j ≠ X.opp k).val.map
        (X.arcNodeCode (fun v => (mark v).toNat) d), Forest.IsCode c := fun k c hc => by
      obtain ⟨j, -, rfl⟩ := _root_.Multiset.mem_map.1 hc
      exact X.isCode_arcNodeCode _ d j
    rw [X.arcCode_succ_eq_iff mark]
    simp only [arcNodeCode]
    rw [Forest.node_inj (hc h) (hc h'), Bool.toNat_eq_toNat_iff]
    exact and_congr Iff.rfl (Multiset.map_eq_map_iff_of_eq_iff (arcNodeCode_eq_iff mark d))

/-- The bridge to the library: the records code of the marked unfolding and the library code
`rootCode` have the same equalities (at every vertex, tree ball or not). -/
theorem nodeCode_eq_iff_rootCode_eq (mark : V → _root_.Bool) (a : ℕ) (v w : V) :
    X.nodeCode (fun v => (mark v).toNat) a v = X.nodeCode (fun v => (mark v).toNat) a w ↔
      X.rootCode mark a v = X.rootCode mark a w := by
  cases a with
  | zero =>
    simp only [nodeCode, rootCode, Encodable.encode_inj, Prod.mk.injEq, and_true]
    rw [Forest.node_inj (by simp) (by simp), Bool.toNat_eq_toNat_iff]
    simp
  | succ d =>
    have hc : ∀ (u : V), ∀ c ∈ (univ.filter fun h => X.vtx h = u).val.map
        (X.arcNodeCode (fun v => (mark v).toNat) d), Forest.IsCode c := fun u c hc => by
      obtain ⟨j, -, rfl⟩ := _root_.Multiset.mem_map.1 hc
      exact X.isCode_arcNodeCode _ d j
    rw [X.rootCode_succ_eq_iff mark]
    simp only [nodeCode]
    rw [Forest.node_inj (hc v) (hc w), Bool.toNat_eq_toNat_iff]
    exact and_congr Iff.rfl (Multiset.map_eq_map_iff_of_eq_iff (X.arcNodeCode_eq_iff mark d))

/-- On tree balls the records code decides marked ball isomorphism (`kernel def::seeds`: equal
types are isomorphic marked rooted balls). -/
theorem nodeCode_eq_iff_markedBallIso (mark : V → _root_.Bool) {v w : V} {a : ℕ}
    (hv : X.IsTreeBall v a) (hw : X.IsTreeBall w a) :
    X.nodeCode (fun v => (mark v).toNat) a v = X.nodeCode (fun v => (mark v).toNat) a w ↔
      X.MarkedBallIso mark v w a := by
  rw [nodeCode_eq_iff_rootCode_eq, X.rootCode_eq_iff mark hv hw]

section Iso

variable {X} {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K] {Y : HEGraph W K}
variable (φ : X.Iso Y)
include φ

/-- Isomorphisms preserve the records codes of arcs when they preserve the marks. -/
theorem Iso.arcNodeCode_eq {mark : V → ℕ} {mark' : W → ℕ}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) (d : ℕ) (h : H) :
    Y.arcNodeCode mark' d (φ.hmap h) = X.arcNodeCode mark d h := by
  induction d generalizing h with
  | zero => simp only [arcNodeCode, φ.head_hmap, hmark]
  | succ d ih =>
    simp only [arcNodeCode, φ.head_hmap, hmark]
    rw [φ.filter_univ_eq (p := fun k => X.vtx k = X.head h ∧ k ≠ X.opp h) fun k => by
      rw [φ.vtx_hmap, φ.vmap.apply_eq_iff_eq, φ.opp_hmap, Ne, φ.hmap.apply_eq_iff_eq]]
    rw [map_val, _root_.Multiset.map_map]
    exact congrArg _ (_root_.Multiset.map_congr rfl fun k _ => ih k)

/-- Isomorphisms preserve the records codes of the unfoldings when they preserve the marks. -/
theorem Iso.nodeCode_eq {mark : V → ℕ} {mark' : W → ℕ}
    (hmark : ∀ v, mark' (φ.vmap v) = mark v) (a : ℕ) (v : V) :
    Y.nodeCode mark' a (φ.vmap v) = X.nodeCode mark a v := by
  cases a with
  | zero => simp only [nodeCode, hmark]
  | succ d =>
    simp only [nodeCode, hmark]
    rw [φ.filter_univ_eq (p := fun h => X.vtx h = v) fun k => by
      rw [φ.vtx_hmap, φ.vmap.apply_eq_iff_eq]]
    rw [map_val, _root_.Multiset.map_map]
    exact congrArg _ (_root_.Multiset.map_congr rfl fun k _ => φ.arcNodeCode_eq hmark d k)

end Iso

end HEGraph

end GraphLinear
