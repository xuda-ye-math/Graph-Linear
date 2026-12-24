import GraphLinear.Canon.Basic
import GraphLinear.Canon.Rank
import GraphLinear.Forest.Code
import Mathlib.Order.Prod.Lex.Basic

/-!
# Rooted forests, rooted codes and level ranks

A rooted forest on `Fin N` with vertex marks is given by parent pointers (`none` at the roots)
and marks; permutations relabel it. The code of the marked rooted subtree at `v` is
`node (mark v) {codes of the children}` (records lem::forest), computed with fuel `N`. The level
ranks are the ranks of records lem::forest: at each depth, from the deepest level up, the dense
rank of the key (mark, number of children, sorted child ranks), with one common ranking per
level. Codes, level ranks, depths and acyclicity are invariant under relabelling. Codes are
compared lexicographically; the order of the level ranks at one depth is the order of the codes
(stated in the open lemmas of this layer), so ranks computed in one forest can be read as codes.
-/

namespace GraphLinear.Forest

open Finset

/-- A rooted forest on `Fin N` with vertex marks: `parent v = none` exactly at the roots. -/
@[ext] structure RForest (N : ℕ) where
  /-- The parent of a vertex, `none` at a root. -/
  parent : Fin N → Option (Fin N)
  /-- The mark of a vertex. -/
  mark : Fin N → ℕ

namespace RForest

variable {N N' : ℕ}

instance : MulAction (Equiv.Perm (Fin N)) (RForest N) where
  smul σ F := ⟨fun v => (F.parent (σ⁻¹ v)).map σ, fun v => F.mark (σ⁻¹ v)⟩
  one_smul F := by
    refine RForest.ext (funext fun v => ?_) rfl
    show (F.parent ((1 : Equiv.Perm (Fin N))⁻¹ v)).map (1 : Equiv.Perm (Fin N)) = F.parent v
    simp
  mul_smul σ τ F := by
    refine RForest.ext (funext fun v => ?_) rfl
    show (F.parent ((σ * τ)⁻¹ v)).map (σ * τ) = ((F.parent (τ⁻¹ (σ⁻¹ v))).map τ).map σ
    simp [Option.map_map, Function.comp_def, mul_inv_rev]

@[simp] theorem smul_parent (σ : Equiv.Perm (Fin N)) (F : RForest N) (v : Fin N) :
    (σ • F).parent v = (F.parent (σ⁻¹ v)).map σ := rfl

@[simp] theorem smul_mark (σ : Equiv.Perm (Fin N)) (F : RForest N) (v : Fin N) :
    (σ • F).mark v = F.mark (σ⁻¹ v) := rfl

/-- One step towards the roots. -/
def step (F : RForest N) (o : Option (Fin N)) : Option (Fin N) := o.bind F.parent

/-- The ancestor `k` steps above `v` (`none` beyond the root). -/
def anc (F : RForest N) (v : Fin N) (k : ℕ) : Option (Fin N) := F.step^[k] (some v)

/-- The parent pointers have no cycle: every vertex reaches a root within `N` steps. -/
def Acyclic (F : RForest N) : Prop := ∀ v, F.anc v N = none

/-- The roots. -/
def roots (F : RForest N) : Finset (Fin N) := univ.filter (fun v => F.parent v = none)

/-- The children of a vertex. -/
def children (F : RForest N) (v : Fin N) : Finset (Fin N) :=
  univ.filter (fun c => F.parent c = some v)

/-- The depth of a vertex: its distance from its root. -/
def depth (F : RForest N) (v : Fin N) : ℕ :=
  #((range N).filter (fun k => (F.anc v (k + 1)).isSome))

/-- The vertices of the subtree at `v` (`v` included). -/
def desc (F : RForest N) (v : Fin N) : Finset (Fin N) :=
  univ.filter (fun w => ∃ k ∈ range N, F.anc w k = some v)

/-- The rooted code with fuel: `node` of the mark and of the codes of the children. -/
def codeAux (F : RForest N) : ℕ → Fin N → List ℕ
  | 0, _ => []
  | k + 1, v => node (F.mark v) ((F.children v).val.map (F.codeAux k))

/-- The canonical code of the marked rooted subtree at `v`: the mark, the number of children, then
the codes of the children in increasing lexicographic order. Codes are compared in the
lexicographic order of `List ℕ`; this order is intrinsic and is the order of the level ranks. -/
def code (F : RForest N) (v : Fin N) : List ℕ := F.codeAux N v

/-- The key ranked at a level: the mark, the number of children, then the sorted list of child
ranks. -/
def levelKey (F : RForest N) (r : Fin N → ℕ) (v : Fin N) : ℕ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (F.mark v, toLex (#(F.children v), ((F.children v).val.map r).sort (· ≤ ·)))

/-- The level ranks with fuel. -/
def rankAux (F : RForest N) : ℕ → Fin N → ℕ
  | 0, _ => 0
  | k + 1, v =>
      Rank.rankIn ((univ.filter (fun w => F.depth w = F.depth v)).image
        (F.levelKey (F.rankAux k))) (F.levelKey (F.rankAux k) v)

/-- The rank of a vertex at its depth, computed from the deepest level up with one common ranking
per level (the ranks of records lem::forest). -/
def levelRank (F : RForest N) (v : Fin N) : ℕ := F.rankAux N v

/-- Isomorphism of marked rooted subtrees, possibly in different forests. -/
def SubtreeIso (F : RForest N) (v : Fin N) (F' : RForest N') (w : Fin N') : Prop :=
  ∃ e : F.desc v ≃ F'.desc w,
    (∀ x : F.desc v, (x : Fin N) = v ↔ (e x : Fin N') = w) ∧
    (∀ x : F.desc v, F'.mark (e x) = F.mark x) ∧
    ∀ x y : F.desc v, F.parent x = some (y : Fin N) ↔ F'.parent (e x) = some (e y : Fin N')

/-! ### Elementary facts -/

@[simp] theorem mem_children {F : RForest N} {v c : Fin N} :
    c ∈ F.children v ↔ F.parent c = some v := by
  simp [children]

@[simp] theorem mem_roots {F : RForest N} {v : Fin N} : v ∈ F.roots ↔ F.parent v = none := by
  simp [roots]

theorem anc_zero (F : RForest N) (v : Fin N) : F.anc v 0 = some v := rfl

theorem anc_succ (F : RForest N) (v : Fin N) (k : ℕ) :
    F.anc v (k + 1) = (F.anc v k).bind F.parent :=
  Function.iterate_succ_apply' _ _ _

/-! ### Relabelling -/

variable (σ : Equiv.Perm (Fin N)) (F : RForest N)

theorem parent_smul_apply (v : Fin N) : (σ • F).parent (σ v) = (F.parent v).map σ := by
  simp

theorem mark_smul_apply (v : Fin N) : (σ • F).mark (σ v) = F.mark v := by
  simp

theorem anc_smul (v : Fin N) (k : ℕ) : (σ • F).anc (σ v) k = (F.anc v k).map σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [anc_succ, anc_succ, ih]
    cases F.anc v k with
    | none => rfl
    | some w => simp

theorem acyclic_smul_iff : (σ • F).Acyclic ↔ F.Acyclic := by
  have key : ∀ v, (σ • F).anc v N = none ↔ F.anc (σ⁻¹ v) N = none := fun v => by
    have h := anc_smul σ F (σ⁻¹ v) N
    have e : σ (σ⁻¹ v) = v := by simp
    rw [e] at h
    rw [h]
    simp
  constructor
  · intro h v
    simpa using (key (σ v)).1 (h (σ v))
  · intro h v
    exact (key v).2 (h _)

theorem children_smul (v : Fin N) :
    (σ • F).children (σ v) = (F.children v).map σ.toEmbedding := by
  ext w
  simp only [mem_children, mem_map, Equiv.toEmbedding_apply, smul_parent,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, hxv⟩
    refine ⟨σ⁻¹ w, ?_, by simp⟩
    rw [hx, σ.injective hxv]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨v, by simpa using hx, rfl⟩

theorem roots_smul : (σ • F).roots = F.roots.map σ.toEmbedding := by
  ext w
  simp only [mem_roots, mem_map, Equiv.toEmbedding_apply, smul_parent, Option.map_eq_none_iff]
  constructor
  · intro h
    exact ⟨σ⁻¹ w, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

theorem depth_smul (v : Fin N) : (σ • F).depth (σ v) = F.depth v := by
  simp only [depth, anc_smul, Option.isSome_map]

theorem codeAux_smul : ∀ (k : ℕ) (v : Fin N), (σ • F).codeAux k (σ v) = F.codeAux k v
  | 0, _ => rfl
  | k + 1, v => by
    rw [codeAux, codeAux, children_smul, Finset.map_val, Multiset.map_map, mark_smul_apply]
    congr 1
    exact Multiset.map_congr rfl fun w _ => codeAux_smul k w

theorem code_smul (v : Fin N) : (σ • F).code (σ v) = F.code v :=
  codeAux_smul σ F N v

theorem levelKey_smul {r r' : Fin N → ℕ} (h : ∀ w, r' (σ w) = r w) (v : Fin N) :
    (σ • F).levelKey r' (σ v) = F.levelKey r v := by
  have hm : (Multiset.map r' ((σ • F).children (σ v)).val) = Multiset.map r (F.children v).val := by
    rw [children_smul, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => h w
  unfold levelKey
  rw [hm, mark_smul_apply, children_smul, card_map]

theorem level_smul (v : Fin N) :
    univ.filter (fun w => (σ • F).depth w = (σ • F).depth (σ v)) =
      (univ.filter fun w => F.depth w = F.depth v).map σ.toEmbedding := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply, depth_smul]
  constructor
  · intro h
    refine ⟨σ⁻¹ w, ?_, by simp⟩
    have e : σ (σ⁻¹ w) = w := by simp
    rw [← h, ← depth_smul σ F (σ⁻¹ w), e]
  · rintro ⟨x, hx, rfl⟩
    rw [depth_smul, hx]

theorem rankAux_smul : ∀ (k : ℕ) (v : Fin N), (σ • F).rankAux k (σ v) = F.rankAux k v
  | 0, _ => rfl
  | k + 1, v => by
    have hkey : ∀ w, (σ • F).levelKey ((σ • F).rankAux k) (σ w) = F.levelKey (F.rankAux k) w :=
      fun w => levelKey_smul σ F (fun x => rankAux_smul k x) w
    rw [rankAux, rankAux, hkey, level_smul, map_eq_image, image_image]
    congr 1
    exact image_congr fun w _ => hkey w

theorem levelRank_smul (v : Fin N) : (σ • F).levelRank (σ v) = F.levelRank v :=
  rankAux_smul σ F N v

/-! ### Level ranks are bounded by the level sizes -/

variable {σ F}

theorem rankAux_lt_card : ∀ (k : ℕ), 0 < k → ∀ v : Fin N,
    F.rankAux k v < #(univ.filter fun w => F.depth w = F.depth v)
  | 0, h, _ => absurd h (lt_irrefl 0)
  | k + 1, _, v => by
    rw [rankAux]
    exact (Rank.rankIn_lt_card (mem_image_of_mem _ (by simp))).trans_le card_image_le

/-- The alphabet of a level is bounded by the size of the level. -/
theorem levelRank_lt_card (v : Fin N) :
    F.levelRank v < #(univ.filter (fun w => F.depth w = F.depth v)) :=
  rankAux_lt_card N v.pos v

end RForest

end GraphLinear.Forest
