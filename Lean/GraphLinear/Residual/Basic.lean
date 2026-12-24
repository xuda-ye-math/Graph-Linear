import GraphLinear.Canon.Action
import GraphLinear.Canon.Rank
import GraphLinear.Lists.Shortlex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Named vertices, signatures and components

The input of records prop::residual: an ordered list of named vertices (the vertex `names[i]`
receives the label `i`) and colours, meaningful on the remaining vertices. The signature of a
remaining vertex is its colour followed by the positions of its named neighbours (in the order
of records lem::lists), and its global colour is the dense rank of its signature among the
remaining vertices. The components are those of the graph induced on the remaining vertices;
their order histogram and the cost `∑_T f(|T|)` of the local calls are isomorphism invariants.
Colours and ranks are `0`-based.
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ}

/-- The input of the completion: the named vertices in their order, and colours (meaningful on
the remaining vertices). -/
@[ext] structure Input (n : ℕ) where
  /-- The named vertices; the vertex `names[i]` receives the label `i`. -/
  names : List (Fin n)
  /-- The colours of the remaining vertices. -/
  col : Fin n → ℕ

instance : MulAction (Equiv.Perm (Fin n)) (Input n) where
  smul σ I := ⟨I.names.map σ, fun v => I.col (σ⁻¹ v)⟩
  one_smul I := by
    refine Input.ext ?_ rfl
    show I.names.map (1 : Equiv.Perm (Fin n)) = I.names
    simp
  mul_smul σ τ I := by
    refine Input.ext ?_ rfl
    show I.names.map (σ * τ) = (I.names.map τ).map σ
    simp [List.map_map, Function.comp_def]

@[simp] theorem smul_names (σ : Equiv.Perm (Fin n)) (I : Input n) :
    (σ • I).names = I.names.map σ := rfl

@[simp] theorem smul_col (σ : Equiv.Perm (Fin n)) (I : Input n) (v : Fin n) :
    (σ • I).col v = I.col (σ⁻¹ v) := rfl

/-- The remaining vertices `S`. -/
def rest (I : Input n) : Finset (Fin n) := univ.filter (fun v => v ∉ I.names)

/-- The colours of the remaining vertices lie in `{0, …, n - 1}` (needed only by the counting
sorts). -/
def ColoursIn (I : Input n) : Prop := ∀ v ∈ rest I, I.col v < n

/-- The positions in the name list of the named neighbours of `v`, increasing. -/
def namedPositions (G : Graph n) [DecidableRel G.Adj] (I : Input n) (v : Fin n) : List ℕ :=
  (List.range I.names.length).filter (fun i => (I.names[i]?).any (fun w => decide (G.Adj v w)))

/-- The signature of a remaining vertex: its colour, then the list of positions of its named
neighbours in the order of records lem::lists. -/
def sig (G : Graph n) [DecidableRel G.Adj] (I : Input n) (v : Fin n) : ℕ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (I.col v, Lists.shortlexKey (namedPositions G I v))

/-- The global colour of a remaining vertex: the dense rank of its signature. -/
def sigRank (G : Graph n) [DecidableRel G.Adj] (I : Input n) (v : Fin n) : ℕ :=
  Rank.rankIn ((rest I).image (sig G I)) (sig G I v)

/-- The graph induced on the remaining vertices (named vertices isolated). -/
def restGraph (G : Graph n) (I : Input n) : Graph n :=
  SimpleGraph.fromRel (fun a b => G.Adj a b ∧ a ∉ I.names ∧ b ∉ I.names)

open Classical in
/-- The component of a remaining vertex in the graph induced on the remaining vertices. -/
noncomputable def compOf (G : Graph n) (I : Input n) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => (restGraph G I).Reachable v w)

/-- The components of the graph induced on the remaining vertices. -/
noncomputable def components (G : Graph n) (I : Input n) : Finset (Finset (Fin n)) :=
  (rest I).image (compOf G I)

/-- The component order histogram, checked on the second input before any local call. -/
noncomputable def histogram (G : Graph n) (I : Input n) : Multiset ℕ :=
  (components G I).val.map Finset.card

/-- The cost of the local calls: `∑_T f(|T|)`. -/
noncomputable def componentCost (f : ℕ → ℕ) (G : Graph n) (I : Input n) : ℕ :=
  ∑ T ∈ components G I, f #T

/-! ### Equal global colours -/

theorem namedPositions_eq_iff (G : Graph n) [DecidableRel G.Adj] (I : Input n) (v w : Fin n) :
    namedPositions G I v = namedPositions G I w ↔ ∀ x ∈ I.names, (G.Adj v x ↔ G.Adj w x) := by
  have key : ∀ u i, i ∈ namedPositions G I u ↔ ∃ h : i < I.names.length, G.Adj u I.names[i] := by
    intro u i
    simp only [namedPositions, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, by simpa [List.getElem?_eq_getElem hi] using h⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, by simpa [List.getElem?_eq_getElem hi] using h⟩
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hv := key v i
    have hw := key w i
    rw [h] at hv
    constructor
    · intro hvx
      exact (hw.1 (hv.2 ⟨hi, hvx⟩)).2
    · intro hwx
      exact (hv.1 (hw.2 ⟨hi, hwx⟩)).2
  · intro h
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [List.getElem?_eq_getElem hi, Option.any_some]
    exact decide_eq_decide.2 (h _ (List.getElem_mem hi))

/-- Equal global colours on remaining vertices: equal colours and equal named neighbourhoods. -/
theorem sigRank_eq_iff (G : Graph n) [DecidableRel G.Adj] (I : Input n) {v w : Fin n}
    (hv : v ∈ rest I) (hw : w ∈ rest I) : sigRank G I v = sigRank G I w ↔
      I.col v = I.col w ∧ ∀ x ∈ I.names, (G.Adj v x ↔ G.Adj w x) := by
  rw [sigRank, sigRank, Rank.rankIn_inj (mem_image_of_mem _ hv) (mem_image_of_mem _ hw), sig, sig,
    toLex_inj, Prod.mk.injEq, Lists.shortlexKey_injective.eq_iff, namedPositions_eq_iff]

/-! ### Relabelling -/

variable (σ : Equiv.Perm (Fin n))

theorem rest_smul (I : Input n) : rest (σ • I) = (rest I).map σ.toEmbedding := by
  ext v
  simp only [rest, mem_filter, mem_univ, true_and, smul_names, List.mem_map, not_exists,
    not_and, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨σ⁻¹ v, fun hv => h _ hv (by simp), by simp⟩
  · rintro ⟨w, hw, rfl⟩ x hx hxw
    rw [σ.injective hxw] at hx
    exact hw hx

theorem mem_rest_smul_iff (I : Input n) (v : Fin n) : σ v ∈ rest (σ • I) ↔ v ∈ rest I := by
  rw [rest_smul, mem_map_equiv]
  simp

theorem namedPositions_smul (G : Graph n) [DecidableRel G.Adj] [DecidableRel (σ • G).Adj]
    (I : Input n) (v : Fin n) : namedPositions (σ • G) (σ • I) (σ v) = namedPositions G I v := by
  unfold namedPositions
  rw [smul_names, List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases I.names[i]? with
  | none => rfl
  | some w => simp

theorem sig_smul (G : Graph n) [DecidableRel G.Adj] [DecidableRel (σ • G).Adj] (I : Input n)
    (v : Fin n) : sig (σ • G) (σ • I) (σ v) = sig G I v := by
  rw [sig, sig, namedPositions_smul, smul_col]
  simp

theorem sigRank_smul (G : Graph n) [DecidableRel G.Adj] [DecidableRel (σ • G).Adj]
    (I : Input n) (v : Fin n) : sigRank (σ • G) (σ • I) (σ v) = sigRank G I v := by
  have himage : (rest (σ • I)).image (sig (σ • G) (σ • I)) = (rest I).image (sig G I) := by
    rw [rest_smul, map_eq_image, image_image]
    exact image_congr fun w _ => sig_smul σ G I w
  rw [sigRank, sigRank, himage, sig_smul]

theorem restGraph_smul (G : Graph n) (I : Input n) :
    restGraph (σ • G) (σ • I) = σ • restGraph G I := by
  ext a b
  simp only [restGraph, SimpleGraph.fromRel_adj, smul_adj, smul_names, List.mem_map]
  have h : ∀ x, (∃ y ∈ I.names, σ y = x) ↔ σ⁻¹ x ∈ I.names := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy, fun hx => ⟨σ⁻¹ x, hx, by simp⟩⟩
  simp only [h, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem compOf_smul (G : Graph n) (I : Input n) (v : Fin n) :
    compOf (σ • G) (σ • I) (σ v) = (compOf G I v).map σ.toEmbedding := by
  ext w
  have hr : ∀ x, (σ • restGraph G I).Reachable (σ v) (σ x) ↔ (restGraph G I).Reachable v x :=
    fun x => (smulIso σ (restGraph G I)).reachable_iff
  simp only [compOf, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply,
    restGraph_smul]
  constructor
  · intro h
    refine ⟨σ⁻¹ w, ?_, by simp⟩
    rw [← hr]
    simpa using h
  · rintro ⟨x, hx, rfl⟩
    exact (hr x).2 hx

theorem components_smul (G : Graph n) (I : Input n) :
    components (σ • G) (σ • I) = (components G I).map
      ⟨fun T => T.map σ.toEmbedding, fun _ _ h => Finset.map_injective _ h⟩ := by
  rw [components, components, rest_smul, map_eq_image, image_image, map_eq_image, image_image]
  exact image_congr fun v _ => compOf_smul σ G I v

theorem histogram_smul (G : Graph n) (I : Input n) :
    histogram (σ • G) (σ • I) = histogram G I := by
  rw [histogram, histogram, components_smul, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun T _ => card_map _

theorem componentCost_smul (f : ℕ → ℕ) (G : Graph n) (I : Input n) :
    componentCost f (σ • G) (σ • I) = componentCost f G I := by
  rw [componentCost, componentCost, components_smul, sum_map]
  exact sum_congr rfl fun T _ => congrArg f (card_map _)

end GraphLinear.Residual
