import GraphLinear.KernelMachine.FreeRounds
import GraphLinear.KernelMachine.FreeTreeRounds

/-!
# The block of the free trees: the parents from the rounds root the free trees at their centres

The link `fForest_eq` of the block of the free trees (`kernel prop::completion` step 4,
`records lem::forest`): on the rows of a graph `G`, the forest `fForest` of the parents computed
from the rounds of leaf removal (`fPar`, the last neighbour of a larger round, marks `1`) is the
rooted forest of the forest of the free trees, every free tree rooted at its centres.

The graph `freeGraph G` of the free trees is a forest, since it is a subgraph of the exterior of
the core (`freeGraph_isAcyclic`). The survivors of the rounds follow the rule of leaf removal on
it (`FreeForest.isRule`), so the parent of a vertex towards the centres is its neighbour of a
strictly larger round (`FreeTree.adj_lt_iff_parent`), which is the only neighbour that the fold
of `freePar` records.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines

namespace FreeForest

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- The graph of the free trees is a forest. -/
theorem freeGraph_isAcyclic : (freeGraph G).IsAcyclic := by
  have hle : freeGraph G ≤ extGraph G := fun _ _ h =>
    ⟨h.1, h.2.1, (isFreeVertex_of_adj h.2 h.1).1⟩
  exact (extGraph_isAcyclic (G := G)).anti hle

/-- The length of the entries of a row with a property is the number of such neighbours. -/
theorem length_filter_rows (hR : Peel.IsRowsOf G R) (v : Fin n) (p : ℕ → Bool) :
    ((R v).filter p).length = #(univ.filter fun u : Fin n => G.Adj v u ∧ p u = true) := by
  have hnd := (hR v).1.filter p
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [mem_map, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    (hR v).2, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨⟨hu, hadj⟩, hp⟩
    exact ⟨⟨u, hu⟩, ⟨hadj, hp⟩, rfl⟩
  · rintro ⟨y, ⟨hadj, hp⟩, rfl⟩
    exact ⟨⟨y.2, hadj⟩, hp⟩

/-- The survivors of `j` rounds, as vertices of `G`. -/
def survivors (n : ℕ) (R : ℕ → List ℕ) (kd : ℕ → ℕ) (j : ℕ) : Finset (Fin n) :=
  univ.filter fun v => freeAlive R kd j v.val = true

theorem mem_survivors {kd : ℕ → ℕ} {j : ℕ} {v : Fin n} :
    v ∈ survivors n R kd j ↔ freeAlive R kd j v.val = true := by
  simp [survivors]

theorem kd_eq_one_iff {v : Fin n} : ext0 (kind G) v.val = 1 ↔ IsFreeVertex G v :=
  ext0_kind_eq_one_iff v.2

/-- The survivors follow the rule of leaf removal on the graph of the free trees. -/
theorem isRule [DecidableRel (freeGraph G).Adj] (hR : Peel.IsRowsOf G R) :
    FreeTree.IsRule (freeGraph G) (survivors n R (ext0 (kind G))) := by
  intro j v
  rw [mem_survivors, mem_survivors, FreeRounds.alive_succ_iff]
  refine and_congr_right fun hv => ?_
  have hfree : IsFreeVertex G v := kd_eq_one_iff.1 (FreeRounds.kd_of_alive hv)
  rw [length_filter_rows hR]
  have e : (univ.filter fun u : Fin n => G.Adj v u ∧ freeAlive R (ext0 (kind G)) j u = true) =
      (survivors n R (ext0 (kind G)) j).filter ((freeGraph G).Adj v) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_survivors]
    exact ⟨fun h => ⟨h.2, h.1, hfree⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [e]

/-- The value of a fold that records the last element with a property is nonzero once an
element has the property. -/
theorem foldl_ne_zero {P : ℕ → Prop} [DecidablePred P] :
    ∀ (L : List ℕ) (p : ℕ), (p ≠ 0 ∨ ∃ u ∈ L, P u) →
      L.foldl (fun q u => if P u then u + 1 else q) p ≠ 0
  | [], p, h => by
    rcases h with h | ⟨u, hu, -⟩
    · exact h
    · simp at hu
  | x :: L, p, h => by
    rw [List.foldl_cons]
    refine foldl_ne_zero L _ ?_
    by_cases hx : P x
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      rcases h with h | ⟨u, hu, hPu⟩
      · exact Or.inl h
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd hPu hx
        · exact Or.inr ⟨u, hu, hPu⟩

end FreeForest

open FreeForest

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- **The parents from the rounds root the free trees at their centres**: the forest of the
parents computed from the rounds of leaf removal is the rooted forest of the forest of the free
trees. -/
theorem fForest_eq (hR : Peel.IsRowsOf G R) :
    fForest n R (ext0 (kind G)) = Forest.rootedForest (freeMG G) := by
  classical
  set kd := ext0 (kind G) with hkd
  set ρ : Fin n → ℕ := fun v => freeRnd n R kd v.val with hρd
  have hG := freeGraph_isAcyclic (G := G)
  have hX0 : ∀ v w : Fin n, (freeGraph G).Adj v w → v ∈ survivors n R kd 0 := fun v w h =>
    mem_survivors.2 (FreeRounds.alive_zero.2 (kd_eq_one_iff.2 h.2))
  have hρ : ∀ v, v ∈ survivors n R kd 0 → v ∉ survivors n R kd n → ∀ j,
      v ∈ survivors n R kd j ↔ j ≤ ρ v := fun v h0 hN j => by
    rw [mem_survivors]
    exact FreeRounds.alive_iff_le (by simpa [mem_survivors] using hN)
      (FreeRounds.alive_zero.1 (mem_survivors.1 h0)) j
  have key := FreeTree.adj_lt_iff_parent hG hX0 (isRule hR) ρ hρ (fun _ => 0)
  -- neighbours of a larger round lie in the row and are adjacent in the graph of the free trees
  have hrow : ∀ (v : Fin n) (u : ℕ), u ∈ R v → freeRnd n R kd v < freeRnd n R kd u →
      ∃ hu : u < n, (freeGraph G).Adj v ⟨u, hu⟩ := by
    intro v u hu hlt
    obtain ⟨hun, hadj⟩ := ((hR v).2 u).1 hu
    refine ⟨hun, hadj, ?_⟩
    by_contra hv
    have hu' : ¬ IsFreeVertex G ⟨u, hun⟩ := fun hf => hv (isFreeVertex_of_adj hf hadj.symm)
    have : freeRnd n R kd u = 0 :=
      FreeRounds.rnd_of_not_free fun h => hu' ((kd_eq_one_iff (G := G) (v := ⟨u, hun⟩)).1 h)
    omega
  have hpar : ∀ (v w : Fin n), fPar n R kd v = w.val + 1 ↔
      (Forest.rootedForest (freeMG G)).parent v = some w := by
    intro v w
    show _ ↔ (Forest.rootAt (freeGraph G) (fun _ => 0)
      (Forest.forestCentre (freeGraph G))).parent v = some w
    rw [← key]
    have huniq : ∀ u ∈ R v, freeRnd n R kd v < freeRnd n R kd u →
        ∀ hu : u < n, (Forest.rootAt (freeGraph G) (fun _ => 0)
          (Forest.forestCentre (freeGraph G))).parent v = some ⟨u, hu⟩ := fun u hu hlt hun =>
      (key v ⟨u, hun⟩).1 ⟨(hrow v u hu hlt).2, hlt⟩
    unfold fPar freePar
    constructor
    · intro h
      rcases FreeData.foldl_last (R := R v) (P := fun u => freeRnd n R kd v < freeRnd n R kd u) 0
        with h0 | ⟨u, hu, hPu, he⟩
      · omega
      · obtain ⟨hun, hadj⟩ := hrow v u hu hPu
        have : u = w.val := by omega
        subst this
        exact ⟨hadj, hPu⟩
    · rintro ⟨hadj, hlt⟩
      have hwR : w.val ∈ R v := ((hR v).2 w.val).2 ⟨w.2, hadj.1⟩
      have hne := foldl_ne_zero (P := fun u => freeRnd n R kd v < freeRnd n R kd u) (R v) 0
        (Or.inr ⟨w.val, hwR, hlt⟩)
      rcases FreeData.foldl_last (R := R v) (P := fun u => freeRnd n R kd v < freeRnd n R kd u) 0
        with h0 | ⟨u, hu, hPu, he⟩
      · exact absurd h0 hne
      · rw [he]
        have e1 := huniq u hu hPu (hrow v u hu hPu).1
        have e2 := (key v w).1 ⟨hadj, hlt⟩
        rw [e1] at e2
        have := congrArg Fin.val (Option.some_injective _ e2)
        simp only at this
        omega
  refine Forest.RForest.ext (funext fun v => Option.ext fun w => ?_) (funext fun v => rfl)
  rw [← hpar v w]
  simp only [fForest, forestOf]
  constructor
  · intro h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      have := congrArg Fin.val h
      simp only at this
      omega
  · intro h
    have hc : 0 < fPar n R kd v ∧ fPar n R kd v - 1 < n := by omega
    simp only [hc, and_self, ↓reduceDIte, Option.some.injEq]
    ext
    simp only
    omega

end GraphLinear.KernelMachine
