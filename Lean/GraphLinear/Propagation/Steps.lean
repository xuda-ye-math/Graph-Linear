import GraphLinear.Refine.Select
import GraphLinear.Residual.Record

/-!
# The propagation phase

propagation def::steps. The phase starts from the colouring `c` of the selection phase with every
vertex active and no permanent names. A step lists the new singletons of the active set (the
batch) in colour order, names them after all older names, keeps the vertices of the
nonsingleton cells active and gives each of them the local rank, among the kept vertices, of its
signature: its old colour, then the positions of its neighbours in the batch (records
lem::lists). After `b` steps the last new singletons are named, and the residual completion
(records prop::residual) receives the names and the current colours on the remaining set `S`.

The active sets are indexed with a shift: `Sset G c k` is the outline's `S_{k-1}`, so
`Sset G c 0 = V`, `Sset G c 1 = S_0` and `Sset G c (b + 1) = S_b = S`.

The phase runs exactly `b` steps. A step with an empty batch changes nothing (`step_fixed`): the
active set and the colours on it stay the same. So the early exit of the paper on an empty
batch gives the same names, the same set `S` and the same colours, and the check log of a
machine that runs all `b` steps is the record `propRecord`.
-/

namespace GraphLinear.Propagation

open Finset Scales GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

/-! ### The objects of a step -/

/-- The vertices of `S` whose colour occurs at least twice in `S` (the union of the nonsingleton
cells of `c` on `S`). -/
def nonsingletonsIn (S : Finset (Fin n)) (c : Fin n → ℕ) : Finset (Fin n) :=
  S.filter fun v => 2 ≤ #(S.filter fun w => c w = c v)

/-- The vertices of `A` listed by increasing colour, ties broken by the vertex index (ties never
occur for singletons, so the order of a batch of new singletons is the colour order). -/
def sortByColour (c : Fin n → ℕ) (A : Finset (Fin n)) : List (Fin n) :=
  ((A.image fun v => toLex (c v, v)).sort (· ≤ ·)).map fun x => (ofLex x).2

/-- The positions in the list `W` of the neighbours of `v` in `W`, in increasing order. -/
noncomputable def positionsIn (G : Graph n) (W : List (Fin n)) (v : Fin n) : List ℕ :=
  (List.range W.length).filter fun i => (W[i]?).any fun w => decide (G.Adj v w)

/-- The signature of an active vertex in a step: its colour, then the positions of its
neighbours in the batch `W`, compared by length and then lexicographically (records
lem::lists). -/
noncomputable def stepSig (G : Graph n) (c : Fin n → ℕ) (W : List (Fin n)) (v : Fin n) :
    ℕ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (c v, Lists.shortlexKey (positionsIn G W v))

/-- A state of the propagation phase: the permanent names in their order, the active set and
the current colours (meaningful on the active set). -/
structure State (n : ℕ) where
  /-- The permanently named vertices, oldest first. -/
  names : List (Fin n)
  /-- The active vertices. -/
  active : Finset (Fin n)
  /-- The current colours. -/
  col : Fin n → ℕ

/-- The active vertices that stay active: those in nonsingleton cells. -/
def State.kept (s : State n) : Finset (Fin n) := nonsingletonsIn s.active s.col

/-- The batch of new singletons in colour order. -/
def State.batch (s : State n) : List (Fin n) := sortByColour s.col (s.active \ s.kept)

/-- def::steps, one step: name the new singletons after all older names, keep the vertices of
the nonsingleton cells, and give them the local rank of their signature (old colour, positions
of the neighbours in the batch) among the kept vertices. -/
noncomputable def step (G : Graph n) (s : State n) : State n where
  names := s.names ++ s.batch
  active := s.kept
  col := fun v => Rank.rankIn (s.kept.image (stepSig G s.col s.batch)) (stepSig G s.col s.batch v)

/-- def::steps, the final naming: name the last new singletons, keep the colours. -/
def finish (s : State n) : State n := ⟨s.names ++ s.batch, s.kept, s.col⟩

/-- The start: no names, every vertex active, the colouring of the selection phase. -/
def init (c : Fin n → ℕ) : State n := ⟨[], univ, c⟩

/-- The state after `k` steps. -/
noncomputable def stateAt (G : Graph n) (c : Fin n → ℕ) (k : ℕ) : State n := (step G)^[k] (init c)

/-- The active set of the state `k`: the outline's `S_{k-1}` (`Sset G c 0 = V`,
`Sset G c 1 = S_0`). -/
noncomputable def Sset (G : Graph n) (c : Fin n → ℕ) (k : ℕ) : Finset (Fin n) :=
  (stateAt G c k).active

/-- The colouring of the state `k`, meaningful on `Sset G c k`. -/
noncomputable def colAt (G : Graph n) (c : Fin n → ℕ) (k : ℕ) : Fin n → ℕ := (stateAt G c k).col

/-- The batch of step `k`: `A_k = S_{k-1} \ S_k`. -/
noncomputable def batchSet (G : Graph n) (c : Fin n → ℕ) (k : ℕ) : Finset (Fin n) :=
  Sset G c k \ Sset G c (k + 1)

/-- def::steps: the state after the `b` steps and the final naming. -/
noncomputable def final (G : Graph n) (c : Fin n → ℕ) : State n := finish (stateAt G c (b n))

/-- The set `S = S_b` handed to the residual completion. -/
noncomputable def finalSet (G : Graph n) (c : Fin n → ℕ) : Finset (Fin n) := (final G c).active

/-- The input of the residual completion (records prop::residual): the permanent names and the
current colours on `S`. -/
noncomputable def residualInput (G : Graph n) (c : Fin n → ℕ) : Residual.Input n :=
  ⟨(final G c).names, (final G c).col⟩

/-- lem::active: the active sum `∑_{i=0}^{b-1} |S_{i-1}|`. -/
noncomputable def activeSum (G : Graph n) (c : Fin n → ℕ) : ℕ := ∑ k ∈ range (b n), #(Sset G c k)

/-- lem::active: the counted work of step `i < b`: `1 + |S_{i-1}| + ∑_{x ∈ A_i} deg x`. The size
check of the step (`O(|S_i|)`) and the final naming (`O(|S_b|)`) are not included; both are
covered by `activeSum + n`. -/
noncomputable def stepWork (G : Graph n) (c : Fin n → ℕ) (i : ℕ) : ℕ :=
  1 + #(Sset G c i) + ∑ x ∈ batchSet G c i, deg G x

/-- The cost `∑_T f(|T|)` of the local calls of the completion, `T` ranging over the components
of `G[S]`. In the time bound `f` is the cost of a whole local call: the compression, the
relation gadget of the local canonization and the call of the canonizer on it, not the running
time of the canonizer alone. -/
noncomputable def componentCostOf (f : ℕ → ℕ) (G : Graph n) (c : Fin n → ℕ) : ℕ :=
  Residual.componentCost f G (residualInput G c)

/-- The ordered cell sizes of `c` on `S`: the sizes of the classes of `c` inside `S`, in
increasing order of colour. -/
def cellSizesOn (S : Finset (Fin n)) (c : Fin n → ℕ) : List ℕ :=
  ((S.image c).sort (· ≤ ·)).map fun k => #(S.filter fun v => c v = k)

/-- lem::active: the record compared with a second graph: the ordered cell sizes after the
selection phase (`k = 0`) and after each step `k = 1, …, b`. Entry `k` is computed at the start
of step `k`. Entry `0` is the list of cell sizes of the selection record (`cellSizesOn_univ`). -/
noncomputable def propRecord (G : Graph n) (c : Fin n → ℕ) : List (List ℕ) :=
  (List.range (b n + 1)).map fun k => cellSizesOn (Sset G c k) (colAt G c k)

/-- The colouring handed to the propagation phase: the selection colouring, or the constant
colouring when the selection fails (the residual input is then unused). -/
noncomputable def colOrZero (G : Graph n) : Fin n → ℕ := (selection G).getD fun _ => 0

/-- The residual input of the second procedure as a total function of the graph. -/
noncomputable def propInput (G : Graph n) : Residual.Input n := residualInput G (colOrZero G)

/-! ### Basic facts on the states -/

theorem stateAt_zero (G : Graph n) (c : Fin n → ℕ) : stateAt G c 0 = init c := rfl

theorem stateAt_succ (G : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    stateAt G c (k + 1) = step G (stateAt G c k) :=
  Function.iterate_succ_apply' _ _ _

theorem Sset_zero (G : Graph n) (c : Fin n → ℕ) : Sset G c 0 = univ := rfl

theorem colAt_zero (G : Graph n) (c : Fin n → ℕ) : colAt G c 0 = c := rfl

/-- The active set of the next state is the set of kept vertices. -/
theorem Sset_succ (G : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    Sset G c (k + 1) = nonsingletonsIn (Sset G c k) (colAt G c k) := by
  rw [Sset, stateAt_succ]
  rfl

/-- The colours of the next state are the local ranks of the signatures of the step. -/
theorem colAt_succ (G : Graph n) (c : Fin n → ℕ) (k : ℕ) (v : Fin n) :
    colAt G c (k + 1) v = Rank.rankIn ((stateAt G c k).kept.image
      (stepSig G (stateAt G c k).col (stateAt G c k).batch))
      (stepSig G (stateAt G c k).col (stateAt G c k).batch v) := by
  rw [colAt, stateAt_succ]
  rfl

/-- The active sets decrease. -/
theorem Sset_succ_subset (G : Graph n) (c : Fin n → ℕ) (k : ℕ) :
    Sset G c (k + 1) ⊆ Sset G c k := by
  rw [Sset_succ]
  exact filter_subset _ _

theorem Sset_antitone (G : Graph n) (c : Fin n → ℕ) : Antitone (Sset G c) :=
  antitone_nat_of_succ_le (Sset_succ_subset G c)

/-- `S_0` is the set of vertices in nonsingleton cells of the selection colouring. -/
theorem Sset_one (G : Graph n) (c : Fin n → ℕ) : Sset G c 1 = nonsingletons c := by
  rw [Sset_succ]
  rfl

/-- `S = S_b`. -/
theorem finalSet_eq (G : Graph n) (c : Fin n → ℕ) : finalSet G c = Sset G c (b n + 1) := by
  rw [finalSet, final, Sset, stateAt_succ]
  rfl

/-- On success of the selection, `|S_0| ≤ δ n`, and hence `|S_{k-1}| ≤ δ n` for `k ≥ 1`. -/
theorem card_Sset_le {G : Graph n} {c : Fin n → ℕ} (hc : selection G = some c) {k : ℕ}
    (hk : 1 ≤ k) : 10 ^ 10 * #(Sset G c k) ≤ n := by
  have h1 := selection_nonsingletons hc
  rw [← Sset_one G c] at h1
  exact le_trans (Nat.mul_le_mul_left _ (card_le_card (Sset_antitone G c hk))) h1

/-- A vertex lies in the list of a set sorted by colour iff it lies in the set. -/
theorem mem_sortByColour {c : Fin n → ℕ} {A : Finset (Fin n)} {v : Fin n} :
    v ∈ sortByColour c A ↔ v ∈ A := by
  simp only [sortByColour, List.mem_map, mem_sort, mem_image]
  constructor
  · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    simpa using hw
  · intro hv
    exact ⟨toLex (c v, v), ⟨v, hv, rfl⟩, rfl⟩

/-- A list of vertices sorted by colour is duplicate-free. -/
theorem sortByColour_nodup (c : Fin n → ℕ) (A : Finset (Fin n)) : (sortByColour c A).Nodup := by
  unfold sortByColour
  refine (sort_nodup _ _).map_on fun x hx y hy hxy => ?_
  rw [mem_sort, mem_image] at hx hy
  obtain ⟨v, -, rfl⟩ := hx
  obtain ⟨w, -, rfl⟩ := hy
  simp only [ofLex_toLex] at hxy
  rw [hxy]

/-- A list of vertices sorted by colour is ordered by colour. -/
theorem pairwise_sortByColour (c : Fin n → ℕ) (A : Finset (Fin n)) :
    (sortByColour c A).Pairwise fun x y => c x ≤ c y := by
  unfold sortByColour
  rw [List.pairwise_map]
  refine (pairwise_sort _ _).imp_of_mem fun {x y} hx hy hxy => ?_
  rw [mem_sort, mem_image] at hx hy
  obtain ⟨v, -, rfl⟩ := hx
  obtain ⟨w, -, rfl⟩ := hy
  exact Prod.Lex.monotone_fst_ofLex hxy

/-- The positions of the neighbours in a batch determine the adjacency to the batch. -/
theorem positionsIn_eq_iff (G : Graph n) (W : List (Fin n)) (v w : Fin n) :
    positionsIn G W v = positionsIn G W w ↔ ∀ x ∈ W, (G.Adj v x ↔ G.Adj w x) :=
  Residual.namedPositions_eq_iff G ⟨W, fun _ => 0⟩ v w

/-- The positions in a batch are strictly increasing. -/
theorem pairwise_positionsIn (G : Graph n) (W : List (Fin n)) (v : Fin n) :
    (positionsIn G W v).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- The positions in a batch are below its length. -/
theorem lt_of_mem_positionsIn {G : Graph n} {W : List (Fin n)} {v : Fin n} {i : ℕ}
    (hi : i ∈ positionsIn G W v) : i < W.length :=
  List.mem_range.1 (List.mem_filter.1 hi).1

/-! ### The names -/

/-- One naming keeps the names duplicate-free and equal to the inactive vertices. -/
theorem naming_inv (s : State n) (h1 : s.names.Nodup) (h2 : s.names.toFinset = univ \ s.active) :
    (s.names ++ s.batch).Nodup ∧ (s.names ++ s.batch).toFinset = univ \ s.kept := by
  have hkept : s.kept ⊆ s.active := filter_subset _ _
  have hv1 : ∀ v, v ∈ s.names ↔ v ∉ s.active := fun v => by
    rw [← List.mem_toFinset, h2]; simp
  refine ⟨List.Nodup.append h1 (sortByColour_nodup _ _) ?_, ?_⟩
  · intro a ha hb
    rw [hv1] at ha
    rw [State.batch, mem_sortByColour, mem_sdiff] at hb
    exact ha hb.1
  · ext v
    simp only [List.toFinset_append, mem_union, List.mem_toFinset, hv1, State.batch,
      mem_sortByColour, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact fun hk => h (hkept hk)
      · exact h
    · intro h
      by_cases ha : v ∈ s.active
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl ha

/-- Along the steps the names are duplicate-free and are exactly the inactive vertices. -/
theorem stateAt_names (G : Graph n) (c : Fin n → ℕ) : ∀ k,
    (stateAt G c k).names.Nodup ∧ (stateAt G c k).names.toFinset = univ \ Sset G c k
  | 0 => by simp [stateAt_zero, init, Sset_zero]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stateAt_names G c k
    have h := naming_inv (stateAt G c k) h1 h2
    rw [stateAt_succ, Sset, stateAt_succ]
    exact h

/-- The names of the final state are distinct. -/
theorem names_nodup (G : Graph n) (c : Fin n → ℕ) : (final G c).names.Nodup :=
  (naming_inv _ (stateAt_names G c (b n)).1 (stateAt_names G c (b n)).2).1

/-- The names of the final state are exactly the vertices outside `S`. -/
theorem names_toFinset (G : Graph n) (c : Fin n → ℕ) :
    (final G c).names.toFinset = univ \ finalSet G c :=
  (naming_inv _ (stateAt_names G c (b n)).1 (stateAt_names G c (b n)).2).2

/-- The completion acts on `S`: its remaining vertices are those of `S`. -/
theorem rest_residualInput (G : Graph n) (c : Fin n → ℕ) :
    Residual.rest (residualInput G c) = finalSet G c := by
  ext v
  rw [Residual.mem_rest_iff]
  show v ∉ (final G c).names ↔ v ∈ finalSet G c
  rw [← List.mem_toFinset, names_toFinset, mem_sdiff]
  simp

/-! ### A step with an empty batch -/

/-- The rank of a rank is the rank (ranks are dense). -/
theorem rankIn_rankIn {β : Type*} [LinearOrder β] [DecidableEq β] (s : Finset β) (a : β) :
    Rank.rankIn (s.image (Rank.rankIn s)) (Rank.rankIn s a) = Rank.rankIn s a := by
  have key : (s.image (Rank.rankIn s)).filter (· < Rank.rankIn s a) =
      (s.filter (· < a)).image (Rank.rankIn s) := by
    rw [filter_image]
    congr 1
    exact filter_congr fun y hy => Rank.rankIn_lt_rankIn_iff hy
  show #((s.image (Rank.rankIn s)).filter (· < Rank.rankIn s a)) = #(s.filter (· < a))
  rw [key, card_image_of_injOn]
  intro y hy z hz h
  exact (Rank.rankIn_inj (mem_filter.1 hy).1 (mem_filter.1 hz).1).1 h

/-- Ranks are unchanged by a strictly monotone change of the values. -/
theorem rankIn_strictMono {β γ : Type*} [LinearOrder β] [LinearOrder γ] [DecidableEq β]
    [DecidableEq γ] (K : Finset (Fin n)) (x : Fin n → β) {f : β → γ} (hf : StrictMono f)
    (v : Fin n) :
    Rank.rankIn (K.image fun w => f (x w)) (f (x v)) = Rank.rankIn (K.image x) (x v) := by
  have h : K.image (fun w => f (x w)) = (K.image x).image f := by rw [image_image]; rfl
  rw [h]
  show #(((K.image x).image f).filter (· < f (x v))) = #((K.image x).filter (· < x v))
  rw [filter_image, card_image_of_injective _ hf.injective]
  congr 1
  exact filter_congr fun y _ => hf.lt_iff_lt

/-- After the first step, a step with an empty batch changes neither the active set nor the
colours on it (the early exit of the paper). -/
theorem step_fixed (G : Graph n) (c : Fin n → ℕ) (k : ℕ)
    (h : nonsingletonsIn (Sset G c (k + 1)) (colAt G c (k + 1)) = Sset G c (k + 1)) :
    Sset G c (k + 2) = Sset G c (k + 1) ∧
      ∀ v ∈ Sset G c (k + 1), colAt G c (k + 2) v = colAt G c (k + 1) v := by
  refine ⟨by rw [Sset_succ, h], fun v hv => ?_⟩
  set s := stateAt G c (k + 1) with hs
  set s0 := stateAt G c k with hs0
  have hkept : s.kept = s.active := h
  have hbatch : s.batch = [] := by
    rw [State.batch, hkept, sdiff_self]
    simp [sortByColour]
  have hact : s.active = s0.kept := by rw [hs, stateAt_succ]; rfl
  have hcol1 : ∀ w, s.col w = Rank.rankIn (s0.kept.image (stepSig G s0.col s0.batch))
      (stepSig G s0.col s0.batch w) := by
    intro w; rw [hs, stateAt_succ]; rfl
  have hcol2 : colAt G c (k + 2) v = Rank.rankIn (s.kept.image (stepSig G s.col s.batch))
      (stepSig G s.col s.batch v) := by
    rw [colAt, show k + 2 = (k + 1) + 1 from rfl, stateAt_succ]; rfl
  have hsig : ∀ w, stepSig G s.col s.batch w =
      toLex (s.col w, Lists.shortlexKey ([] : List ℕ)) := by
    intro w
    simp [stepSig, hbatch, positionsIn]
  have hmono : StrictMono fun m : ℕ => toLex (m, Lists.shortlexKey ([] : List ℕ)) := by
    intro a b hab
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hab)
  have himg0 : s.kept.image (stepSig G s.col s.batch) =
      s.kept.image (fun w => toLex (s.col w, Lists.shortlexKey ([] : List ℕ))) :=
    image_congr fun w _ => hsig w
  rw [hcol2, himg0, hsig v]
  refine (rankIn_strictMono s.kept s.col hmono v).trans ?_
  have himg : s.kept.image s.col =
      (s0.kept.image (stepSig G s0.col s0.batch)).image
        (Rank.rankIn (s0.kept.image (stepSig G s0.col s0.batch))) := by
    rw [hkept, hact, image_image]
    exact image_congr fun w _ => hcol1 w
  rw [himg, hcol1 v]
  show _ = colAt G c (k + 1) v
  rw [colAt, ← hs, hcol1 v]
  exact rankIn_rankIn _ _

end GraphLinear.Propagation
