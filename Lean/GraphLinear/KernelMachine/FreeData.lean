import GraphLinear.Kernel.Parts
import GraphLinear.KernelMachine.CycTrav
import GraphLinear.Routines.PeelSpec

/-!
# The block of the free trees: the functional layer

The tables that the machine computes for the block of the free trees (`kernel prop::completion`
step 4, `records lem::forest`), as functions of the rows `R` of the graph and of the table `kd`
of the kinds of the vertices (kind `1`: free vertex):

* `freeCount`: the number of free vertices;
* `freeAlive`, `freeRnd`: simultaneous leaf removal on the free vertices without a stopping rule
  (`freeAlive j v`: `v` survives `j` rounds; a vertex survives a round when it has at least two
  surviving neighbours) and the round of removal of every vertex;
* `freePar`: the parents towards the centres, `u + 1` for the (last) neighbour `u` of a larger
  round, `0` when there is none (the centres and the vertices that are not free);
* `freePt`, `freeLead`: the partner of a centre (the other centre of its tree, plus one) and the
  lead centre of every tree (the centre of least level rank, ties by number);
* `freeKey1`, `freeKey2`, `freeOrd`, `freeNT`: the keys of the trees (one centre before two
  centres, then the level ranks of the centres), their stable sort and the number of trees;
* `freeBlk`, `freeTr`, `freeOut`: the centres of a tree, the preorder traversals along the
  children sorted by level rank, and the output list.

The tables that the machine actually uses are `fPar` (parents from the rounds) and `fRk` (level
ranks of the forest `fForest` of these parents, all marks `1`). On the side of the
specification, `freeGraph G` keeps the edges at the free vertices and `freeMG G` is the marked
forest of the free trees on all vertices (marks `0`, the vertices that are not free isolated).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Routines Structured

/-! ### The functional layer -/

section Functional

variable (n : ℕ) (R : ℕ → List ℕ) (kd : ℕ → ℕ)

/-- The number of free vertices (kind `1`) below `n`. -/
def freeCount : ℕ := ((List.range n).filter fun v => kd v = 1).length

/-- Rows whose free vertices (kind `1`) span a forest: symmetric rows, the free vertices closed
under adjacency, and every nonempty finite set of free vertices has a vertex with at most one
neighbour in the set. -/
structure FreeRows : Prop where
  /-- The rows describe a symmetric loopless relation without repeated entries. -/
  sym : Peel.SymRows n R
  /-- The neighbours of a free vertex are free. -/
  closed : ∀ v < n, kd v = 1 → ∀ u ∈ R v, kd u = 1
  /-- The free vertices span a forest. -/
  leaf : ∀ S : Finset ℕ, S.Nonempty → (∀ v ∈ S, v < n ∧ kd v = 1) →
    ∃ v ∈ S, ((R v).filter (· ∈ S)).length ≤ 1

/-- Simultaneous leaf removal on the free vertices: `freeAlive R kd j v` holds when the free
vertex `v` survives `j` rounds; a vertex survives a round when at least two of its neighbours
survived the previous rounds. -/
def freeAlive : ℕ → ℕ → Bool
  | 0, v => decide (kd v = 1)
  | j + 1, v => freeAlive j v && decide (2 ≤ ((R v).filter (freeAlive j)).length)

/-- The round of removal of a vertex: the number of rounds `1, …, n` that it survives (`0` for a
vertex that is not free). -/
def freeRnd (v : ℕ) : ℕ := ((List.range n).filter fun j => freeAlive R kd (j + 1) v).length

/-- The parent towards the centre for the rounds `rd`: `u + 1` for the last neighbour `u` of `v`
with a larger round, `0` when there is none. -/
def freePar (rd : ℕ → ℕ) (v : ℕ) : ℕ :=
  (R v).foldl (fun p u => if rd v < rd u then u + 1 else p) 0

/-- The partner of a centre (a free vertex without parent): `u + 1` for the last neighbour `u`
without parent, `0` when there is none or when `v` is not a centre. -/
def freePt (par : ℕ → ℕ) (v : ℕ) : ℕ :=
  if kd v = 1 ∧ par v = 0 then (R v).foldl (fun p u => if par u = 0 then u + 1 else p) 0 else 0

/-- The lead centres: a centre without partner, or the centre of a pair with the smaller level
rank (ties by number). -/
def freeLead (par rk : ℕ → ℕ) (v : ℕ) : Bool :=
  decide (kd v = 1 ∧ par v = 0 ∧ (freePt R kd par v = 0 ∨ rk v < rk (freePt R kd par v - 1) ∨
    (rk v = rk (freePt R kd par v - 1) ∧ v < freePt R kd par v - 1)))

/-- The first key of a tree at its lead centre: the level rank of the lead centre, plus `n` for
a tree with two centres; `2 n` at the other vertices. -/
def freeKey1 (par rk : ℕ → ℕ) (v : ℕ) : ℕ :=
  if freeLead R kd par rk v then (if freePt R kd par v = 0 then 0 else n) + rk v else 2 * n

/-- The second key of a tree at its lead centre: one plus the level rank of the partner, `0`
without partner and at the other vertices. -/
def freeKey2 (par rk : ℕ → ℕ) (v : ℕ) : ℕ :=
  if freeLead R kd par rk v ∧ freePt R kd par v ≠ 0 then rk (freePt R kd par v - 1) + 1 else 0

/-- The number of trees: the number of lead centres. -/
def freeNT (par rk : ℕ → ℕ) : ℕ := ((List.range n).filter (freeLead R kd par rk)).length

/-- The vertices sorted stably by the keys of their trees; the lead centres come first. -/
def freeOrd (par rk : ℕ → ℕ) : List ℕ :=
  sortIdx (fun i => freeKey1 n R kd par rk i * (n + 1) + freeKey2 R kd par rk i)
    ((2 * n + 1) * (n + 1)) n

/-- The centres of the tree of the lead centre `v` for the table of partners `pt`, the lead
first. -/
def freeBlk (pt : ℕ → ℕ) (v : ℕ) : List ℕ := v :: if pt v = 0 then [] else [pt v - 1]

/-- The preorder traversal of the subtree at `v` of the forest of the parents `par` (marks `1`),
along the children lists sorted stably by `rk`, with the fuel given by the depth. -/
def freeTr (par rk : ℕ → ℕ) (v : ℕ) : List ℕ :=
  dfsT (kidsOf par rk n) (n - 1 - ext0 (forestOf n par fun _ => 1).depth v) v

/-- **The output list**: the trees in the order of their keys, the centres of every tree, every
centre followed by its subtree. -/
def freeOut (par rk : ℕ → ℕ) : List ℕ :=
  (((freeOrd n R kd par rk).take (freeNT n R kd par rk)).flatMap
    (freeBlk (freePt R kd par))).flatMap (freeTr n par rk)

/-- The parents computed from the rounds. -/
def fPar : ℕ → ℕ := freePar R (freeRnd n R kd)

/-- The forest of the parents computed from the rounds, all marks `1`. -/
def fForest : Forest.RForest n := forestOf n (fPar n R kd) fun _ => 1

/-- The level ranks of `fForest`. -/
def fRk : ℕ → ℕ := ext0 (fForest n R kd).levelRank

end Functional

/-! ### The forest of the free trees -/

section Spec

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The graph of the free trees on all vertices: the edges at the free vertices. -/
def freeGraph : Graph n where
  Adj a b := G.Adj a b ∧ IsFreeVertex G a
  symm := ⟨fun _ _ h => ⟨h.1.symm, isFreeVertex_of_adj h.2 h.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The marked forest of the free trees: the graph `freeGraph G` with all marks `0`. -/
def freeMG : Forest.MGraph n := ⟨freeGraph G, fun _ => 0⟩

end Spec

/-! ### Elementary facts -/

namespace FreeData

/-- The value of a fold that records the last element with a property, plus one. -/
theorem foldl_last {R : List ℕ} {P : ℕ → Prop} [DecidablePred P] :
    ∀ p : ℕ, R.foldl (fun q u => if P u then u + 1 else q) p = p ∨
      ∃ u ∈ R, P u ∧ R.foldl (fun q u => if P u then u + 1 else q) p = u + 1 := by
  induction R with
  | nil => simp
  | cons x R ih =>
    intro p
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hx : P x
    · simp only [hx, ↓reduceIte]
      rcases ih (x + 1) with h | ⟨u, hu, hP, h⟩
      · exact Or.inr ⟨x, Or.inl rfl, hx, h⟩
      · exact Or.inr ⟨u, Or.inr hu, hP, h⟩
    · simp only [hx, ↓reduceIte]
      rcases ih p with h | ⟨u, hu, hP, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, Or.inr hu, hP, h⟩

/-- In a list sorted by a key, when a property holds exactly below a threshold of the key, the
elements with the property form a prefix. -/
theorem take_countP_of_sorted {key : ℕ → ℕ} {θ : ℕ} {P : ℕ → Bool} :
    ∀ {l : List ℕ}, l.Pairwise (fun x y => key x ≤ key y) → (∀ x ∈ l, P x = true ↔ key x < θ) →
      ∀ x ∈ l.take (l.countP P), P x = true
  | [], _, _ => by simp
  | y :: l, hs, hP => by
    rw [List.pairwise_cons] at hs
    by_cases hy : P y = true
    · rw [List.countP_cons_of_pos hy, List.take_succ_cons]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · exact take_countP_of_sorted hs.2 (fun z hz => hP z (List.mem_cons_of_mem _ hz)) x hx
    · have hy' : θ ≤ key y := by
        have := hP y (List.mem_cons_self ..)
        by_contra h
        exact hy (this.2 (by omega))
      have h0 : l.countP P = 0 := List.countP_eq_zero.2 fun z hz hPz => by
        have h1 := (hP z (List.mem_cons_of_mem _ hz)).1 hPz
        have h2 := hs.1 z hz
        omega
      rw [List.countP_cons_of_neg hy, h0]
      simp

end FreeData

section Facts

variable {n : ℕ} {R : ℕ → List ℕ} {kd : ℕ → ℕ}

open FreeData

theorem freeCount_le : freeCount n kd ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem freePar_lt (hR : ∀ v < n, ∀ u ∈ R v, u < n) (rd : ℕ → ℕ) {v : ℕ} (hv : v < n) :
    freePar R rd v < n + 1 := by
  unfold freePar
  rcases foldl_last (R := R v) (P := fun u => rd v < rd u) 0 with h | ⟨u, hu, -, h⟩
  · rw [h]; omega
  · rw [h]; have := hR v hv u hu; omega

theorem freePt_lt (hR : ∀ v < n, ∀ u ∈ R v, u < n) (par : ℕ → ℕ) {v : ℕ} (hv : v < n) :
    freePt R kd par v < n + 1 := by
  unfold freePt
  split_ifs
  · rcases foldl_last (R := R v) (P := fun u => par u = 0) 0 with h | ⟨u, hu, -, h⟩
    · rw [h]; omega
    · rw [h]; have := hR v hv u hu; omega
  · omega

theorem freeKey1_lt {par rk : ℕ → ℕ} (hrk : ∀ v < n, rk v < n) {v : ℕ} (hv : v < n) :
    freeKey1 n R kd par rk v < 2 * n + 1 := by
  unfold freeKey1
  have := hrk v hv
  split_ifs <;> omega

theorem freeKey2_lt (hR : ∀ v < n, ∀ u ∈ R v, u < n) {par rk : ℕ → ℕ}
    (hrk : ∀ v < n, rk v < n) {v : ℕ} (hv : v < n) : freeKey2 R kd par rk v < n + 1 := by
  unfold freeKey2
  split_ifs with h
  · have h1 := freePt_lt (kd := kd) hR par hv
    have := hrk _ (show freePt R kd par v - 1 < n by omega)
    omega
  · omega

theorem freeNT_le (par rk : ℕ → ℕ) : freeNT n R kd par rk ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem freeOrd_perm (hR : ∀ v < n, ∀ u ∈ R v, u < n) {par rk : ℕ → ℕ}
    (hrk : ∀ v < n, rk v < n) : (freeOrd n R kd par rk).Perm (List.range n) := by
  refine sortIdx_perm fun i hi => ?_
  have h1 := freeKey1_lt (R := R) (kd := kd) (par := par) hrk hi
  have h2 := freeKey2_lt (kd := kd) hR (par := par) hrk hi
  calc freeKey1 n R kd par rk i * (n + 1) + freeKey2 R kd par rk i
      < freeKey1 n R kd par rk i * (n + 1) + (n + 1) := by omega
    _ = (freeKey1 n R kd par rk i + 1) * (n + 1) := by ring
    _ ≤ (2 * n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)

/-- The first `freeNT` vertices of `freeOrd` are the lead centres. -/
theorem freeLead_of_mem_take (hR : ∀ v < n, ∀ u ∈ R v, u < n) {par rk : ℕ → ℕ}
    (hrk : ∀ v < n, rk v < n) {v : ℕ}
    (hv : v ∈ (freeOrd n R kd par rk).take (freeNT n R kd par rk)) :
    freeLead R kd par rk v = true ∧ v < n := by
  set key : ℕ → ℕ := fun i => freeKey1 n R kd par rk i * (n + 1) + freeKey2 R kd par rk i
  have hperm := freeOrd_perm (kd := kd) hR (par := par) hrk
  have hlt : ∀ x ∈ freeOrd n R kd par rk, x < n := fun x hx =>
    List.mem_range.1 (hperm.mem_iff.1 hx)
  have hs : (freeOrd n R kd par rk).Pairwise (fun x y => key x ≤ key y) :=
    pairwise_sortIdx.imp fun {x y} h => by
      simp only [ByKey] at h
      rcases h with h | ⟨h, -⟩ <;> simp only [key] <;> omega
  have hP : ∀ x ∈ freeOrd n R kd par rk,
      freeLead R kd par rk x = true ↔ key x < 2 * n * (n + 1) := by
    intro x hx
    have hxn := hlt x hx
    have h2 := freeKey2_lt (kd := kd) hR (par := par) hrk hxn
    have hr := hrk x hxn
    simp only [key, freeKey1]
    constructor
    · intro h
      simp only [h, ↓reduceIte]
      have : ((if freePt R kd par x = 0 then 0 else n) + rk x) * (n + 1) +
          freeKey2 R kd par rk x < ((if freePt R kd par x = 0 then 0 else n) + rk x + 1) *
            (n + 1) := by nlinarith
      refine this.trans_le (Nat.mul_le_mul_right _ ?_)
      split_ifs <;> omega
    · intro h
      by_contra hl
      simp only [Bool.not_eq_true] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      have : 2 * n * (n + 1) ≤ 2 * n * (n + 1) + freeKey2 R kd par rk x := by omega
      omega
  have hcnt : (freeOrd n R kd par rk).countP (freeLead R kd par rk) =
      freeNT n R kd par rk := by
    rw [hperm.countP_eq, freeNT, List.countP_eq_length_filter]
  rw [← hcnt] at hv
  exact ⟨FreeData.take_countP_of_sorted hs hP v hv, hlt v (List.mem_of_mem_take hv)⟩

/-- The centres of the tree of a lead centre are vertices without parent. -/
theorem mem_freeBlk (hR : ∀ v < n, ∀ u ∈ R v, u < n) {par rk : ℕ → ℕ} {v u : ℕ}
    (hl : freeLead R kd par rk v = true) (hv : v < n)
    (hu : u ∈ freeBlk (freePt R kd par) v) : u < n ∧ par u = 0 := by
  simp only [freeLead, decide_eq_true_eq] at hl
  simp only [freeBlk, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact ⟨hv, hl.2.1⟩
  · split_ifs at hu with h0
    · simp at hu
    · rw [List.mem_singleton] at hu
      subst hu
      have hpt : freePt R kd par v =
          (R v).foldl (fun p u => if par u = 0 then u + 1 else p) 0 := by
        simp [freePt, hl.1, hl.2.1]
      rcases foldl_last (R := R v) (P := fun u => par u = 0) 0 with h | ⟨x, hx, hpx, h⟩
      · exact absurd (hpt.trans h) h0
      · rw [hpt, h, Nat.add_sub_cancel]
        exact ⟨hR v hv x hx, hpx⟩

theorem fRk_lt {v : ℕ} (hv : v < n) : fRk n R kd v < n := by
  simp only [fRk, ext0, hv, ↓reduceDIte]
  exact (Forest.RForest.levelRank_lt_card _).trans_le
    ((card_le_univ _).trans (by simp))

end Facts

/-! ### The free vertices -/

section Kinds

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj]

/-- The vertices of kind `1` are the free vertices. -/
theorem kind_eq_one_iff (v : Fin n) : kind G v = 1 ↔ IsFreeVertex G v := by
  unfold kind
  by_cases hb : v ∈ branchSet G
  · have hc : v ∈ core G := mem_core_of_coreDeg_ne_zero G (by
      have := (mem_branchSet_iff G).1 hb; omega)
    simp only [hb, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun hf => absurd hc hf.1⟩
  · simp only [hb, ↓reduceIte]
    by_cases hp : IsPathVertex G v
    · simp only [hp, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun hf => absurd hp.1 hf.1⟩
    · simp only [hp, ↓reduceIte]
      by_cases hc : IsCycleVertex G v
      · simp only [hc, ↓reduceIte]
        exact ⟨fun h => absurd h (by decide), fun hf => absurd hc.1 hf.1⟩
      · simp only [hc, ↓reduceIte]
        split_ifs with hf
        · simp [hf]
        · simp [hf]

theorem ext0_kind_eq_one_iff {s : ℕ} (hs : s < n) :
    ext0 (kind G) s = 1 ↔ IsFreeVertex G ⟨s, hs⟩ := by
  simp only [ext0, hs, ↓reduceDIte]
  exact kind_eq_one_iff _

/-- The count of the vertices of kind `1` is the number of vertices of the free trees. -/
theorem freeCount_eq : freeCount n (ext0 (kind G)) = #(freePart G) := by
  classical
  unfold freeCount
  have hnd : ((List.range n).filter fun v => ext0 (kind G) v = 1).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine card_bij (fun v hv => ⟨v, by simp at hv; exact hv.1⟩) (fun v hv => ?_) (fun a _ b _ h =>
    by simpa using h) (fun v hv => ⟨v.val, by simp [(ext0_kind_eq_one_iff v.2).2
      ((mem_freePart G).1 hv)], rfl⟩)
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
  exact (mem_freePart G).2 ((ext0_kind_eq_one_iff hv.1).1 hv.2)

end Kinds

end GraphLinear.KernelMachine
