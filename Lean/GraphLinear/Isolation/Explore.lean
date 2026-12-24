import GraphLinear.Blocks.Round
import GraphLinear.Samples.Basic
import GraphLinear.Trials.Probe

/-!
# Isolation: the exploration of one cell

`isolation def::explore` for a matrix `B` on an active set `V`, a starting partition `qs`
(`Q_*`), a starting set `C` and the fourth sample, as a `Probe` that reads the sample only
through queries. An exterior point splits an inside cell if it has a positive but nonfull number
of `B`-neighbours in it (`Splits`, `splitters`). Starting with `W = C` and the partition `qs`:
1. if an unqueried exterior point splits an inside cell, the least one is queried; on a hit it
   gets a singleton colour and all cells are split by adjacency to it (`answer`, `hitCol`);
2. otherwise, if exterior splitters remain, all of them are added to `W` and a full counting
   round is taken (`grow`, iterated by `settle`);
3. otherwise the exploration stops; the final counting round is `expCol`.
The final set is `expSet` (`W_C`), the number of queries `queries` (`r_C`), and
`lam = |C| + 2 r_C + 2` (`λ_C`). When no exterior point splits an inside cell, every block
between an inside cell and an exterior cell is constant (`const_of_no_splitters`, step B5).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples

variable {n : ℕ}

/-! ### `isolation def::explore`: the exploration of one cell, as a `Probe` -/

/-- The state of the exploration of `isolation def::explore`. -/
structure ExpState (n : ℕ) where
  /-- The current set `W`. -/
  W : Finset (Fin n)
  /-- The current partition. -/
  col : Fin n → ℕ
  /-- The queries made so far with their answers, in order. -/
  hist : List (Fin n × Bool)
  /-- The number of events so far: hits and full counting rounds. -/
  events : ℕ

/-- `isolation def::explore`: the point `y` **splits** the cell of `z`: it has a positive but
nonfull number of `B`-neighbours in that cell. -/
def Splits (B : Mat n) (V : Finset (Fin n)) (col : Fin n → ℕ) (y z : Fin n) : Prop :=
  0 < #((rowOn B V y).filter (col · = col z)) ∧
    #((rowOn B V y).filter (col · = col z)) < #(cellOn V col z)

instance (B : Mat n) (V : Finset (Fin n)) (col : Fin n → ℕ) (y z : Fin n) :
    Decidable (Splits B V col y z) := by
  unfold Splits
  infer_instance

/-- `isolation def::explore`: the exterior splitters: the points of `V \ W` that split an inside
cell (the cell of a point of `W`). -/
def splitters (B : Mat n) (V W : Finset (Fin n)) (col : Fin n → ℕ) : Finset (Fin n) :=
  (V \ W).filter fun y => ∃ z ∈ W, Splits B V col y z

/-- The unqueried exterior splitters. -/
def cands (B : Mat n) (V : Finset (Fin n)) (s : ExpState n) : Finset (Fin n) :=
  (splitters B V s.W s.col).filter fun y => y ∉ s.hist.map Prod.fst

/-- `isolation def::explore`, step 1: the next query is the least unqueried exterior splitter
(the fixed order is the order of `Fin n`); the exploration stops when there is none. -/
def expNext (B : Mat n) (V : Finset (Fin n)) (s : ExpState n) : Option (Fin n) :=
  if h : (cands B V s).Nonempty then some ((cands B V s).min' h) else none

/-- The partition after a hit at `y`: `y` gets a singleton colour and all cells are split by
adjacency to `y`. -/
def hitCol (B : Mat n) (col : Fin n → ℕ) (y z : Fin n) : ℕ :=
  Nat.pair (col z) (Nat.pair (if z = y then 1 else 0) (if B z y = true then 1 else 0))

/-- `isolation def::explore`, step 1: the state after the answer to the query of `y`. On a hit
the colours change (one event); on a miss they do not. -/
def answer (B : Mat n) (s : ExpState n) (y : Fin n) : Bool → ExpState n
  | true => ⟨s.W, hitCol B s.col y, s.hist ++ [(y, true)], s.events + 1⟩
  | false => ⟨s.W, s.col, s.hist ++ [(y, false)], s.events⟩

/-- `isolation def::explore`, step 2: add all exterior splitters to `W` and take one full
counting round (one event). -/
def grow (B : Mat n) (V : Finset (Fin n)) (s : ExpState n) : ExpState n :=
  ⟨s.W ∪ splitters B V s.W s.col, round B V s.col, s.hist, s.events + 1⟩

/-- Step 2 repeated, with fuel: while no unqueried exterior splitter exists and exterior
splitters remain, apply `grow`. -/
def settleAux (B : Mat n) (V : Finset (Fin n)) : ℕ → ExpState n → ExpState n
  | 0, s => s
  | k + 1, s =>
    if (cands B V s).Nonempty then s
    else if (splitters B V s.W s.col).Nonempty then settleAux B V k (grow B V s) else s

/-- Step 2 repeated until step 1 or step 3 applies (every `grow` adds a point of `V \ W` to
`W`, so the fuel `#(V \ W)` suffices: `settle_settled`). -/
def settle (B : Mat n) (V : Finset (Fin n)) (s : ExpState n) : ExpState n :=
  settleAux B V #(V \ s.W) s

/-- `isolation def::explore` as a search that reads the fourth sample only through queries. -/
def explorer (B : Mat n) (V : Finset (Fin n)) : Probe (Fin n) (ExpState n) where
  next := expNext B V
  adv s b :=
    match expNext B V s with
    | none => s
    | some y => settle B V (answer B s y b)

/-- The initial state: `W = C`, the partition `qs` (`Q_*`), no query. -/
def expStart (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n)) :
    ExpState n :=
  settle B V ⟨C, qs, [], 0⟩

/-- The state at the end of the exploration with the fourth sample `M` (at most `n` queries
are made: `expNext_expFinal`). -/
def expFinal (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : ExpState n :=
  (explorer B V).run M (n + 1) (expStart B V qs C)

/-- `isolation def::explore`: the final set `W_C`. -/
def expSet (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : Finset (Fin n) :=
  (expFinal B V qs C M).W

/-- `isolation def::explore`: the number `r_C` of queries. -/
def queries (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : ℕ :=
  (expFinal B V qs C M).hist.length

/-- `isolation def::explore`: `λ_C = |C| + 2 r_C + 2`. -/
def lam (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : ℕ :=
  #C + 2 * queries B V qs C M + 2

/-- The partition at the end of the exploration, after the final counting round of step 3. -/
def expCol (B : Mat n) (V : Finset (Fin n)) (qs : Fin n → ℕ) (C : Finset (Fin n))
    (M : Sample n) : Fin n → ℕ :=
  round B V (expFinal B V qs C M).col

/-! ### Basic facts -/

variable {B : Mat n} {V : Finset (Fin n)}

theorem mem_splitters {W : Finset (Fin n)} {col : Fin n → ℕ} {y : Fin n} :
    y ∈ splitters B V W col ↔ y ∈ V ∧ y ∉ W ∧ ∃ z ∈ W, Splits B V col y z := by
  rw [splitters, mem_filter, mem_sdiff, and_assoc]

theorem mem_cands {s : ExpState n} {y : Fin n} :
    y ∈ cands B V s ↔ y ∈ splitters B V s.W s.col ∧ y ∉ s.hist.map Prod.fst :=
  mem_filter

theorem expNext_mem {s : ExpState n} {y : Fin n} (h : expNext B V s = some y) :
    y ∈ cands B V s := by
  unfold expNext at h
  split_ifs at h with hne
  rw [Option.some.injEq] at h
  rw [← h]
  exact min'_mem _ _

theorem expNext_eq_none {s : ExpState n} : expNext B V s = none ↔ cands B V s = ∅ := by
  unfold expNext
  split_ifs with hne
  · simp [hne.ne_empty]
  · simp [not_nonempty_iff_eq_empty.1 hne]

theorem explorer_adv {s : ExpState n} {y : Fin n} (h : expNext B V s = some y) (b : Bool) :
    (explorer B V).adv s b = settle B V (answer B s y b) := by
  show (match expNext B V s with
    | none => s
    | some y => settle B V (answer B s y b)) = _
  rw [h]

/-- The neighbours of `y` in the cell of `z`. -/
theorem filter_rowOn_subset (col : Fin n → ℕ) (y z : Fin n) :
    (rowOn B V y).filter (col · = col z) ⊆ cellOn V col z := fun u hu => by
  rw [mem_filter, mem_rowOn] at hu
  exact mem_cellOn.2 ⟨hu.1.1, hu.2⟩

/-- A splitter of the cell of `z` has a neighbour and a non-neighbour in that cell. -/
theorem Splits.witness {col : Fin n → ℕ} {y z : Fin n} (h : Splits B V col y z) :
    ∃ u ∈ cellOn V col z, ∃ u' ∈ cellOn V col z, B y u = true ∧ B y u' = false := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨u, hu⟩ := card_pos.1 h0
  have hss : (rowOn B V y).filter (col · = col z) ⊂ cellOn V col z := by
    refine (filter_rowOn_subset col y z).ssubset_of_ne fun he => ?_
    rw [he] at h1
    exact lt_irrefl _ h1
  obtain ⟨u', hu', hnu'⟩ := exists_of_ssubset hss
  refine ⟨u, filter_rowOn_subset col y z hu, u', hu', (mem_rowOn.1 (mem_filter.1 hu).1).2, ?_⟩
  cases hb : B y u'
  · rfl
  · exact absurd (mem_filter.2 ⟨mem_rowOn.2 ⟨(mem_cellOn.1 hu').1, hb⟩, (mem_cellOn.1 hu').2⟩) hnu'

/-- `lem::boundary`, step B2: a point `y` to which every cell is complete or anticomplete
splits no cell. -/
theorem not_splits_of_hom (hB : IsSymmOn B V) {col : Fin n → ℕ} {y z : Fin n} (hy : y ∈ V)
    (h : ∀ u ∈ V, ∀ u' ∈ V, col u = col u' → B u y = B u' y) : ¬ Splits B V col y z := by
  intro hs
  obtain ⟨u, hu, u', hu', h1, h2⟩ := hs.witness
  rw [mem_cellOn] at hu hu'
  have := h u hu.1 u' hu'.1 (hu.2.trans hu'.2.symm)
  rw [← hB y hy u hu.1, ← hB y hy u' hu'.1, h1, h2] at this
  exact Bool.false_ne_true this.symm

/-- A point that does not split the cell of `x` has no or all points of the cell as
neighbours. -/
theorem card_filter_of_not_splits {col : Fin n → ℕ} {y x : Fin n} (h : ¬ Splits B V col y x) :
    #((rowOn B V y).filter (col · = col x)) = 0 ∨
      #((rowOn B V y).filter (col · = col x)) = #(cellOn V col x) := by
  have hle := card_le_card (filter_rowOn_subset (B := B) (V := V) col y x)
  unfold Splits at h
  omega

theorem adj_of_card_filter_eq_zero {col : Fin n → ℕ} {y x x' : Fin n}
    (h : #((rowOn B V y).filter (col · = col x)) = 0) (hx' : x' ∈ cellOn V col x) :
    B y x' = false := by
  cases hb : B y x'
  · rfl
  · have : x' ∈ (rowOn B V y).filter (col · = col x) :=
      mem_filter.2 ⟨mem_rowOn.2 ⟨(mem_cellOn.1 hx').1, hb⟩, (mem_cellOn.1 hx').2⟩
    rw [card_eq_zero.1 h] at this
    exact absurd this (notMem_empty _)

theorem adj_of_card_filter_eq_card {col : Fin n → ℕ} {y x x' : Fin n}
    (h : #((rowOn B V y).filter (col · = col x)) = #(cellOn V col x))
    (hx' : x' ∈ cellOn V col x) : B y x' = true := by
  have he := eq_of_subset_of_card_le (filter_rowOn_subset (B := B) (V := V) col y x) h.ge
  rw [← he] at hx'
  exact (mem_rowOn.1 (mem_filter.1 hx').1).2

/-- `lem::boundary`, step B5: when no exterior splitter is left, after one more counting round
every block between a cell inside `W` and a cell outside `W` is full or empty ("each exterior
point is complete or anticomplete to every old inside cell and its new colour determines
which"). -/
theorem const_of_no_splitters (hB : IsSymmOn B V) {W : Finset (Fin n)} {col : Fin n → ℕ}
    (hW : IsUnionOn V col W) (hno : splitters B V W col = ∅) :
    ∀ x ∈ W, ∀ x' ∈ W, ∀ y ∈ V \ W, ∀ y' ∈ V \ W, round B V col x = round B V col x' →
      round B V col y = round B V col y' → B x y = B x' y' := by
  intro x hx x' hx' y hy y' hy' hxx hyy
  rw [mem_sdiff] at hy hy'
  have hxV := hW.1 hx
  have hx'V := hW.1 hx'
  have hcol : col x = col x' := round_refinesOn B V col x hxV x' hx'V hxx
  have hns : ∀ y ∈ V, y ∉ W → ¬ Splits B V col y x := fun y hy hyW hs =>
    absurd (mem_splitters.2 ⟨hy, hyW, x, hx, hs⟩) (by rw [hno]; exact notMem_empty _)
  have hcnt := card_rowOn_cell_eq B col hy.1 hy'.1 hyy (col x)
  have hxc : x ∈ cellOn V col x := self_mem_cellOn col hxV
  have hx'c : x' ∈ cellOn V col x := mem_cellOn.2 ⟨hx'V, hcol.symm⟩
  rw [hB x hxV y hy.1, hB x' hx'V y' hy'.1]
  rcases card_filter_of_not_splits (hns y hy.1 hy.2) with h0 | h1
  · have e1 := adj_of_card_filter_eq_zero h0 hxc
    have e2 := adj_of_card_filter_eq_zero (hcnt ▸ h0) hx'c
    rw [e1, e2]
  · have e1 := adj_of_card_filter_eq_card h1 hxc
    have e2 := adj_of_card_filter_eq_card (hcnt ▸ h1) hx'c
    rw [e1, e2]

theorem hitCol_eq_iff {col : Fin n → ℕ} {y z z' : Fin n} :
    hitCol B col y z = hitCol B col y z' ↔
      col z = col z' ∧ (z = y ↔ z' = y) ∧ B z y = B z' y := by
  unfold hitCol
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · by_cases h : z = y <;> by_cases h' : z' = y <;> simp [h, h']
  · cases B z y <;> cases B z' y <;> simp

/-- A finer colouring has at least as many colours on a set. -/
theorem card_image_le_of_refines {W : Finset (Fin n)} {p q : Fin n → ℕ}
    (h : ∀ x ∈ W, ∀ y ∈ W, p x = p y → q x = q y) : #(W.image q) ≤ #(W.image p) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨w, -⟩
  · simp
  have : Nonempty (Fin n) := ⟨w⟩
  have hex : ∀ a ∈ W.image q, ∃ x ∈ W, q x = a := fun a ha => by
    simpa using mem_image.1 ha
  choose! g hg using hex
  refine card_le_card_of_injOn (fun a => p (g a)) (fun a ha => mem_image_of_mem _ (hg a ha).1) ?_
  intro a ha b hb hab
  have := h _ (hg a ha).1 _ (hg b hb).1 hab
  rwa [(hg a ha).2, (hg b hb).2] at this

end Isolation

end GraphLinear
