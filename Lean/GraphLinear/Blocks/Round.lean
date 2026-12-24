import GraphLinear.Blocks.Matrix
import GraphLinear.Canon.Rank

/-!
# The counting round on an active set

refinement def::blocks: a round ranks, among the points of the active set `S`, the old colour
together with the multiset of the colours of the row inside `S` (`round`, `roundsOn`). The only
property used by the operations on blocks is `round_eq_iff`. A round can be transported along an
injection of the active set (`round_map`), and it preserves refinement (refinement
lem::monotone, first part).
-/

namespace GraphLinear.Blocks

open Finset

variable {n : ℕ}

/-- The signature of a counting round on the active set: the old colour, the number of ones of
the row inside `S`, the sorted list of the colours of the row inside `S`; compared by these keys
in turn (old colour, then length, then lexicographic order: the order of the machine, as in
`Refine.signatureIn`). -/
def sigOn (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) : ℕ ×ₗ (ℕ ×ₗ List ℕ) :=
  toLex (c x, toLex (mdegOn M S x, ((rowOn M S x).val.map c).sort (· ≤ ·)))

/-- def::blocks: one counting round on the active set `S`. The new colour of `x ∈ S` is the rank
of its signature among the signatures of the points of `S` (`Q⁺`). -/
def round (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) : ℕ :=
  Rank.rankIn (S.image (sigOn M S c)) (sigOn M S c x)

/-- def::blocks: `k` counting rounds on the active set (`Q_k`; `Q⁺⁺ = roundsOn M S c 2`). -/
def roundsOn (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => c
  | k + 1 => round M S (roundsOn M S c k)

@[simp] theorem roundsOn_zero (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    roundsOn M S c 0 = c := rfl

theorem roundsOn_succ (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (k : ℕ) :
    roundsOn M S c (k + 1) = round M S (roundsOn M S c k) := rfl

theorem roundsOn_one (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    roundsOn M S c 1 = round M S c := rfl

theorem roundsOn_two (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    roundsOn M S c 2 = round M S (round M S c) := rfl

theorem roundsOn_add (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (j k : ℕ) :
    roundsOn M S c (j + k) = roundsOn M S (roundsOn M S c j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, roundsOn_succ, ih, roundsOn_succ]

/-- The multiplicity of a colour in the row. -/
theorem count_map_rowOn (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x : Fin n) (a : ℕ) :
    ((rowOn M S x).val.map c).count a = #((rowOn M S x).filter (c · = a)) := by
  rw [Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun u _ => eq_comm

theorem sigOn_eq_iff (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (x y : Fin n) :
    sigOn M S c x = sigOn M S c y ↔
      c x = c y ∧ (rowOn M S x).val.map c = (rowOn M S y).val.map c := by
  rw [sigOn, sigOn, toLex_inj, Prod.mk.injEq, toLex_inj, Prod.mk.injEq]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Multiset.sort_eq ((rowOn M S x).val.map c) (· ≤ ·), h.2, Multiset.sort_eq]
  · have hd : mdegOn M S x = mdegOn M S y := by
      have := congrArg Multiset.card h
      simpa [mdegOn] using this
    exact ⟨hd, by rw [h]⟩

/-- **refinement def::blocks, the round** (the only property of a round used by lem::monotone,
lem::thin, lem::cut and lem::small): two points of `S` get equal new colours iff they have equal old
colours and equally many ones into every cell. -/
theorem round_eq_iff (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) :
    round M S c x = round M S c y ↔
      c x = c y ∧ ∀ a, #((rowOn M S x).filter (c · = a)) = #((rowOn M S y).filter (c · = a)) := by
  have h1 : round M S c x = round M S c y ↔ sigOn M S c x = sigOn M S c y :=
    Rank.rankIn_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [h1, sigOn_eq_iff, Multiset.ext]
  simp only [count_map_rowOn]

/-- The order of the new colours is the order of the signatures. -/
theorem round_lt_iff (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n} (hx : x ∈ S)
    (y : Fin n) : round M S c x < round M S c y ↔ sigOn M S c x < sigOn M S c y :=
  Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ hx)

/-- The new colours keep the order of the old ones (the partition stays ordered). -/
theorem round_lt_of_lt (M : Mat n) {S : Finset (Fin n)} {c : Fin n → ℕ} {x : Fin n} (hx : x ∈ S)
    {y : Fin n} (h : c x < c y) : round M S c x < round M S c y := by
  rw [round_lt_iff M c hx, sigOn, sigOn, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- Compact ranks: the new colours of the points of `S` are below `#S`. -/
theorem round_lt_card (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x : Fin n} (hx : x ∈ S) :
    round M S c x < #S :=
  (Rank.rankIn_lt_card (mem_image_of_mem _ hx)).trans_le card_image_le

/-- The new colours of the points of `S` are `0, …, k - 1`, with `k` the number of cells. -/
theorem image_round (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    S.image (round M S c) = range #(S.image (sigOn M S c)) := by
  rw [← Rank.image_rankIn, image_image]
  rfl

/-- A round refines the old colouring. -/
theorem round_refinesOn (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) :
    RefinesOn S (round M S c) c :=
  fun _ hx _ hy h => ((round_eq_iff M c hx hy).1 h).1

theorem roundsOn_refinesOn_add (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) (j k : ℕ) :
    RefinesOn S (roundsOn M S c (j + k)) (roundsOn M S c j) := by
  induction k with
  | zero => exact RefinesOn.refl S _
  | succ k ih => exact (round_refinesOn M S _).trans ih

/-- Later colourings refine earlier ones. -/
theorem roundsOn_refinesOn (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ) {j k : ℕ}
    (h : j ≤ k) : RefinesOn S (roundsOn M S c k) (roundsOn M S c j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact roundsOn_refinesOn_add M S c j d

/-- A union of cells stays a union of cells. -/
theorem IsUnionOn.roundsOn {S U : Finset (Fin n)} {c : Fin n → ℕ} (hU : IsUnionOn S c U)
    (M : Mat n) (k : ℕ) : IsUnionOn S (roundsOn M S c k) U :=
  hU.of_refinesOn (roundsOn_refinesOn M S c (Nat.zero_le k))

/-- `round_eq_iff` as a statement about the cells: equal new colours give equal counts into the cell
of every point. -/
theorem card_rowOn_cell_eq (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (h : round M S c x = round M S c y) (a : ℕ) :
    #((rowOn M S x).filter (c · = a)) = #((rowOn M S y).filter (c · = a)) :=
  ((round_eq_iff M c hx hy).1 h).2 a

/-! ### Transport (equivariance, congruence, the compressed instance) -/

/-- **Transport of a round** along a map `e : Fin m → Fin n` that is injective on the active set
`S'` and maps it onto `S`. Special cases: `e` a permutation (equivariance, model def::canonical);
`e = id` (the round depends only on the entries inside `S × S` and on the colours of `S`); `S' =
univ` and `e` the increasing enumeration of `S` (the compressed instance).
Nothing in a round depends on the numbering of the points. -/
theorem round_map {m : ℕ} {M' : Mat m} {S' : Finset (Fin m)} {c' : Fin m → ℕ} {M : Mat n}
    {S : Finset (Fin n)} {c : Fin n → ℕ} (e : Fin m → Fin n) (he : Set.InjOn e S')
    (hS : S'.image e = S) (hM : ∀ x ∈ S', ∀ y ∈ S', M' x y = M (e x) (e y))
    (hc : ∀ x ∈ S', c' x = c (e x)) {x : Fin m} (hx : x ∈ S') :
    round M' S' c' x = round M S c (e x) := by
  have hrow : ∀ x ∈ S', rowOn M S (e x) = (rowOn M' S' x).image e := by
    intro x hx
    ext y
    simp only [mem_rowOn, mem_image, ← hS]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, by rw [hM x hx z hz]; exact h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rw [← hM x hx z hz]; exact h⟩
  have hsig : ∀ x ∈ S', sigOn M' S' c' x = sigOn M S c (e x) := by
    intro x hx
    have hinj : Set.InjOn e (rowOn M' S' x) :=
      he.mono fun z hz => mem_coe.2 (mem_rowOn.1 (mem_coe.1 hz)).1
    have hmap : (rowOn M S (e x)).val.map c = (rowOn M' S' x).val.map c' := by
      rw [hrow x hx, image_val_of_injOn hinj, Multiset.map_map]
      exact Multiset.map_congr rfl fun z hz => (hc z (mem_rowOn.1 (mem_def.2 hz)).1).symm
    have hdeg : mdegOn M S (e x) = mdegOn M' S' x := by
      rw [mdegOn, hrow x hx, card_image_of_injOn hinj]
      rfl
    rw [sigOn, sigOn, hmap, hdeg, hc x hx]
  have himg : S.image (sigOn M S c) = S'.image (sigOn M' S' c') := by
    calc S.image (sigOn M S c) = (S'.image e).image (sigOn M S c) := by rw [hS]
      _ = S'.image (sigOn M' S' c') := by
        rw [image_image]
        exact image_congr fun x hx => (hsig x (mem_coe.1 hx)).symm
  rw [round, round, himg, hsig x hx]

/-- Transport of `k` rounds. -/
theorem roundsOn_map {m : ℕ} {M' : Mat m} {S' : Finset (Fin m)} {c' : Fin m → ℕ} {M : Mat n}
    {S : Finset (Fin n)} {c : Fin n → ℕ} (e : Fin m → Fin n) (he : Set.InjOn e S')
    (hS : S'.image e = S) (hM : ∀ x ∈ S', ∀ y ∈ S', M' x y = M (e x) (e y))
    (hc : ∀ x ∈ S', c' x = c (e x)) (k : ℕ) {x : Fin m} (hx : x ∈ S') :
    roundsOn M' S' c' k x = roundsOn M S c k (e x) := by
  induction k generalizing x with
  | zero => exact hc x hx
  | succ k ih => exact round_map e he hS hM (fun y hy => ih hy) hx

/-- Equivariance of the rounds under a permutation of the points. -/
theorem roundsOn_perm (σ : Equiv.Perm (Fin n)) (M : Mat n) (S : Finset (Fin n)) (c : Fin n → ℕ)
    (k : ℕ) {x : Fin n} (hx : σ x ∈ S) :
    roundsOn (fun a b => M (σ a) (σ b)) (S.image σ.symm) (fun a => c (σ a)) k x =
      roundsOn M S c k (σ x) := by
  have hS : (S.image σ.symm).image σ = S := by
    rw [image_image, Equiv.self_comp_symm, image_id]
  refine roundsOn_map σ σ.injective.injOn hS (fun _ _ _ _ => rfl) (fun _ _ => rfl) k ?_
  exact mem_image.2 ⟨σ x, hx, σ.symm_apply_apply x⟩

/-- The rounds depend only on the entries inside `S × S` and on the colours of the points of
`S`. -/
theorem roundsOn_congr {M M' : Mat n} {S : Finset (Fin n)} {c c' : Fin n → ℕ}
    (hM : ∀ x ∈ S, ∀ y ∈ S, M' x y = M x y) (hc : ∀ x ∈ S, c' x = c x) (k : ℕ) {x : Fin n}
    (hx : x ∈ S) : roundsOn M' S c' k x = roundsOn M S c k x :=
  roundsOn_map id (Set.injOn_id _) image_id hM hc k hx


/-- lem::monotone, proof claim (i): "counts into a union of cells are sums of the individual
counts". For `p` finer than `q`, the count of a set `R ⊆ S` into the `q`-colour `a` is the sum of
its counts into the `p`-colours inside that cell. -/
theorem card_filter_eq_sum_of_refinesOn {S : Finset (Fin n)} {p q : Fin n → ℕ}
    (h : RefinesOn S p q) {R : Finset (Fin n)} (hR : R ⊆ S) (a : ℕ) :
    #(R.filter (q · = a)) = ∑ b ∈ (S.filter (q · = a)).image p, #(R.filter (p · = b)) := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := (S.filter (q · = a)).image p)]
  · refine sum_congr rfl fun b hb => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 hb
    rw [mem_filter] at hz₀
    congr 1
    rw [filter_filter]
    refine filter_congr fun z hz => ⟨fun hh => hh.2, fun hh => ⟨?_, hh⟩⟩
    rw [← hz₀.2]
    exact h z (hR hz) z₀ hz₀.1 hh
  · intro z hz
    rw [mem_coe, mem_filter] at hz
    exact mem_coe.2 (mem_image_of_mem p (mem_filter.2 ⟨hR hz.1, hz.2⟩))

/-- **refinement lem::monotone, first part**: "refinement preserves inclusion of partitions".
Symmetry is not needed. -/
theorem round_mono (M : Mat n) {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q) :
    RefinesOn S (round M S p) (round M S q) := by
  intro x hx y hy hxy
  obtain ⟨hp, hcnt⟩ := (round_eq_iff M p hx hy).1 hxy
  refine (round_eq_iff M q hx hy).2 ⟨h x hx y hy hp, fun a => ?_⟩
  rw [card_filter_eq_sum_of_refinesOn h (rowOn_subset M S x) a,
    card_filter_eq_sum_of_refinesOn h (rowOn_subset M S y) a]
  exact sum_congr rfl fun b _ => hcnt b

/-- refinement lem::monotone, first part, for `k` rounds. -/
theorem roundsOn_mono (M : Mat n) {S : Finset (Fin n)} {p q : Fin n → ℕ} (h : RefinesOn S p q)
    (k : ℕ) : RefinesOn S (roundsOn M S p k) (roundsOn M S q k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact round_mono M ih

/-- The cells of the new colouring depend only on the cells of the old one (refinement
lem::monotone). -/
theorem round_sameCells (M : Mat n) {S : Finset (Fin n)} {p q : Fin n → ℕ}
    (h : SameCellsOn S p q) : SameCellsOn S (round M S p) (round M S q) :=
  sameCellsOn_iff.2 ⟨round_mono M (sameCellsOn_iff.1 h).1, round_mono M (sameCellsOn_iff.1 h).2⟩

theorem roundsOn_sameCells (M : Mat n) {S : Finset (Fin n)} {p q : Fin n → ℕ}
    (h : SameCellsOn S p q) (k : ℕ) : SameCellsOn S (roundsOn M S p k) (roundsOn M S q k) :=
  sameCellsOn_iff.2 ⟨roundsOn_mono M (sameCellsOn_iff.1 h).1 k,
    roundsOn_mono M (sameCellsOn_iff.1 h).2 k⟩


/-- The colours after at least one round are compact ranks: below the number of active points
(lem::monotone: "compact integer ranks"). -/
theorem roundsOn_succ_lt_card (M : Mat n) {S : Finset (Fin n)} (c : Fin n → ℕ) (k : ℕ)
    {x : Fin n} (hx : x ∈ S) : roundsOn M S c (k + 1) x < #S :=
  round_lt_card M (roundsOn M S c k) hx

end GraphLinear.Blocks
