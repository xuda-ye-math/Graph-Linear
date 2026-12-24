import GraphLinear.Naming.Cells

/-!
# Constants, prefixes and sends of the naming procedure

The absolute constants of the naming procedure (06-batches, eq. naming-constants; propagation
def::reservoir), with the threshold `Nmin = 2^262160` below which the procedure declines, and the
two steps of Algorithm batches:

* `prefixCells N h r Q` (`Prefix(Q, h, r)`): skip the cells larger than `2^(-r) N` and take the
  shortest initial segment of the rest reaching `2^(-h) N` vertices; decline on a failed
  parameter test or on a shortage (`prefixCells_spec` gives eq. (batch) of def::batch);
* `send G N U S` (`Send(S)`): retire the batch, decline if fewer than `N / 32` unused vertices
  remain, and return the ordered word classes of the remaining unused vertices.

Sizes are compared by integer tests: `|C| ≤ 2^(-r) N` is `2 ^ r * #C ≤ N` and `|S| ≥ 2^(-h) N`
is `N ≤ 2 ^ h * size S`. The constants are never evaluated: every statement about them is
proved symbolically.
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-! ### Constants -/

/-- `d = 2^20`: the scale of the auxiliary bits (probability of a one in `[d/(4N), 4d/N]`). -/
def dAux : ℕ := 2 ^ 20

/-- `h₀ = 40`: every batch has at least `2^(-h)N` vertices with `h ≥ h₀`. -/
def h₀ : ℕ := 40

/-- `r₀ = 2^14`: every initial cell has at most `2^(-r₀) N` vertices. -/
def r₀ : ℕ := 2 ^ 14

/-- `1 / η = 2000 · 128! · 2^(23·128)`, an integer, since `2^(-h₀) d / 8 = 2^(-23)`. -/
def etaInv : ℕ := 2000 * Nat.factorial 128 * 2 ^ (23 * 128)

/-- `η = (2^(-h₀) d / 8)^128 / (2000 · 128!)`: the fraction of named vertices. -/
noncomputable def η : ℝ := 1 / etaInv

/-- The threshold of the procedure: it declines for every `N < Nmin = 2^(16 (r₀ + 1))`. -/
def Nmin : ℕ := 2 ^ (16 * (r₀ + 1))

/-- The threshold is `Nmin = 2^262160`. -/
theorem Nmin_eq : Nmin = 2 ^ 262160 :=
  congrArg (fun k => 2 ^ k) (by norm_num [r₀] : 16 * (r₀ + 1) = 262160)

/-- The integer `1 / η` is positive. -/
theorem etaInv_pos : 0 < etaInv := by
  unfold etaInv
  positivity

/-- def::schedule: `η = (2^(-h₀) d / 8)^128 / (2000 · 128!)`. -/
theorem eta_eq :
    η = ((2 : ℝ) ^ (-(h₀ : ℤ)) * dAux / 8) ^ 128 / (2000 * Nat.factorial 128) := by
  have h : ((2 : ℝ) ^ (-(h₀ : ℤ)) * dAux / 8) = 1 / 2 ^ 23 := by
    simp only [h₀, dAux]
    norm_num
  rw [h, η, etaInv]
  generalize Nat.factorial 128 = F
  have e : ((2000 * F * 2 ^ (23 * 128) : ℕ) : ℝ) = 2000 * (F : ℝ) * ((2 : ℝ) ^ 23) ^ 128 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_mul]
    simp only [Nat.cast_ofNat]
  rw [e]
  generalize (2 : ℝ) ^ 23 = x
  rw [one_div_pow]
  generalize x ^ 128 = y
  rw [div_div, mul_comm]

/-- Algorithm batches, first test: `z = ⌊⌊log N⌋ / 16⌋ > r₀` iff `N ≥ 2^(16 (r₀ + 1))`. -/
theorem large_iff (N : ℕ) : r₀ < Nat.log 2 N / 16 ↔ Nmin ≤ N := by
  rw [Nmin, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by norm_num : 0 < 16)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← Nat.le_log_iff_pow_le (by norm_num) hN.ne', mul_comm]

/-! ### Prefixes (06-batches, `Prefix(P, h, r)`; propagation def::batch) -/

/-- The parameter test made at every prefix: `h ≥ h₀` and `h + 1 ≤ r ≤ ⌊⌊log N⌋ / 8⌋`. -/
def ParamOK (N h r : ℕ) : Prop := h₀ ≤ h ∧ h + 1 ≤ r ∧ r ≤ Nat.log 2 N / 8

instance (N h r : ℕ) : Decidable (ParamOK N h r) := by
  unfold ParamOK
  infer_instance

/-- The eligible cells: those of size at most `2^(-r) N`, in their order. -/
def eligible (N r : ℕ) (Q : Cells n) : Cells n := Q.filter fun C => 2 ^ r * #C ≤ N

/-- The supply: the number of vertices in eligible cells. -/
def supply (N r : ℕ) (Q : Cells n) : ℕ := size (eligible N r Q)

/-- The shortest initial segment of whole cells whose size `s` (added to `acc`) satisfies
`N ≤ m * s`; the whole list if there is none. Used with `m = 2^h` by `Prefix` and with `m = 32`
by the two prefixes of def::sides. -/
def reach (N m : ℕ) : Cells n → ℕ → Cells n
  | [], _ => []
  | C :: Cs, acc => if N ≤ m * acc then [] else C :: reach N m Cs (acc + #C)

/-- `Prefix(Q, h, r)`: decline unless the parameters pass; skip the cells larger than `2^(-r) N`;
the shortest initial segment of the rest reaching `2^(-h) N` vertices; decline on a shortage. -/
def prefixCells (N h r : ℕ) (Q : Cells n) : Option (Cells n) :=
  if ParamOK N h r ∧ N ≤ 2 ^ h * supply N r Q then
    some (reach N (2 ^ h) (eligible N r Q) 0)
  else none

theorem eligible_cons (N r : ℕ) (C : Finset (Fin n)) (Q : Cells n) :
    eligible N r (C :: Q) = if 2 ^ r * #C ≤ N then C :: eligible N r Q else eligible N r Q := by
  simp [eligible, List.filter_cons]

theorem eligible_mapCells (σ : Equiv.Perm (Fin n)) (N r : ℕ) (Q : Cells n) :
    eligible N r (mapCells σ Q) = mapCells σ (eligible N r Q) := by
  induction Q with
  | nil => rfl
  | cons C Q ih =>
    rw [mapCells_cons, eligible_cons, eligible_cons, ih, card_map]
    split_ifs <;> rfl

/-- The eligible cells are the cells of size at most `2^(-r) N`. -/
theorem mem_eligible {N r : ℕ} {Q : Cells n} {C : Finset (Fin n)} :
    C ∈ eligible N r Q ↔ C ∈ Q ∧ 2 ^ r * #C ≤ N := by
  simp [eligible]

theorem eligible_sublist (N r : ℕ) (Q : Cells n) : (eligible N r Q).Sublist Q :=
  List.filter_sublist

/-- The prefix by a size rule is carried by every relabelling. -/
theorem reach_mapCells (σ : Equiv.Perm (Fin n)) (N m : ℕ) (Q : Cells n) (acc : ℕ) :
    reach N m (mapCells σ Q) acc = mapCells σ (reach N m Q acc) := by
  induction Q generalizing acc with
  | nil => rfl
  | cons C Q ih =>
    rw [mapCells_cons, reach, reach, card_map]
    split_ifs
    · rfl
    · rw [mapCells_cons, ih]

private theorem reach_le_aux {N m c : ℕ} {Q : Cells n} (h : ∀ C ∈ Q, m * #C ≤ c) (acc : ℕ) :
    m * (acc + size (reach N m Q acc)) ≤ max (m * acc) (N + c) := by
  induction Q generalizing acc with
  | nil => simp [reach]
  | cons C Cs ih =>
    rw [reach]
    split_ifs with h1
    · simp
    · have h2 := ih (fun D hD => h D (List.mem_cons_of_mem _ hD)) (acc + #C)
      have h3 := h C List.mem_cons_self
      rw [size_cons, ← add_assoc]
      refine h2.trans (max_le ?_ (le_max_right _ _))
      rw [mul_add]
      exact le_trans (by omega) (le_max_right _ _)

/-- The prefix by a size rule is an initial segment. -/
theorem reach_prefix (N m : ℕ) (Q : Cells n) (acc : ℕ) : reach N m Q acc <+: Q := by
  induction Q generalizing acc with
  | nil => simp [reach]
  | cons C Cs ih =>
    rw [reach]
    split_ifs
    · exact List.nil_prefix
    · exact (List.prefix_cons_inj C).2 (ih _)

/-- The prefix reaches the target when the whole list does. -/
theorem le_reach {N m : ℕ} {Q : Cells n} {acc : ℕ} (h : N ≤ m * (acc + size Q)) :
    N ≤ m * (acc + size (reach N m Q acc)) := by
  induction Q generalizing acc with
  | nil => simpa [reach] using h
  | cons C Cs ih =>
    rw [reach]
    split_ifs with h1
    · simpa using h1
    · have h' : N ≤ m * (acc + #C + size Cs) := by
        rw [size_cons, ← add_assoc] at h
        exact h
      rw [size_cons, ← add_assoc]
      exact ih h'

/-- The prefix is the shortest one: every proper initial segment misses the target. -/
theorem reach_shortest {N m : ℕ} {Q S' : Cells n} {acc : ℕ} (h : S' <+: reach N m Q acc)
    (hne : S' ≠ reach N m Q acc) : m * (acc + size S') < N := by
  induction Q generalizing acc S' with
  | nil =>
    rw [reach] at h hne
    exact absurd (List.prefix_nil.1 h) hne
  | cons C Cs ih =>
    rw [reach] at h hne
    split_ifs at h hne with h1
    · exact absurd (List.prefix_nil.1 h) hne
    · cases S' with
      | nil => simpa using not_le.1 h1
      | cons D S'' =>
        rw [List.cons_prefix_cons] at h
        obtain ⟨rfl, h2⟩ := h
        have hne' : S'' ≠ reach N m Cs (acc + #D) := fun hc => hne (by rw [hc])
        have h3 := ih h2 hne'
        rwa [size_cons, ← add_assoc]

/-- The prefix overshoots the target by less than one cell. -/
theorem reach_le {N m c : ℕ} {Q : Cells n} (h : ∀ C ∈ Q, m * #C ≤ c) :
    m * size (reach N m Q 0) ≤ N + c := by
  simpa using reach_le_aux (N := N) h 0

/-- `Prefix` declines exactly on a failed parameter test or on a shortage. -/
theorem prefixCells_eq_none_iff {N h r : ℕ} {Q : Cells n} :
    prefixCells N h r Q = none ↔ ¬ ParamOK N h r ∨ 2 ^ h * supply N r Q < N := by
  unfold prefixCells
  split_ifs with h1
  · simp [h1.1, Nat.not_lt.2 h1.2]
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    by_contra hc
    exact h1 ⟨not_not.1 (not_or.1 hc).1, not_lt.1 (not_or.1 hc).2⟩

/-- def::batch, eq. (batch): a prefix that does not decline is a batch: an initial segment of
the eligible cells with `2^(-h) N ≤ |S| ≤ 2 · 2^(-h) N` and cells of size at most `2^(-r) N`.
(The upper bound is automatic: the last cell has at most `2^(-r) N ≤ 2^(-h) N / 2` vertices.) -/
theorem prefixCells_spec {N h r : ℕ} {Q S : Cells n} (hS : prefixCells N h r Q = some S) :
    ParamOK N h r ∧ S <+: eligible N r Q ∧ N ≤ 2 ^ h * size S ∧ 2 ^ h * size S ≤ 2 * N ∧
      ∀ C ∈ S, 2 ^ r * #C ≤ N := by
  by_cases h1 : ParamOK N h r ∧ N ≤ 2 ^ h * supply N r Q
  · simp only [prefixCells, h1, and_self, ↓reduceIte, Option.some.injEq] at hS
    obtain ⟨hp, hsup⟩ := h1
    subst hS
    have hpre := reach_prefix N (2 ^ h) (eligible N r Q) 0
    have hel : ∀ C ∈ eligible N r Q, 2 ^ r * #C ≤ N := fun C hC => (mem_eligible.1 hC).2
    refine ⟨hp, hpre, ?_, ?_, fun C hC => hel C (hpre.subset hC)⟩
    · simpa using le_reach (acc := 0) (by simpa [supply] using hsup)
    · have hc : ∀ C ∈ eligible N r Q, 2 ^ h * #C ≤ N := fun C hC =>
        le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
          (by have := hp.2.1; omega))) (hel C hC)
      have h2 := reach_le (N := N) hc
      omega
  · simp [prefixCells, h1] at hS

/-- prop::names (invariance), step 3: `Prefix` uses only the sizes of the cells. -/
theorem prefixCells_mapCells (σ : Equiv.Perm (Fin n)) (N h r : ℕ) (Q : Cells n) :
    prefixCells N h r (mapCells σ Q) = (prefixCells N h r Q).map (mapCells σ) := by
  unfold prefixCells
  have hs : supply N r (mapCells σ Q) = supply N r Q := by
    rw [supply, supply, eligible_mapCells, size_mapCells]
  rw [hs, eligible_mapCells, reach_mapCells]
  split_ifs <;> rfl

/-! ### Sending a batch (Algorithm batches, `Send`) -/

/-- The state between two sends: the unused set `U` and the current ordered cells `Q` (the
initial cells, later the word classes of the last send). Earlier colours are forgotten. -/
@[ext] structure State (n : ℕ) where
  /-- The unused vertices. -/
  U : Finset (Fin n)
  /-- The current ordered cells, inside `U`. -/
  Q : Cells n

/-- Relabelling a state. -/
def State.map (σ : Equiv.Perm (Fin n)) (st : State n) : State n :=
  ⟨st.U.map σ.toEmbedding, mapCells σ st.Q⟩

/-- `Send(S)`: retire the vertices of `S`; decline if fewer than `N / 32` unused vertices remain;
the new cells are the ordered word classes of the remaining unused vertices. A receiver with
empty word stays unused without a cell. -/
noncomputable def send (G : Graph n) (N : ℕ) (U : Finset (Fin n)) (S : Cells n) :
    Option (State n) :=
  if N ≤ 32 * #(U \ verts S) then some ⟨U \ verts S, wordClasses G S (U \ verts S)⟩ else none

/-- `Send` declines exactly when fewer than `N / 32` receivers remain. -/
theorem send_eq_none_iff {G : Graph n} {N : ℕ} {U : Finset (Fin n)} {S : Cells n} :
    send G N U S = none ↔ 32 * #(U \ verts S) < N := by
  unfold send
  split_ifs with h1
  · simp [Nat.not_lt.2 h1]
  · simpa using h1

/-- A send that does not decline: the receivers and their ordered word classes. -/
theorem send_eq_some_iff {G : Graph n} {N : ℕ} {U : Finset (Fin n)} {S : Cells n}
    {st : State n} : send G N U S = some st ↔
      N ≤ 32 * #(U \ verts S) ∧ st.U = U \ verts S ∧ st.Q = wordClasses G S (U \ verts S) := by
  unfold send
  split_ifs with h1
  · simp only [Option.some.injEq, h1, true_and]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h3⟩
      exact State.ext h2.symm h3.symm
  · simp [h1]

/-- Locality of a send: it reads only the pairs between the batch and the remaining receivers. -/
theorem send_congr {G G' : Graph n} {N : ℕ} {U : Finset (Fin n)} {S : Cells n}
    (h : ∀ y ∈ U \ verts S, ∀ x ∈ verts S, (G.Adj y x ↔ G'.Adj y x)) :
    send G N U S = send G' N U S := by
  unfold send
  rw [wordClasses_congr h]

/-- prop::names (invariance), step 4: a send is carried by every relabelling. -/
theorem send_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (N : ℕ) (U : Finset (Fin n))
    (S : Cells n) :
    send (σ • G) N (U.map σ.toEmbedding) (mapCells σ S) = (send G N U S).map (State.map σ) := by
  unfold send
  have h1 : U.map σ.toEmbedding \ verts (mapCells σ S) = (U \ verts S).map σ.toEmbedding := by
    ext v
    simp only [verts_mapCells, mem_sdiff, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      exact ⟨u, ⟨hu, fun hc => h ⟨u, hc, rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rintro ⟨w, hw, hwu⟩
      exact h (σ.injective hwu ▸ hw)
  rw [h1, card_map, wordClasses_smul]
  split_ifs <;> rfl

end GraphLinear.Naming
