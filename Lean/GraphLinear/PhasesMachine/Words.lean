import GraphLinear.DriverV2.Log
import GraphLinear.Phases.Sides

/-!
# The words of the log of the phases

The log of the phases is the list `phaseWords (b n) D`, the part of `DriverV2.dataWords` after
the flag and the sizes of `J`: for every phase `i < b n` the turn words `turnWords D i`, that is
`u_i`, `h_i`, the number of components of `E_i` and their orders in increasing order. The
machine writes them into an array of `logCap n` cells (`Wrote`) and compares them with the
reference log at the same position (`At`). The words are self-delimiting: equal words are
equal compared data (`dataWords_eq_iff`) and give the tests of `Phases.PassAct`,
`Phases.PassHist` (`passAct_of_turnWords`, `passHist_of_turnWords`, `at_act_iff`,
`at_turnWords_iff`). `WordLinks` states that the log fits its array.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Phases Scales Input
open scoped Classical

variable {n : ℕ}

/-- The words of phase `i`. -/
noncomputable def turnWords (D : RunData) (i : ℕ) : List ℕ :=
  (D.act i).1 :: (D.act i).2 :: Multiset.card (D.hist i) :: (D.hist i).sort (· ≤ ·)

/-- The words of the phases `0, …, B - 1`. -/
noncomputable def phaseWords (B : ℕ) (D : RunData) : List ℕ :=
  (List.range B).flatMap (turnWords D)

/-- The words of the data are the flag, the sizes of `J` and the phase words. -/
theorem dataWords_some (D : RunData) :
    DriverV2.dataWords n (some D) = 1 :: D.size.1 :: D.size.2 :: phaseWords (b n) D := rfl

/-- The capacity of the log array: `3` words per phase and at most `2 n` component orders in
all. -/
def logCap (n : ℕ) : ℕ := 3 * b n + 2 * n + 1

/-- The words `W` stand at the position `p` of the list `L`. -/
def At (L : List ℕ) (p : ℕ) (W : List ℕ) : Prop := W <+: L.drop p

/-- The phase words of `i + 1` phases. -/
theorem phaseWords_succ (D : RunData) (i : ℕ) :
    phaseWords (i + 1) D = phaseWords i D ++ turnWords D i := by
  simp [phaseWords, List.range_succ, List.flatMap_append]

/-- The words `W` are written into the log at `pos`: every prefix of length `pos` is extended by
`W`. -/
def Wrote (σ τ : HState) (d pos : ℕ) (W : List ℕ) : Prop :=
  ∀ P : List ℕ, P.length = pos → P <+: σ.arr (d + 100) → P ++ W <+: τ.arr (d + 100)

/-- The words written at `pos` stand at `pos`. -/
theorem at_of_wrote {σ τ : HState} {d pos : ℕ} {W P : List ℕ} (h : Wrote σ τ d pos W)
    (hP : P.length = pos) (hp : P <+: σ.arr (d + 100)) : At (τ.arr (d + 100)) pos W := by
  obtain ⟨r, hr⟩ := h P hP hp
  refine ⟨r, ?_⟩
  rw [← hr, List.append_assoc, List.drop_left' hP]

/-- The data of the phases. -/
theorem act_phaseData {DX : RunData} {A : Mat n} {s₀ : State n}
    (hDX : DX = phaseData DX.size A s₀) (i : ℕ) :
    DX.act i = (#(actAt A s₀ i), onesOn A (actAt A s₀ i)) := by
  rw [hDX]; rfl

theorem hist_phaseData {DX : RunData} {A : Mat n} {s₀ : State n}
    (hDX : DX = phaseData DX.size A s₀) (i : ℕ) : DX.hist i = histAt A s₀ i := by
  rw [hDX]; rfl

/-- The data of the phases of `X` on a successful naming. -/
theorem dataOf_eq {X : Graph n} {I : Residual.Input n} (hI : Naming.sides X = some I)
    {DX : RunData} (hDX : dataOf sidesRule X = some DX) :
    DX = phaseData DX.size (matOf X I) (stateOf X I) := by
  have h := dataOf_of_sides sidesRule (G := X) hI
  rw [hDX] at h
  cases h
  rfl

theorem two_pow_lt_of_lt_b {i : ℕ} (hi : i < b n) : 2 ^ i < n + 2 :=
  (Nat.pow_le_pow_right (by norm_num) (by omega)).trans_lt (two_pow_b_sub_one_lt n)

theorem length_phaseWords_mono (D : RunData) {i B : ℕ} (h : i ≤ B) :
    (phaseWords i D).length ≤ (phaseWords B D).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [phaseWords_succ, List.length_append]; omega

/-- `b n ≤ n + 1`. -/
theorem b_le_succ (n : ℕ) : b n ≤ n + 1 :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

theorem logCap_le (n : ℕ) : logCap n ≤ 5 * n + 4 := by
  have := b_le_succ n
  unfold logCap
  omega

/-- Equal turn words are equal pairs `(u_i, h_i)` and equal histograms. -/
theorem eq_of_turnWords_eq {D D' : RunData} {i : ℕ} (h : turnWords D i = turnWords D' i) :
    D.act i = D'.act i ∧ D.hist i = D'.hist i := by
  unfold turnWords at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨Prod.ext h1 h2, ?_⟩
  rw [← Multiset.sort_eq (D.hist i) (· ≤ ·), h4, Multiset.sort_eq]

/-- Equal turn words before phase `i` give equal phase words of `i` phases. -/
theorem phaseWords_congr {D D' : RunData} {i : ℕ}
    (h : ∀ i' < i, turnWords D i' = turnWords D' i') : phaseWords i D = phaseWords i D' := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [phaseWords_succ, phaseWords_succ, ih fun i' hi' => h i' (by omega), h i (by omega)]

/-- The phase words of fewer phases are a prefix. -/
theorem phaseWords_prefix (D : RunData) {i B : ℕ} (h : i ≤ B) :
    phaseWords i D <+: phaseWords B D := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [phaseWords_succ]; exact ih.trans (List.prefix_append _ _)

/-- The turn words of phase `i < B` stand after the phase words of `i` phases. -/
theorem turnWords_at {D : RunData} {B i : ℕ} (hi : i < B) {L : List ℕ}
    (hL : phaseWords B D <+: L) : ∃ r, L.drop (phaseWords i D).length = turnWords D i ++ r := by
  have h := (phaseWords_prefix D (show i + 1 ≤ B by omega)).trans hL
  rw [phaseWords_succ] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← hr, List.append_assoc, List.drop_left]

/-- Equal turn words before phase `i` and equal pairs `(u_i, h_i)` give `Phases.PassAct`. -/
theorem passAct_of_turnWords {D D' : RunData} {A : Mat n} {s₀ : State n} {i : ℕ}
    (hD : D' = phaseData D'.size A s₀) (h : ∀ i' < i, turnWords D i' = turnWords D' i')
    (hi : D.act i = D'.act i) : PassAct D A s₀ i := by
  refine ⟨fun i' hi' => ?_, fun i' hi' => ?_⟩
  · rcases Nat.lt_or_eq_of_le hi' with h' | rfl
    · rw [(eq_of_turnWords_eq (h i' h')).1, act_phaseData hD]
    · rw [hi, act_phaseData hD]
  · rw [(eq_of_turnWords_eq (h i' hi')).2, hist_phaseData hD]

/-- Equal turn words up to phase `i` give `Phases.PassHist`. -/
theorem passHist_of_turnWords {D D' : RunData} {A : Mat n} {s₀ : State n} {i : ℕ}
    (hD : D' = phaseData D'.size A s₀) (h : ∀ i' ≤ i, turnWords D i' = turnWords D' i') :
    PassHist D A s₀ i :=
  ⟨passAct_of_turnWords hD (fun i' hi' => h i' hi'.le) (eq_of_turnWords_eq (h i le_rfl)).1, by
    rw [(eq_of_turnWords_eq (h i le_rfl)).2, hist_phaseData hD]⟩

/-- After equal turn words before phase `i`, the pair `(u_i, h_i)` of a second run stands at the
current position of the reference words exactly when it is the reference pair. -/
theorem at_act_iff {DX DG : RunData} {B i : ℕ} (hi : i < B) (L : List ℕ)
    (hL : phaseWords B DG <+: L) (hag : ∀ i' < i, turnWords DX i' = turnWords DG i') :
    At L (phaseWords i DX).length [(DX.act i).1, (DX.act i).2] ↔ DX.act i = DG.act i := by
  obtain ⟨r, hr⟩ := turnWords_at hi hL
  rw [At, phaseWords_congr hag, hr, turnWords]
  simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true]
  exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨by rw [h], by rw [h]⟩⟩

/-- After equal turn words before phase `i`, the turn words of phase `i` of a second run stand at
the current position of the reference words exactly when they are the reference turn words (the
count of the histogram fixes the length of the sorted orders). -/
theorem at_turnWords_iff {DX DG : RunData} {B i : ℕ} (hi : i < B) (L : List ℕ)
    (hL : phaseWords B DG <+: L) (hag : ∀ i' < i, turnWords DX i' = turnWords DG i') :
    (At L (phaseWords i DX).length [(DX.act i).1, (DX.act i).2] ∧
      At L ((phaseWords i DX).length + 2)
        (Multiset.card (DX.hist i) :: (DX.hist i).sort (· ≤ ·))) ↔
      turnWords DX i = turnWords DG i := by
  obtain ⟨r, hr⟩ := turnWords_at hi hL
  have hd : L.drop ((phaseWords i DX).length + 2) =
      Multiset.card (DG.hist i) :: (DG.hist i).sort (· ≤ ·) ++ r := by
    rw [← List.drop_drop, phaseWords_congr hag, hr, turnWords]
    simp
  rw [At, At, hd, phaseWords_congr hag, hr, turnWords, turnWords]
  simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true,
    List.cons.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    have hl : ((DX.hist i).sort (· ≤ ·)).length = ((DG.hist i).sort (· ≤ ·)).length := by
      rw [Multiset.length_sort, Multiset.length_sort, h3]
    exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h4
      (List.prefix_append _ _) hl.le) hl
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, by rw [h4]; exact List.prefix_append _ _⟩

/-- Equal phase words are equal turn words of every phase (the turn words are
self-delimiting). -/
theorem turnWords_eq_of_phaseWords_eq {D D' : RunData} {B : ℕ}
    (h : phaseWords B D = phaseWords B D') : ∀ i < B, turnWords D i = turnWords D' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hag : ∀ i' < i, turnWords D i' = turnWords D' i' := fun i' hi' => ih i' hi' (by omega)
    obtain ⟨r, hr⟩ := turnWords_at hi (List.prefix_refl (phaseWords B D))
    refine (at_turnWords_iff hi (phaseWords B D) (by rw [h]) hag).1 ⟨?_, ?_⟩
    · rw [At, hr, turnWords]; simp
    · rw [At, ← List.drop_drop, hr, turnWords]; simp

/-- Equal words of the data are equal data of the naming and equal turn words of every phase.
-/
theorem dataWords_eq_iff (X Y : Graph n) :
    DriverV2.dataWords n (dataOf sidesRule X) = DriverV2.dataWords n (dataOf sidesRule Y) ↔
      Naming.sidesData X = Naming.sidesData Y ∧ ∀ DX DY, dataOf sidesRule X = some DX →
        dataOf sidesRule Y = some DY → ∀ i < b n, turnWords DX i = turnWords DY i := by
  rw [← map_size_dataOf_sidesRule X, ← map_size_dataOf_sidesRule Y]
  rcases dataOf sidesRule X with _ | DX <;> rcases dataOf sidesRule Y with _ | DY
  · simp [DriverV2.dataWords]
  · simp [DriverV2.dataWords]
  · simp [DriverV2.dataWords]
  · rw [dataWords_some, dataWords_some]
    simp only [List.cons.injEq, Option.map_some, Option.some.injEq, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Prod.ext h1 h2, fun _ _ e1 e2 => by
        cases e1; cases e2; exact turnWords_eq_of_phaseWords_eq h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], by rw [h1], phaseWords_congr (h2 DX DY rfl rfl)⟩

/-- **The capacity of the log** (components def::phases): the log fits its array, at most `3`
words per phase and at most `2 |V|` component orders in all (the removed components are
disjoint, the surviving ones of phase `i` have more than `2^(i+1)` points each). -/
structure WordLinks : Prop where
  length_phaseWords_le : ∀ {n : ℕ} (X : Graph n) {D : RunData},
    dataOf sidesRule X = some D → (phaseWords (b n) D).length ≤ logCap n

end GraphLinear.PhasesMachine
