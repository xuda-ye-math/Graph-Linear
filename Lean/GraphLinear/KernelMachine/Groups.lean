import GraphLinear.Routines.ListFamily

/-!
# Groups of equal keys in a sorted list

A list `srt` of items is read position by position; the item at the position `p` is `sj p`,
its key `kq p`, and the items with `st ≠ 0` carry the values `f`. A group is a maximal run of
positions with equal keys. The pass over the positions that the stage `records` makes needs:

* `startAt q`: the first position of the run of `q` (computed forward), `cntAt p` the number of
  carrying positions before `p`, `gsAt q = cntAt (startAt q)`;
* `seg a b`: the values carried at the positions `a, …, b - 1`;
* `fam A`: the family of lists with, at the last position `q` of every run (`IsEnd`), the values
  of the run, the empty list at the other positions and one more empty list at the end; its
  offsets are `offTab` (`offs_fam`) and its concatenation is `seg 0 A` (`flatten_fam`).

When the keys are nondecreasing along the positions, the run of a last position `q` consists of
all positions with the key of `q` (`kq_eq_iff`), so its list collects all carried values of that
key (`seg_eq_filter`), and it is sorted when the values are nondecreasing inside runs
(`pairwise_seg`).
-/

namespace GraphLinear.KernelMachine.Groups

open Routines

variable {β : Type*} [LinearOrder β] (srt : List ℕ) (κ : ℕ → β) (st f : ℕ → ℕ)

/-- The item at a position. -/
def sj (p : ℕ) : ℕ := srt[p]?.getD 0

/-- The key at a position. -/
def kq (p : ℕ) : β := κ (sj srt p)

/-- The number of carrying positions before `p`. -/
def cntAt (p : ℕ) : ℕ := ((List.range' 0 p).filter fun q => st (sj srt q) ≠ 0).length

/-- The values carried at the positions `a, …, b - 1`. -/
def seg (a b : ℕ) : List ℕ :=
  ((List.range' a (b - a)).filter fun q => st (sj srt q) ≠ 0).map fun q => f (sj srt q)

/-- The first position of the run of `q`. -/
def startAt : ℕ → ℕ
  | 0 => 0
  | q + 1 => if kq srt κ (q + 1) = kq srt κ q then startAt q else q + 1

/-- The number of carrying positions before the run of `q`. -/
def gsAt (q : ℕ) : ℕ := cntAt srt st (startAt srt κ q)

/-- The position `q` is the last of its run among the positions below `A`. -/
def IsEnd (A q : ℕ) : Prop := q + 1 = A ∨ kq srt κ (q + 1) ≠ kq srt κ q

instance (A q : ℕ) : Decidable (IsEnd srt κ A q) := by unfold IsEnd; infer_instance

/-- The list at the position `q`. -/
def famAt (A q : ℕ) : List ℕ :=
  if IsEnd srt κ A q then seg srt st f (startAt srt κ q) (q + 1) else []

/-- The family of the runs: the values of every run at its last position, and one more empty
list. -/
def fam (A : ℕ) : List (List ℕ) := (List.range A).map (famAt srt κ st f A) ++ [[]]

/-- The offsets of the family. -/
def offTab (A q : ℕ) : ℕ := if q < A then gsAt srt κ st q else cntAt srt st A

/-! ### Counting -/

theorem cntAt_succ (p : ℕ) :
    cntAt srt st (p + 1) = cntAt srt st p + if st (sj srt p) ≠ 0 then 1 else 0 := by
  unfold cntAt
  rw [List.range'_1_concat, List.filter_append, List.length_append]
  by_cases h : st (sj srt p) ≠ 0 <;> simp [h]

theorem cntAt_mono {p p' : ℕ} (h : p ≤ p') : cntAt srt st p ≤ cntAt srt st p' := by
  induction p' with
  | zero => obtain rfl : p = 0 := by omega
            exact le_rfl
  | succ p' ih =>
    rcases Nat.lt_or_ge p (p' + 1) with h' | h'
    · rw [cntAt_succ]; have := ih (by omega); omega
    · obtain rfl : p = p' + 1 := by omega
      exact le_rfl

theorem seg_append {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg srt st f a b ++ seg srt st f b c = seg srt st f a c := by
  unfold seg
  rw [← List.map_append, ← List.filter_append, show c - a = (b - a) + (c - b) by omega,
    ← List.range'_append_1, show a + (b - a) = b by omega]

theorem seg_succ (p : ℕ) {a : ℕ} (ha : a ≤ p) :
    seg srt st f a (p + 1) =
      seg srt st f a p ++ if st (sj srt p) ≠ 0 then [f (sj srt p)] else [] := by
  rw [← seg_append srt st f ha (Nat.le_succ p)]
  congr 1
  unfold seg
  rw [show p + 1 - p = 1 by omega]
  by_cases h : st (sj srt p) ≠ 0 <;> simp [h]

theorem length_seg {a b : ℕ} (hab : a ≤ b) :
    (seg srt st f a b).length = cntAt srt st b - cntAt srt st a := by
  have e := congrArg List.length (seg_append srt st f (Nat.zero_le a) hab)
  have e0 : ∀ b, (seg srt st f 0 b).length = cntAt srt st b := fun b => by
    simp [seg, cntAt]
  rw [List.length_append, e0, e0] at e
  omega

/-! ### Runs -/

theorem startAt_le : ∀ q, startAt srt κ q ≤ q
  | 0 => le_rfl
  | q + 1 => by
    rw [startAt]
    split_ifs
    · exact (startAt_le q).trans (Nat.le_succ q)
    · exact le_rfl

theorem startAt_succ_of_ne {q : ℕ} (h : kq srt κ (q + 1) ≠ kq srt κ q) :
    startAt srt κ (q + 1) = q + 1 := by
  simp [startAt, h]

theorem startAt_succ_of_eq {q : ℕ} (h : kq srt κ (q + 1) = kq srt κ q) :
    startAt srt κ (q + 1) = startAt srt κ q := by
  simp [startAt, h]

theorem gsAt_le (q : ℕ) : gsAt srt κ st q ≤ cntAt srt st (q + 1) :=
  cntAt_mono srt st ((startAt_le srt κ q).trans (Nat.le_succ q))

/-- The positions of a run have its key. -/
theorem kq_of_startAt_le : ∀ q p, startAt srt κ q ≤ p → p ≤ q → kq srt κ p = kq srt κ q
  | 0, p, _, h => by obtain rfl : p = 0 := by omega
                     rfl
  | q + 1, p, h₁, h₂ => by
    by_cases e : kq srt κ (q + 1) = kq srt κ q
    · rw [startAt_succ_of_eq srt κ e] at h₁
      rcases Nat.lt_or_ge p (q + 1) with h | h
      · exact (kq_of_startAt_le q p h₁ (by omega)).trans e.symm
      · obtain rfl : p = q + 1 := by omega
        rfl
    · rw [startAt_succ_of_ne srt κ e] at h₁
      obtain rfl : p = q + 1 := by omega
      rfl

/-- A run starts at the position `0` or after a change of the key. -/
theorem startAt_start : ∀ q, startAt srt κ q = 0 ∨
    kq srt κ (startAt srt κ q - 1) ≠ kq srt κ (startAt srt κ q)
  | 0 => Or.inl rfl
  | q + 1 => by
    by_cases e : kq srt κ (q + 1) = kq srt κ q
    · rw [startAt_succ_of_eq srt κ e]
      exact startAt_start q
    · rw [startAt_succ_of_ne srt κ e]
      exact Or.inr (by simpa using Ne.symm e)

/-! ### The family -/

theorem length_fam (A : ℕ) : (fam srt κ st f A).length = A + 1 := by simp [fam]

theorem getD_fam_lt {A q : ℕ} (hq : q < A) :
    (fam srt κ st f A).getD q [] = famAt srt κ st f A q := by
  rw [fam, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa)]
  simp

theorem getD_fam_self (A : ℕ) : (fam srt κ st f A).getD A [] = [] := by
  rw [fam, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

theorem len_famAt {A q : ℕ} :
    (famAt srt κ st f A q).length =
      if IsEnd srt κ A q then cntAt srt st (q + 1) - gsAt srt κ st q else 0 := by
  unfold famAt
  split_ifs
  · rw [length_seg srt st f ((startAt_le srt κ q).trans (Nat.le_succ q))]
    rfl
  · rfl

/-- **The offsets of the family.** -/
theorem offs_fam (A : ℕ) : ∀ q ≤ A + 1, offs (fam srt κ st f A) q = offTab srt κ st A q
  | 0, _ => by
    simp only [offs, List.take_zero, List.sum_nil, offTab]
    split_ifs
    · simp [gsAt, startAt, cntAt]
    · simp [cntAt, show A = 0 by omega]
  | q + 1, hq => by
    rw [offs_succ (by rw [length_fam]; omega), offs_fam A q (by omega), len]
    rcases Nat.lt_or_ge q A with h | h
    · rw [getD_fam_lt srt κ st f h, len_famAt srt κ st f]
      have hle := gsAt_le srt κ st q
      by_cases hA : q + 1 = A
      · have hE : IsEnd srt κ A q := Or.inl hA
        simp only [offTab, hE, h, ↓reduceIte, show ¬ q + 1 < A by omega]
        subst hA
        omega
      · by_cases e : kq srt κ (q + 1) = kq srt κ q
        · have hn : ¬ IsEnd srt κ A q := by rintro (h' | h') <;> contradiction
          simp only [offTab, hn, h, ↓reduceIte, show q + 1 < A by omega, Nat.add_zero, gsAt,
            startAt_succ_of_eq srt κ e]
        · have hE : IsEnd srt κ A q := Or.inr e
          simp only [offTab, hE, h, ↓reduceIte, show q + 1 < A by omega]
          simp only [gsAt, startAt_succ_of_ne srt κ e] at hle ⊢
          omega
    · obtain rfl : q = A := by omega
      rw [getD_fam_self]
      simp [offTab]

/-- The concatenation of the first lists of the family. -/
theorem flatten_take_fam (A : ℕ) : ∀ q ≤ A,
    ((List.range q).map (famAt srt κ st f A)).flatten =
      seg srt st f 0 (if q < A then startAt srt κ q else A)
  | 0, _ => by
    split_ifs
    · simp [seg, startAt]
    · simp [seg, show A = 0 by omega]
  | q + 1, hq => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_take_fam A q (by omega)]
    simp only [show q < A by omega, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    unfold famAt
    have hs := (startAt_le srt κ q).trans (Nat.le_succ q)
    by_cases hA : q + 1 = A
    · have hE : IsEnd srt κ A q := Or.inl hA
      simp only [hE, ↓reduceIte, show ¬ q + 1 < A by omega]
      rw [seg_append srt st f (Nat.zero_le _) hs]
      exact congrArg (seg srt st f 0) (by omega)
    · simp only [show q + 1 < A by omega, ↓reduceIte]
      by_cases e : kq srt κ (q + 1) = kq srt κ q
      · have hn : ¬ IsEnd srt κ A q := by rintro (h' | h') <;> contradiction
        simp only [hn, ↓reduceIte, startAt_succ_of_eq srt κ e, List.append_nil]
      · have hE : IsEnd srt κ A q := Or.inr e
        simp only [hE, ↓reduceIte, startAt_succ_of_ne srt κ e]
        rw [seg_append srt st f (Nat.zero_le _) hs]

/-- **The concatenation of the family** is the list of all carried values. -/
theorem flatten_fam (A : ℕ) : (fam srt κ st f A).flatten = seg srt st f 0 A := by
  rw [fam, List.flatten_append, flatten_take_fam srt κ st f A A le_rfl]
  simp

/-- Every position lies in a run that ends below `A`. -/
theorem exists_isEnd {A : ℕ} : ∀ k p, p + k + 1 = A →
    ∃ q, p ≤ q ∧ q < A ∧ IsEnd srt κ A q ∧ kq srt κ q = kq srt κ p
  | 0, p, h => ⟨p, le_rfl, (by omega : p < A), Or.inl (by omega), rfl⟩
  | k + 1, p, h => by
    by_cases he : IsEnd srt κ A p
    · exact ⟨p, le_rfl, (by omega : p < A), he, rfl⟩
    · have e : kq srt κ (p + 1) = kq srt κ p := by
        by_contra h'
        exact he (Or.inr h')
      obtain ⟨q, h₁, h₂, h₃, h₄⟩ := exists_isEnd (A := A) k (p + 1) (by omega)
      exact ⟨q, by omega, h₂, h₃, h₄.trans e⟩

/-! ### Sorted keys -/

section Sorted

variable {srt κ} {A : ℕ}
  (hmono : ∀ p p', p ≤ p' → p' < A → kq srt κ p ≤ kq srt κ p')
include hmono

/-- Before its run every position has a smaller key. -/
theorem kq_lt_of_lt_startAt {q p : ℕ} (hq : q < A) (hp : p < startAt srt κ q) :
    kq srt κ p < kq srt κ q := by
  rcases startAt_start srt κ q with h | h
  · omega
  · have hs := startAt_le srt κ q
    have h1 := hmono p (startAt srt κ q - 1) (by omega) (by omega)
    have h2 := hmono (startAt srt κ q - 1) (startAt srt κ q) (by omega) (by omega)
    rw [← kq_of_startAt_le srt κ q (startAt srt κ q) le_rfl hs]
    exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 h)

/-- After the last position of a run every position has a larger key. -/
theorem kq_lt_of_isEnd {q p : ℕ} (he : IsEnd srt κ A q) (hqp : q < p) (hp : p < A) :
    kq srt κ q < kq srt κ p := by
  rcases he with h | h
  · omega
  · exact lt_of_lt_of_le (lt_of_le_of_ne (hmono q (q + 1) (by omega) (by omega)) (Ne.symm h))
      (hmono (q + 1) p (by omega) hp)

/-- **A run consists of the positions with its key.** -/
theorem kq_eq_iff {q p : ℕ} (hq : q < A) (he : IsEnd srt κ A q) (hp : p < A) :
    kq srt κ p = kq srt κ q ↔ startAt srt κ q ≤ p ∧ p ≤ q := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h'
      exact absurd h (ne_of_lt (kq_lt_of_lt_startAt hmono hq (by omega)))
    · by_contra h'
      exact absurd h.symm (ne_of_lt (kq_lt_of_isEnd hmono he (by omega) hp))
  · rintro ⟨h₁, h₂⟩
    exact kq_of_startAt_le srt κ q p h₁ h₂

/-- **The list of a run** collects the carried values at all positions with its key. -/
theorem seg_eq_filter {q : ℕ} (hq : q < A) (he : IsEnd srt κ A q) :
    seg srt st f (startAt srt κ q) (q + 1) =
      ((List.range' 0 A).filter fun p => kq srt κ p = kq srt κ q ∧ st (sj srt p) ≠ 0).map
        fun p => f (sj srt p) := by
  have hs := startAt_le srt κ q
  set s := startAt srt κ q with hsdef
  have e2 : List.range' s (q + 1 - s) ++ List.range' (q + 1) (A - (q + 1)) =
      List.range' s (A - s) := by
    have := @List.range'_append_1 s (q + 1 - s) (A - (q + 1))
    rwa [show s + (q + 1 - s) = q + 1 by omega,
      show q + 1 - s + (A - (q + 1)) = A - s by omega] at this
  have e1 : List.range' 0 s ++ List.range' s (A - s) = List.range' 0 A := by
    have := @List.range'_append_1 0 s (A - s)
    rwa [Nat.zero_add, show s + (A - s) = A by omega] at this
  have h1 : (List.range' 0 s).filter
      (fun p => kq srt κ p = kq srt κ q ∧ st (sj srt p) ≠ 0) = [] :=
    List.filter_eq_nil_iff.2 fun p hp => by
      rw [List.mem_range'_1] at hp
      simp only [decide_eq_true_eq, not_and]
      intro h
      exact absurd h (ne_of_lt (kq_lt_of_lt_startAt hmono hq (by omega)))
  have h3 : (List.range' (q + 1) (A - (q + 1))).filter
      (fun p => kq srt κ p = kq srt κ q ∧ st (sj srt p) ≠ 0) = [] :=
    List.filter_eq_nil_iff.2 fun p hp => by
      rw [List.mem_range'_1] at hp
      simp only [decide_eq_true_eq, not_and]
      intro h
      exact absurd h (ne_of_gt (kq_lt_of_isEnd hmono he (by omega) (by omega)))
  rw [← e1, ← e2, List.filter_append, List.filter_append, h1, h3, List.nil_append,
    List.append_nil, seg]
  congr 1
  refine List.filter_congr fun p hp => ?_
  rw [List.mem_range'_1] at hp
  simp [kq_of_startAt_le srt κ q p (by omega) (by omega)]

omit hmono in
/-- **The list of a run is sorted** when the values are nondecreasing inside runs. -/
theorem pairwise_seg {q : ℕ} (hq : q < A)
    (hsec : ∀ p p', p ≤ p' → p' < A → kq srt κ p = kq srt κ p' →
      f (sj srt p) ≤ f (sj srt p')) :
    (seg srt st f (startAt srt κ q) (q + 1)).Pairwise (· ≤ ·) := by
  have hs := startAt_le srt κ q
  unfold seg
  refine List.Pairwise.map _ (fun p p' h => h) ((List.pairwise_lt_range' (s := startAt srt κ q)
    (n := q + 1 - startAt srt κ q)).filter _ |>.imp_of_mem fun {p p'} hp hp' hlt => ?_)
  rw [List.mem_filter, List.mem_range'_1] at hp hp'
  exact hsec p p' hlt.le (by omega)
    ((kq_of_startAt_le srt κ q p (by omega) (by omega)).trans
      (kq_of_startAt_le srt κ q p' (by omega) (by omega)).symm)

end Sorted

end GraphLinear.KernelMachine.Groups
