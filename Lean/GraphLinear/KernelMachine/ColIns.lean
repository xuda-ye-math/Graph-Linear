import GraphLinear.KernelMachine.ColFacts
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Arrays

/-!
# The kernel procedure on the machine: the two least ranks arriving at a vertex

The machine keeps the two least entries `s` of the ranks seen so far in three variables of the
stage `colours`: their number in `1821` and the entries in `1822` and `1823` (`0` where there is
none). `insP` inserts the rank in `1820` (`ins_wp`): the new entries are
`(s.orderedInsert r).take 2`, which are the two least entries of the ranks seen with `r`
(`top2_append`).
-/

namespace GraphLinear.KernelMachine.ColIns

open Structured Machine

variable {w : ℕ}

/-- The two least entries of a list of numbers, in increasing order. -/
def top2 (l : List ℕ) : List ℕ := ((l : Multiset ℕ).sort (· ≤ ·)).take 2

theorem length_top2_le (l : List ℕ) : (top2 l).length ≤ 2 := by
  simp [top2]

/-- **One more entry**: the two least entries of `l ++ [r]`. -/
theorem top2_append (l : List ℕ) (r : ℕ) :
    top2 (l ++ [r]) = ((top2 l).orderedInsert (· ≤ ·) r).take 2 := by
  unfold top2
  rw [ColFacts.take_orderedInsert, ← ColFacts.sort_cons, ← Multiset.coe_add,
    Multiset.coe_singleton, add_comm, Multiset.singleton_add]

/-- **Insert the rank in `1820`** into the two least entries kept in `1821, 1822, 1823`; the
variable `1829` holds `0`. -/
def insP (t : ℕ) : Stmt :=
  .ite (t + 1821)
    (.seq (.alu .eq (t + 1824) (t + 1821) (t + 4)) <|
      .ite (t + 1824)
        (.seq (.alu .lt (t + 1824) (t + 1820) (t + 1822)) <|
          .seq (.ite (t + 1824)
              (.seq (.alu .add (t + 1823) (t + 1822) (t + 1829))
                (.alu .add (t + 1822) (t + 1820) (t + 1829)))
              (.alu .add (t + 1823) (t + 1820) (t + 1829)))
            (.alu .add (t + 1821) (t + 1821) (t + 4)))
        (.seq (.alu .lt (t + 1824) (t + 1820) (t + 1822)) <|
          .ite (t + 1824)
            (.seq (.alu .add (t + 1823) (t + 1822) (t + 1829))
              (.alu .add (t + 1822) (t + 1820) (t + 1829)))
            (.seq (.alu .lt (t + 1824) (t + 1820) (t + 1823)) <|
              .ite (t + 1824) (.alu .add (t + 1823) (t + 1820) (t + 1829)) .skip)))
    (.seq (.alu .add (t + 1822) (t + 1820) (t + 1829)) (.alu .add (t + 1821) (t + 1829) (t + 4)))

/-- The variables of `insP`. -/
theorem insP_assigns {t x : ℕ} (h : (insP t).Assigns x) : t + 1821 ≤ x ∧ x ≤ t + 1824 := by
  simp only [insP, Stmt.Assigns, or_false] at h
  omega

theorem insP_writes {t B : ℕ} : ¬ (insP t).Writes B := by
  simp [insP, Stmt.Writes]

/-- Closes the goals left by the insertion: words, and the entries after the insertion. -/
local macro "ins_fin" : tactic =>
  `(tactic| first | omega |
    ((try simp [List.orderedInsert]) <;> (try split_ifs) <;> (try simp_all) <;> omega))

/-- The entries kept: their number and the two entries. -/
def Kept (t : ℕ) (s : List ℕ) (ρ : HState) : Prop :=
  ρ.var (t + 1821) = s.length ∧ ρ.var (t + 1822) = s.getD 0 0 ∧ ρ.var (t + 1823) = s.getD 1 0

/-- **The insertion of a rank.** -/
theorem ins_wp {t : ℕ} {ρ : HState} {s : List ℕ} {r : ℕ} (hs : s.length ≤ 2) (hk : Kept t s ρ)
    (hr : ρ.var (t + 1820) = r) (hz : ρ.var (t + 1829) = 0) (hone : ρ.var (t + 4) = 1)
    (hw : r + 3 < 2 ^ w) (hsw : ∀ y ∈ s, y < 2 ^ w) (hso : s.Pairwise (· ≤ ·)) :
    WP w (insP t) (fun c ρ' => c ≤ 9 ∧ Kept t ((s.orderedInsert (· ≤ ·) r).take 2) ρ') ρ := by
  obtain ⟨hc, h1, h2⟩ := hk
  match s, hs with
  | [], _ =>
    simp only [List.length_nil, List.getD_nil] at hc h1 h2
    wp_simp [insP, hc, hz, hr, hone]
    and_intros
    all_goals first | omega | simp [h2]
  | [x], _ =>
    have hx := hsw x (by simp)
    simp only [List.length_singleton, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil] at hc h1 h2
    by_cases hrx : r < x
    · wp_simp [insP, hc, hz, hr, hone, h1, hrx]
      and_intros
      all_goals ins_fin
    · wp_simp [insP, hc, hz, hr, hone, h1, hrx]
      and_intros
      all_goals ins_fin
  | [x, y], _ =>
    have hx := hsw x (by simp)
    have hy := hsw y (by simp)
    have hxy : x ≤ y := by simpa using hso
    simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceAdd] at hc h1 h2
    by_cases hrx : r < x
    · wp_simp [insP, hc, hz, hr, hone, h1, h2, hrx]
      and_intros
      all_goals ins_fin
    · by_cases hry : r < y
      · wp_simp [insP, hc, hz, hr, hone, h1, h2, hrx, hry]
        and_intros
        all_goals ins_fin
      · wp_simp [insP, hc, hz, hr, hone, h1, h2, hrx, hry]
        and_intros
        all_goals ins_fin

end GraphLinear.KernelMachine.ColIns
