import GraphLinear.Trials.RowCond

/-!
# Sequential bounds for a finite family of rows

The sequential lower tail `seq_lower_tail` and the sequential product bound `seq_prod_le` in the
form for events indexed by a finite set, each with a conditional bound given the trials outside
its own row, no event depending on the row of another (propagation lem::renew step R6,
prop::names): `seq_lower_tail_finset`, `seq_prod_le_fin`.
-/

namespace GraphLinear

open Finset
open scoped Classical

namespace Trials

open Random Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The sequential lower tail for a finite family of rows** (lem::renew step R6,
prop::names step N7; the library's `seq_lower_tail` with the rows indexed by a finite set):
if every event `Ev a`, `a ∈ T`, has conditional weight at least `q` given the trials outside
its row `Rw a`, and no event depends on the row of another, then at most `|T| q / 2` of the
events occur with weight at most `exp (-|T| q / 8)` times the total. -/
theorem seq_lower_tail_finset {κ : Type*} [DecidableEq κ] {w : (ι → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (T : Finset κ) (Rw : κ → Finset ι) (Ev : κ → Set (ι → Bool)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdet : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → DetBy (↑(Rw a))ᶜ (· ∈ Ev b))
    (hE : ∀ a ∈ T, CondGE (Rw a) w (Ev a) q) :
    wprob w {x | (#(T.filter fun a => x ∈ Ev a) : ℝ) ≤ #T * q / 2} ≤
      exp (-(#T * q) / 8) * ∑ x, w x := by
  let e : {a // a ∈ T} ≃ Fin #T := T.equivFin
  let Rw' : ℕ → Finset ι := fun k => if h : k < #T then Rw (e.symm ⟨k, h⟩).1 else ∅
  let Ev' : ℕ → Set (ι → Bool) := fun k =>
    if h : k < #T then Ev (e.symm ⟨k, h⟩).1 else Set.univ
  have hRw : ∀ k (h : k < #T), Rw' k = Rw (e.symm ⟨k, h⟩).1 := fun k h => dite_eq_left h
  have hEv : ∀ k (h : k < #T), Ev' k = Ev (e.symm ⟨k, h⟩).1 := fun k h => dite_eq_left h
  have hocc : ∀ x, occurN Ev' #T x = #(T.filter fun a => x ∈ Ev a) := by
    intro x
    unfold occurN
    refine Finset.card_bij
      (fun k hk => (e.symm ⟨k, Finset.mem_range.1 (Finset.mem_filter.1 hk).1⟩).1) ?_ ?_ ?_
    · intro k hk
      have hkm := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      rw [Finset.mem_filter]
      refine ⟨(e.symm ⟨k, hkm⟩).2, ?_⟩
      have := (Finset.mem_filter.1 hk).2
      rwa [hEv k hkm] at this
    · intro k hk k' hk' heq
      have := e.symm.injective (Subtype.ext heq)
      exact congrArg Fin.val this
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(e ⟨a, ha.1⟩).1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨(e ⟨a, ha.1⟩).2, ?_⟩
        rw [hEv _ (e ⟨a, ha.1⟩).2]
        simpa using ha.2
      · simp
  have key := seq_lower_tail hw #T Rw' Ev' hq0 hq1 ?_ ?_
  · have hset : {x | (#(T.filter fun a => x ∈ Ev a) : ℝ) ≤ #T * q / 2} ⊆
        {x | (occurN Ev' #T x : ℝ) ≤ #T * q / 2} := by
      intro x hx
      have hx' : (#(T.filter fun a => x ∈ Ev a) : ℝ) ≤ #T * q / 2 := hx
      show (occurN Ev' #T x : ℝ) ≤ #T * q / 2
      rw [hocc x]
      exact hx'
    exact (wprob_mono hw hset).trans key
  · intro k hk j hj
    rw [hRw k hk, hEv j (hj.trans hk)]
    refine hdet _ (e.symm _).2 _ (e.symm _).2 fun heq => ?_
    have := congrArg Fin.val (e.symm.injective (Subtype.ext heq))
    simp only at this
    omega
  · intro k hk x
    rw [hRw k hk, hEv k hk, fibreSum_indicator_eq_wprob, fibreSum_eq_wprob_fib]
    exact hE _ (e.symm _).2 x

/-- **The sequential product bound for a finite sequence of rows** (prop::names step N9; the
library's `seq_prod_le` in terms of `CondLE`): if every event `Ev i` has conditional weight
at most `β` given the trials outside its row `Rw i`, and no event depends on the row of
another, then all `m` events occur with weight at most `β ^ m` times the total. -/
theorem seq_prod_le_fin {w : (ι → Bool) → ℝ} (m : ℕ) (Rw : Fin m → Finset ι)
    (Ev : Fin m → Set (ι → Bool)) {β : ℝ} (hβ : 0 ≤ β)
    (hdet : ∀ i j : Fin m, i ≠ j → DetBy (↑(Rw i))ᶜ (· ∈ Ev j))
    (hE : ∀ i, CondLE (Rw i) w (Ev i) β) :
    wprob w {x | ∀ i, x ∈ Ev i} ≤ β ^ m * ∑ x, w x := by
  let Rw' : ℕ → Finset ι := fun k => if h : k < m then Rw ⟨k, h⟩ else ∅
  let Ev' : ℕ → Set (ι → Bool) := fun k => if h : k < m then Ev ⟨k, h⟩ else Set.univ
  have hRw : ∀ k (h : k < m), Rw' k = Rw ⟨k, h⟩ := fun k h => dite_eq_left h
  have hEv : ∀ k (h : k < m), Ev' k = Ev ⟨k, h⟩ := fun k h => dite_eq_left h
  have hset : {x | ∀ i, x ∈ Ev i} = ⋂ j ∈ Finset.range m, Ev' j := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_range]
    constructor
    · intro hx j hj
      rw [hEv j hj]
      exact hx ⟨j, hj⟩
    · intro hx i
      have := hx i.1 i.2
      rwa [hEv i.1 i.2] at this
  rw [hset]
  refine seq_prod_le m Rw' Ev' hβ ?_ ?_
  · intro k hk j hj
    rw [hRw k hk, hEv j (hj.trans hk)]
    refine hdet _ _ fun heq => ?_
    have := congrArg Fin.val heq
    simp only at this
    omega
  · intro k hk x
    rw [hRw k hk, hEv k hk, fibreSum_indicator_eq_wprob, fibreSum_eq_wprob_fib]
    exact hE _ x

end Trials

end GraphLinear
