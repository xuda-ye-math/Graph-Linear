import GraphLinear.Refine.ClassSize
import GraphLinear.Trials.AtomCond
import GraphLinear.Trials.Fibre

/-!
# The rows of the cell tests (`anchors lem::success`, step S1)

Under independent edges whose probabilities lie in `[τ, 1 - τ]`, all vertices of a set `T`
disjoint from `Y ⊆ Z` have exactly `k` neighbours in `Z` with probability at most
`(10 / √(|Y| τ))^|T|` (`rows_atom_le`). The row of `v ∈ T` is the set of pairs `{v, y}`,
`y ∈ Y` (`CellRows.row`); the rows of distinct vertices of `T` are disjoint, the number of
neighbours of `v` in `Z` is the number of edges in its row plus a number that reads no pair of
the row, and the events of the other vertices of `T` read no pair of the row either. Each row
therefore hits its target with conditional probability at most `10 / √(|Y| τ)`
(`Trials.atom_le_of_rates`), and the bound follows by induction on `T`.
-/

namespace GraphLinear

open Finset

namespace Anchors

open Trials Random GraphLinear.Refine
open scoped Classical

variable {n : ℕ}

namespace CellRows

/-- The row of `v` toward `Y`: the pairs `{v, y}`, `y ∈ Y`, as trials. -/
noncomputable def row (v : Fin n) (Y : Finset (Fin n)) : Finset (Pair n) :=
  univ.filter fun e => ∃ y ∈ Y, e.1 = s(v, y)

theorem mem_row {v : Fin n} {Y : Finset (Fin n)} {e : Pair n} :
    e ∈ row v Y ↔ ∃ y ∈ Y, e.1 = s(v, y) := by
  simp [row]

/-- Adjacency in the graph of a bit vector is the bit of the pair. -/
theorem ofBits_adj (x : Pair n → Bool) {u w : Fin n} (h : u ≠ w) :
    (ofBits x).Adj u w ↔ x ⟨s(u, w), Sym2.mk_isDiag_iff.not.2 h⟩ = true :=
  (SimpleGraph.mem_edgeSet _).symm.trans (mem_edgeSet_ofBits x ⟨s(u, w), _⟩)

/-- The number of neighbours of `u` in `W` reads only the pairs from `u` to `W`. -/
theorem nbrCount_ofBits_congr {x x' : Pair n → Bool} {W : Finset (Fin n)} {u : Fin n}
    (h : ∀ e : Pair n, (∃ w ∈ W, e.1 = s(u, w)) → x e = x' e) :
    nbrCount (ofBits x) W u = nbrCount (ofBits x') W u := by
  unfold nbrCount
  congr 1
  refine Finset.filter_congr fun w hw => ?_
  by_cases huw : u = w
  · subst huw
    simp
  · rw [ofBits_adj x huw, ofBits_adj x' huw, h _ ⟨w, hw, rfl⟩]

/-- Splitting the neighbours in `Z ⊇ Y` into those in `Y` and those in `Z ∖ Y`. -/
theorem nbrCount_split (G : Graph n) {Y Z : Finset (Fin n)} (h : Y ⊆ Z) (v : Fin n) :
    nbrCount G Z v = nbrCount G Y v + nbrCount G (Z \ Y) v := by
  unfold nbrCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_sdiff h,
    add_comm]

/-- The row of `v ∉ Y` has `|Y|` pairs. -/
theorem card_row {v : Fin n} {Y : Finset (Fin n)} (hv : v ∉ Y) : #(row v Y) = #Y := by
  have hne : ∀ y ∈ Y, ¬ (s(v, y)).IsDiag := fun y hy =>
    Sym2.mk_isDiag_iff.not.2 fun h => hv (h ▸ hy)
  symm
  refine Finset.card_bij (fun y hy => ⟨s(v, y), hne y hy⟩)
    (fun y hy => mem_row.2 ⟨y, hy, rfl⟩) (fun y₁ _ y₂ _ h => ?_) fun e he => ?_
  · exact Sym2.congr_right.1 (congrArg Subtype.val h)
  · obtain ⟨y, hy, hey⟩ := mem_row.1 he
    exact ⟨y, hy, Subtype.ext hey.symm⟩

/-- The number of neighbours of `v ∉ Y` in `Y` is the number of ones of the row of `v`. -/
theorem nbrCount_eq_signedCount (x : Pair n → Bool) {v : Fin n} {Y : Finset (Fin n)}
    (hv : v ∉ Y) :
    (nbrCount (ofBits x) Y v : ℤ) = signedCount (fun _ => 1) (row v Y) x := by
  have hvy : ∀ y ∈ Y, v ≠ y := fun y hy h => hv (h ▸ hy)
  unfold nbrCount signedCount
  rw [Finset.natCast_card_filter]
  refine Finset.sum_bij (fun y hy => ⟨s(v, y), Sym2.mk_isDiag_iff.not.2 (hvy y hy)⟩)
    (fun y hy => mem_row.2 ⟨y, hy, rfl⟩) (fun y₁ _ y₂ _ h => ?_) (fun e he => ?_)
    fun y hy => ?_
  · exact Sym2.congr_right.1 (congrArg Subtype.val h)
  · obtain ⟨y, hy, hey⟩ := mem_row.1 he
    exact ⟨y, hy, Subtype.ext hey.symm⟩
  · by_cases hx : x ⟨s(v, y), Sym2.mk_isDiag_iff.not.2 (hvy y hy)⟩ = true
    · rw [ite_eq_left ((ofBits_adj x (hvy y hy)).2 hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx ((ofBits_adj x (hvy y hy)).1 h)), ite_eq_right hx]

/-- A pair from `u` to `W` lies in the row of `v` toward `Y` only if `u = v` and the other end
is in `Y`, or `u ∈ Y`. -/
theorem not_mem_row {v u : Fin n} {Y W : Finset (Fin n)} {e : Pair n}
    (he : ∃ w ∈ W, e.1 = s(u, w)) (hYW : u = v → Disjoint W Y) (huY : u ∉ Y) :
    e ∉ row v Y := by
  intro hr
  obtain ⟨w, hw, hew⟩ := he
  obtain ⟨y, hy, hey⟩ := mem_row.1 hr
  rw [hew] at hey
  rcases Sym2.eq_iff.1 hey with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Finset.disjoint_left.1 (hYW h1) hw (h2 ▸ hy)
  · exact huY (h1 ▸ hy)

end CellRows

open CellRows

/-- **`lem::success`, step S1, the rows**: for disjoint `T` and `Y ⊆ Z`, all vertices of `T`
have exactly `k` neighbours in `Z` with probability at most `(10 / √(|Y| τ))^|T|`: the rows
`{v} × Y`, `v ∈ T`, are disjoint and each hits its target with conditional probability at
most `10 / √(|Y| τ)` given the other pairs (`Trials.atom_le_of_rates`). -/
theorem rows_atom_le {pe : Sym2 (Fin n) → ℝ} {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2)
    (hτ : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → τ ≤ pe e ∧ pe e ≤ 1 - τ) {T Y Z : Finset (Fin n)}
    (hTY : Disjoint T Y) (hYZ : Y ⊆ Z) (hY : 1 ≤ #Y) (k : ℕ) :
    hetProb pe {G | ∀ v ∈ T, nbrCount G Z v = k} ≤ (10 / √(#Y * τ)) ^ #T := by
  set θ : Pair n → ℝ := fun e => pe e.1 with hθdef
  have hθ : IsRates θ := fun e =>
    ⟨h0.le.trans (hτ e.1 e.2).1, (hτ e.1 e.2).2.trans (by linarith)⟩
  have hq : 0 ≤ 10 / √(#Y * τ) := by positivity
  rw [hetProb_eq_prob]
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    exact (prob_mono hθ (Set.subset_univ _)).trans_eq (prob_univ θ)
  | insert v T hvT ih =>
    have hvY : v ∉ Y := Finset.disjoint_left.1 hTY (Finset.mem_insert_self v T)
    have hTY' : Disjoint T Y := Finset.disjoint_of_subset_left (Finset.subset_insert v T) hTY
    set R := row v Y with hR
    -- the event of `v` and the event of the other vertices
    set A : Set (Pair n → Bool) := {x | ∀ u ∈ T, nbrCount (ofBits x) Z u = k} with hA
    set t : (Pair n → Bool) → ℤ := fun x => (k : ℤ) - nbrCount (ofBits x) (Z \ Y) v with ht
    have hset : {x : Pair n → Bool | ofBits x ∈ {G : Graph n | ∀ u ∈ insert v T,
        nbrCount G Z u = k}} = {x | signedCount (fun _ => 1) R x = t x} ∩ A := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert, hA, ht]
      have e1 := nbrCount_split (ofBits x) hYZ v
      have e2 := nbrCount_eq_signedCount x hvY
      rw [← e2]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨by omega, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨by omega, h'⟩
    have hAdet : DetBy (↑R)ᶜ (· ∈ A) := by
      intro x x' hxx'
      have key : ∀ u ∈ T, nbrCount (ofBits x) Z u = nbrCount (ofBits x') Z u :=
        fun u hu => nbrCount_ofBits_congr fun e he => hxx' e (by
          rw [Set.mem_compl_iff, Finset.mem_coe]
          exact not_mem_row he (fun h => absurd (h ▸ hu) hvT)
            (Finset.disjoint_left.1 hTY' hu))
      simp only [hA, Set.mem_ofPred_eq, eq_iff_iff]
      exact ⟨fun h u hu => (key u hu) ▸ h u hu, fun h u hu => (key u hu).symm ▸ h u hu⟩
    have htdet : DetBy (↑R)ᶜ t := by
      intro x x' hxx'
      simp only [ht]
      rw [nbrCount_ofBits_congr (x' := x') fun e he => hxx' e (by
        rw [Set.mem_compl_iff, Finset.mem_coe]
        exact not_mem_row he (fun _ => Finset.sdiff_disjoint) hvY)]
    have hcard : #R = #Y := card_row hvY
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    have hcond : ∀ x ∈ A, condExpect θ R
        ({x | signedCount (fun _ => 1) R x = t x}.indicator 1) x ≤ 10 / √(#Y * τ) := by
      intro x _
      rw [condExpect_indicator_eq θ R (signedCount_detBy _ R) htdet x, ← hcard]
      exact atom_le_of_rates hθ R hne h0 h1 (fun e _ => hτ e.1 e.2) _
        (fun _ _ => Or.inl rfl) (fun _ => t x) fun _ _ _ => rfl
    have hih : prob θ A ≤ (10 / √(#Y * τ)) ^ #T := ih hTY'
    rw [hset, Finset.card_insert_of_notMem hvT, pow_succ]
    calc prob θ ({x | signedCount (fun _ => 1) R x = t x} ∩ A)
        ≤ 10 / √(#Y * τ) * prob θ A := prob_inter_le_of_condExpect hθ R hAdet hcond
      _ ≤ 10 / √(#Y * τ) * (10 / √(#Y * τ)) ^ #T := mul_le_mul_of_nonneg_left hih hq
      _ = (10 / √(#Y * τ)) ^ #T * (10 / √(#Y * τ)) := mul_comm _ _

end Anchors

end GraphLinear
