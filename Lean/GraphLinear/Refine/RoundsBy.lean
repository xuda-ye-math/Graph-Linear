import GraphLinear.Canon.Rank
import GraphLinear.Refine.RefineBy

/-!
# Full rounds as refinement by the whole vertex set

`refine` ranks the signatures `(old colour, sorted neighbour colours)` lexicographically, and
`refineBy G c univ` ranks `(old colour, number of neighbours, sorted neighbour colours)`. The two
orders differ for arbitrary colourings, but they agree whenever vertices of equal colour have
equal degree, and also for a constant colouring. Hence every full round from the constant
colouring is a refinement by the whole vertex set: `rounds G (k + 1) = refineBy G (rounds G k)
univ`. This is the form in which a round is computed by ranking lists of colours first by
length.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
/-- The neighbour colours inside the whole vertex set are all neighbour colours. -/
theorem nbrColoursIn_univ_eq (G : Graph n) (c : Fin n → α) (v : Fin n) :
    nbrColoursIn G c univ v = nbrColours G c v := by
  rw [nbrColoursIn, nbrColours, filter_true_of_mem fun _ _ => mem_univ _]

omit [LinearOrder α] in
/-- A vertex has as many neighbour colours as neighbours. -/
theorem card_nbrColours (G : Graph n) (c : Fin n → α) (v : Fin n) :
    Multiset.card (nbrColours G c v) = deg G v := by
  rw [nbrColours, Multiset.card_map, deg]
  rfl

/-- If, among vertices of equal colour, the sorted lists of neighbour colours compare in the
same way with and without their lengths in front, then the two kinds of signatures compare in
the same way. -/
theorem signatureIn_univ_lt_iff {G : Graph n} {c : Fin n → α}
    (hc : ∀ v w, c v = c w →
      ((toLex (Multiset.card (nbrColours G c v), (nbrColours G c v).sort (· ≤ ·)) :
          ℕ ×ₗ List α) <
        toLex (Multiset.card (nbrColours G c w), (nbrColours G c w).sort (· ≤ ·)) ↔
        (nbrColours G c v).sort (· ≤ ·) < (nbrColours G c w).sort (· ≤ ·)))
    (v w : Fin n) :
    signatureIn G c univ v < signatureIn G c univ w ↔ signature G c v < signature G c w := by
  unfold signatureIn signature
  simp only [nbrColoursIn_univ_eq]
  refine Prod.Lex.toLex_lt_toLex.trans (Iff.trans ?_ Prod.Lex.toLex_lt_toLex.symm)
  exact or_congr_right (and_congr_right fun h => hc v w h)

/-- If the two kinds of signatures compare in the same way, refinement by the whole vertex set
is the full round. -/
theorem refineBy_univ_of_lt_iff {G : Graph n} {c : Fin n → α}
    (h : ∀ v w, signatureIn G c univ v < signatureIn G c univ w ↔
      signature G c v < signature G c w) :
    refineBy G c univ = refine G c := by
  funext v
  exact Rank.rankIn_image_eq_of_lt_iff (fun a _ b _ => h a b) (mem_univ v)

/-- For a colouring in which vertices of equal colour have equal degree, refinement by the
whole vertex set is the full round. -/
theorem refineBy_univ_of_deg {G : Graph n} {c : Fin n → α}
    (h : ∀ v w, c v = c w → deg G v = deg G w) : refineBy G c univ = refine G c := by
  refine refineBy_univ_of_lt_iff (signatureIn_univ_lt_iff fun v w hvw => ?_)
  have hd : Multiset.card (nbrColours G c v) = Multiset.card (nbrColours G c w) := by
    rw [card_nbrColours, card_nbrColours, h v w hvw]
  rw [Prod.Lex.toLex_lt_toLex]
  simp [hd]

/-- For a constant colouring, refinement by the whole vertex set is the full round. -/
theorem refineBy_univ_const (G : Graph n) (a : α) :
    refineBy G (fun _ => a) univ = refine G (fun _ => a) := by
  rw [refine_const]
  have hsig : signatureIn G (fun _ => a) univ = fun w => (fun k : ℕ =>
      (toLex (a, toLex (k, List.replicate k a)) : α ×ₗ (ℕ ×ₗ List α))) (deg G w) := by
    funext w
    rw [signatureIn, nbrColoursIn_univ_eq, nbrColours_const, sort_replicate,
      Multiset.card_replicate]
  have hmono : StrictMono fun k : ℕ =>
      (toLex (a, toLex (k, List.replicate k a)) : α ×ₗ (ℕ ×ₗ List α)) := by
    intro k m hkm
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl hkm⟩
  funext v
  rw [refineBy, hsig, Rank.denseRank_comp_strictMono _ hmono]

/-- After at least one full round, vertices of equal colour have equal degree. -/
theorem deg_eq_of_rounds_succ_eq (G : Graph n) (k : ℕ) {v w : Fin n}
    (h : rounds G (k + 1) v = rounds G (k + 1) w) : deg G v = deg G w := by
  rw [rounds_succ, refine_eq_iff] at h
  rw [← card_nbrColours G (rounds G k) v, ← card_nbrColours G (rounds G k) w, h.2]

/-- Every full round from the constant colouring is a refinement by the whole vertex set. -/
theorem rounds_succ_eq_refineBy (G : Graph n) (k : ℕ) :
    rounds G (k + 1) = refineBy G (rounds G k) univ := by
  rw [rounds_succ]
  cases k with
  | zero => exact (refineBy_univ_const G 0).symm
  | succ k => exact (refineBy_univ_of_deg fun v w h => deg_eq_of_rounds_succ_eq G k h).symm

end GraphLinear.Refine
