import GraphLinear.KernelMachine.ColArcs
import GraphLinear.KernelMachine.ColIns
import GraphLinear.Kernel.Colours
import GraphLinear.Routines.RankSpec

/-!
# The kernel procedure on the machine: the keys of the colours

The machine ranks the colours `χ` by a pair of numbers per vertex. The messages are first
replaced by their ranks `ρ` among the pairs (length, name) of all arcs; a vertex keeps the two
least ranks that arrive at it (`top2` of the list `arr` of the ranks of the finite messages on
the opposite arcs of its arcs). With `B = A + n + 1`, the first key is the name of a seed, and
`(1 + c) B` plus the least rank for any other kernel vertex with `c` arriving ranks kept, `4 B`
off the kernel; the second key is the second rank kept (`key1`, `key2`).

On the kernel vertices the pair of keys is `psi (χ x)`, and `psi` orders the colours as
`colourKey` (`lt_iff_of_adm`); the vertices off the kernel come last. Hence the dense rank of the
pair of keys among all vertices is `chiRank` (`rankBy_key_eq_chiRank`).
-/

namespace GraphLinear.KernelMachine.ColKey

open Finset HEGraph Kernel Decomp Routines ColArcs ColIns

/-- The first key of a vertex, from the branch flags `br`, the seed names plus one `sn` and the
kept ranks `t2`. -/
def key1 (B : ℕ) (br sn : ℕ → ℕ) (t2 : ℕ → List ℕ) (v : ℕ) : ℕ :=
  if br v = 0 then 4 * B else if sn v ≠ 0 then sn v - 1
  else (1 + (t2 v).length) * B + (t2 v).getD 0 0

/-- The second key of a vertex. -/
def key2 (br sn : ℕ → ℕ) (t2 : ℕ → List ℕ) (v : ℕ) : ℕ :=
  if br v = 0 then 0 else if sn v ≠ 0 then 0 else (t2 v).getD 1 0

/-- The pair of keys of a colour, for the ranks `ρ` of the pairs. -/
def psi (B : ℕ) (ρ : ℕ × ℕ → ℕ) : Colour → ℕ ×ₗ ℕ
  | .inl a => toLex (a, 0)
  | .inr ps => toLex ((1 + ps.length) * B + (ps.map ρ).getD 0 0, (ps.map ρ).getD 1 0)

/-- The colours that `psi` ranks correctly: seed names below `B`, at most two pairs of `P`,
of ranks below `B`. -/
def Adm (B : ℕ) (P : Set (ℕ × ℕ)) (ρ : ℕ × ℕ → ℕ) : Colour → Prop
  | .inl a => a < B
  | .inr ps => ps.length ≤ 2 ∧ ∀ p ∈ ps, p ∈ P ∧ ρ p < B

section Psi

variable {B : ℕ} {P : Set (ℕ × ℕ)} {ρ : ℕ × ℕ → ℕ}

theorem getD_zero_lt (hB : 0 < B) {ps : List (ℕ × ℕ)} (h : ∀ p ∈ ps, p ∈ P ∧ ρ p < B) :
    (ps.map ρ).getD 0 0 < B := by
  cases ps with
  | nil => simpa using hB
  | cons p ps => simpa using (h p List.mem_cons_self).2

/-- **`psi` is strictly monotone for `colourKey`** on the admissible colours. -/
theorem psi_lt (hB : 0 < B) (hρ : ∀ p ∈ P, ∀ q ∈ P, toLex p < toLex q → ρ p < ρ q)
    {c d : Colour} (hc : Adm B P ρ c) (hd : Adm B P ρ d) (h : colourKey c < colourKey d) :
    psi B ρ c < psi B ρ d := by
  cases c with
  | inl a =>
    cases d with
    | inl b =>
      simp only [colourKey, colourFlag, colourList, Lists.shortlexKey,
        Prod.Lex.toLex_lt_toLex, lt_self_iff_false, List.length_singleton, true_and,
        false_or] at h
      simp only [psi, Prod.Lex.toLex_lt_toLex]
      left
      simpa [List.cons_lt_cons_iff, List.not_lt_nil] using h
    | inr qs =>
      simp only [psi, Prod.Lex.toLex_lt_toLex]
      left
      have : B ≤ (1 + qs.length) * B := Nat.le_mul_of_pos_left _ (by omega)
      simp only [Adm] at hc
      omega
  | inr ps =>
    cases d with
    | inl b =>
      simp [colourKey, colourFlag, Prod.Lex.toLex_lt_toLex] at h
    | inr qs =>
      obtain ⟨hps, hpP⟩ := hc
      obtain ⟨hqs, hqP⟩ := hd
      have hx := getD_zero_lt hB hpP
      simp only [colourKey, colourFlag, colourList, Lists.shortlexKey,
        Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] at h
      simp only [psi, Prod.Lex.toLex_lt_toLex]
      have hlen : ∀ l : List (ℕ × ℕ), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih => simp [ih]; ring
      rw [hlen, hlen] at h
      rcases h with h | ⟨h1, h2⟩
      · left
        have : (2 + ps.length) * B ≤ (1 + qs.length) * B := Nat.mul_le_mul_right _ (by omega)
        have e : (2 + ps.length) * B = (1 + ps.length) * B + B := by ring
        omega
      · have hl : ps.length = qs.length := by omega
        match ps, qs, hl, hps with
        | [], [], _, _ => simp at h2
        | [p], [q], _, _ =>
          have hpq : toLex p < toLex q := by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_lt_cons_iff, List.not_lt_nil, and_false, or_false] at h2
            rw [Prod.Lex.toLex_lt_toLex]
            exact h2
          have := hρ p (hpP p (by simp)).1 q (hqP q (by simp)).1 hpq
          left
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.length_cons,
            List.length_nil]
          omega
        | [p1, p2], [q1, q2], _, _ =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.append_nil, List.cons_lt_cons_iff, List.not_lt_nil, and_false,
            or_false] at h2
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
            List.length_cons, List.length_nil]
          have hp1 := hpP p1 (by simp)
          have hq1 := hqP q1 (by simp)
          by_cases h11 : toLex p1 < toLex q1
          · left
            have := hρ p1 hp1.1 q1 hq1.1 h11
            omega
          · have he : p1 = q1 := by
              rw [Prod.Lex.toLex_lt_toLex] at h11
              ext <;> omega
            subst he
            have hpq : toLex p2 < toLex q2 := by
              rw [Prod.Lex.toLex_lt_toLex]
              omega
            have := hρ p2 (hpP p2 (by simp)).1 q2 (hqP q2 (by simp)).1 hpq
            right
            exact ⟨rfl, this⟩

/-- **`psi` orders the admissible colours as `colourKey`.** -/
theorem lt_iff_of_adm (hB : 0 < B) (hρ : ∀ p ∈ P, ∀ q ∈ P, toLex p < toLex q → ρ p < ρ q)
    {c d : Colour} (hc : Adm B P ρ c) (hd : Adm B P ρ d) :
    psi B ρ c < psi B ρ d ↔ colourKey c < colourKey d := by
  refine ⟨fun h => ?_, psi_lt hB hρ hc hd⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with hlt | heq
  · exact absurd (psi_lt hB hρ hd hc hlt) (not_lt.2 h.le)
  · rw [colourKey_injective heq] at h
    exact lt_irrefl _ h

end Psi

end GraphLinear.KernelMachine.ColKey
