import GraphLinear.Basic
import GraphLinear.Machine.Facts
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate

/-!
# The two external results, stated on the word RAM

The proof uses two published results (`references.md`). They are not proved in this project;
the main theorem takes them as hypotheses, stated as propositions about programs of the same
machine on which its running time is counted.

**Wiebking (2020)**, canonical labeling in quasipolynomial time (`model lem::relations`), is
stated for simple graphs, the form used by the gadget of `lem::relations`; the published result
for binary relations implies it. `WiebkingHyp A j` says: there are a *tape program* `W` (no
memory access and no stream, so literally a Turing machine with finitely many registers), a
constant `κW` and a canonical form `F` (an isomorphism invariant) such that, for every graph `K`
on `[u]` written on an otherwise blank tape (`graphBits`) and every word length
`w ≥ κW ⌈log₂ (u + 2)⌉`, the program halts within `f A j u = 2 ^ (A ⌈log₂ (u + 2)⌉ ^ j)` steps,
with the head back at `0` and the tape holding exactly a canonical numbering `π` of `K`
(`permBits`), that is `π K = F u K`. The canonical form depends neither on `w` nor on anything
but `K`. Its quasipolynomial space lives on the tape.

**Shiloach (1981)**, least rotations of circular strings in linear time, is stated as
`ShiloachSpec cS S`: `S` is a *RAM routine* (no stream and no tape) that, started with the base
address `a` of a nonempty word string `x` in register `0`, its length in register `1`, all its
other registers `0`, and room for `cS (|x| + 1)` further cells above the string, halts within
`cS (|x| + 1)` steps with the least start of a lexicographically least rotation of `x` in
register `0` (`IsLeastRotation`), leaving all memory below the end of the string unchanged.
The memory may hold arbitrary words elsewhere. Asking for the least start makes the result a
function of `x`, so that callers stay deterministic.
-/

namespace GraphLinear.External

open Machine

/-! ### Tape contents -/

/-- The tape holding the bits `l` in the cells `0, 1, …`; all other cells are blank. -/
def listTape (l : List Bool) : ℤ → Bool := fun z => if 0 ≤ z then l.getD z.toNat false else false

/-- The tape encoding of a graph `K` on `[u]`: the order in unary (`u` ones), a zero, then the
adjacency matrix row by row (`u * u` bits). -/
noncomputable def graphBits {u : ℕ} (K : Graph u) : List Bool := by
  classical
  exact List.replicate u true ++ false ::
    (List.finRange u).flatMap fun a => (List.finRange u).map fun b => decide (K.Adj a b)

/-- The tape encoding of a permutation `π` of `[u]`: its permutation matrix row by row, the bit
of `(a, b)` being `π a = b`. -/
def permBits {u : ℕ} (π : Equiv.Perm (Fin u)) : List Bool :=
  (List.finRange u).flatMap fun a => (List.finRange u).map fun b => decide (π a = b)

/-- The start state of a tape program on the tape `tape` with the head at `head`: program
counter `0`, registers `0`, memory `0`, empty streams. -/
def tapeStart (tape : ℤ → Bool) (head : ℤ) : State where
  pc := 0
  reg := fun _ => 0
  mem := fun _ => 0
  inp := []
  out := []
  tape := tape
  head := head

/-! ### Wiebking 2020 -/

/-- **Wiebking (2020) on this machine.** A tape program `W` computes, within
`f A j u = 2 ^ (A ⌈log₂ (u + 2)⌉ ^ j)` steps on words of at least `κW ⌈log₂ (u + 2)⌉` bits, a
numbering `π` of any graph `K` on `[u]` with `π K = F u K` for an isomorphism-invariant
canonical form `F`. The input is the encoding of `K` on an otherwise blank tape with the head at
`0`; at the end the head is back at `0` and the tape holds exactly the encoding of `π`. -/
def WiebkingHyp (A j : ℕ) : Prop :=
  ∃ (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u),
    TapeProgram W ∧ (∀ u (K K' : Graph u), Nonempty (K ≃g K') → F u K = F u K') ∧
    ∀ (u w : ℕ) (K : Graph u), κW * Scales.b u ≤ w →
      ∃ (t : ℕ) (s : State), t ≤ Scales.f A j u ∧
        HaltsIn w W (tapeStart (listTape (graphBits K)) 0) t s ∧ s.head = 0 ∧
        ∃ π : Equiv.Perm (Fin u), K.map π.toEmbedding = F u K ∧ s.tape = listTape (permBits π)

/-- The hypothesis only weakens when the constants grow; in particular one may take `j ≥ 3`
(`def::scales`). -/
theorem WiebkingHyp.mono {A j A' j' : ℕ} (h : WiebkingHyp A j) (hA : A ≤ A') (hj : j ≤ j') :
    WiebkingHyp A' j' := by
  obtain ⟨W, κW, F, hW, hF, h⟩ := h
  refine ⟨W, κW, F, hW, hF, fun u w K hw => ?_⟩
  obtain ⟨t, s, ht, hs⟩ := h u w K hw
  exact ⟨t, s, ht.trans ((Scales.f_mono_A j u hA).trans (Scales.f_mono_j A' u hj)), hs⟩

/-! ### Shiloach 1981 -/

/-- `s` is the least start of a lexicographically least rotation of `x`. -/
def IsLeastRotation (x : List ℕ) (s : ℕ) : Prop :=
  s < x.length ∧ (∀ q, q < x.length → x.rotate s ≤ x.rotate q) ∧
    ∀ q, q < s → x.rotate s < x.rotate q

/-- The least start of a least rotation is unique. -/
theorem IsLeastRotation.unique {x : List ℕ} {s s' : ℕ} (h : IsLeastRotation x s)
    (h' : IsLeastRotation x s') : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd (h.2.1 s' h'.1) (not_le.2 (h'.2.2 s hlt))
  · exact heq
  · exact absurd (h'.2.1 s h.1) (not_le.2 (h.2.2 s' hgt))

/-- Every nonempty string has a least start of a least rotation. -/
theorem exists_isLeastRotation {x : List ℕ} (hx : x ≠ []) : ∃ s, IsLeastRotation x s := by
  classical
  have hpos : 0 < x.length := List.length_pos_iff.2 hx
  obtain ⟨q₀, hq₀, hmin⟩ := (Finset.range x.length).exists_min_image (fun q => x.rotate q)
    ⟨0, Finset.mem_range.2 hpos⟩
  have hex : ∃ s, s < x.length ∧ ∀ q, q < x.length → x.rotate s ≤ x.rotate q :=
    ⟨q₀, Finset.mem_range.1 hq₀, fun q hq => hmin q (Finset.mem_range.2 hq)⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun q hq => ?_⟩
  have hnot := Nat.find_min hex hq
  have hql : q < x.length := hq.trans (Nat.find_spec hex).1
  push Not at hnot
  obtain ⟨q', hq', hlt⟩ := hnot hql
  exact lt_of_le_of_lt ((Nat.find_spec hex).2 q' hq') hlt

/-- **Shiloach (1981) on this machine.** The RAM routine `S`, started at instruction `0` with
the base address of a nonempty string `x` in register `0`, its length in register `1`, all other
registers `0`, words in all memory cells, the letters of `x` from the base address on, and room
for `cS (|x| + 1)` cells above the string below `2 ^ w`, halts within `cS (|x| + 1)` steps with
the least start of a least rotation of `x` in register `0`. It changes no memory cell below the
end of the string. -/
def ShiloachSpec (cS : ℕ) (S : Program) : Prop :=
  RamRoutine S ∧
  ∀ (w : ℕ) (x : List ℕ) (s : State), x ≠ [] → s.pc = 0 →
    s.reg 0 + x.length + cS * (x.length + 1) ≤ 2 ^ w → s.reg 1 = x.length →
    (∀ r, 2 ≤ r → s.reg r = 0) → (∀ a, s.mem a < 2 ^ w) →
    (∀ i (h : i < x.length), s.mem (s.reg 0 + i) = x[i]) →
    ∃ (t : ℕ) (s' : State), t ≤ cS * (x.length + 1) ∧ HaltsIn w S s t s' ∧
      IsLeastRotation x (s'.reg 0) ∧ ∀ a, a < s.reg 0 + x.length → s'.mem a = s.mem a

/-- The hypothesis of Shiloach's theorem: some RAM routine satisfies `ShiloachSpec`. -/
def ShiloachHyp : Prop := ∃ (cS : ℕ) (S : Program), ShiloachSpec cS S

/-- The premises of `ShiloachSpec` can be met for every string: the specification is not
vacuous. -/
theorem exists_shiloach_start (cS : ℕ) (x : List ℕ) :
    ∃ (w : ℕ) (s : State), s.pc = 0 ∧ s.reg 0 + x.length + cS * (x.length + 1) ≤ 2 ^ w ∧
      s.reg 1 = x.length ∧ (∀ r, 2 ≤ r → s.reg r = 0) ∧ (∀ a, s.mem a < 2 ^ w) ∧
      ∀ i (h : i < x.length), s.mem (s.reg 0 + i) = x[i] := by
  let N := x.length + cS * (x.length + 1) + x.sum + 1
  have hN : N < 2 ^ N := Nat.lt_two_pow_self
  refine ⟨N, ⟨0, fun r => if r = 1 then x.length else 0, fun a => x.getD a 0, [], [],
    fun _ => false, 0⟩, rfl, by simp; omega, by simp, fun r hr => by simp; omega,
    fun a => ?_, fun i h => by simp [h]⟩
  have : x.getD a 0 ≤ x.sum := by
    rw [List.getD_eq_getElem?_getD]
    rcases h : x[a]? with _ | v
    · simp
    · exact List.le_sum_of_mem (List.mem_of_getElem? h)
  simp only
  omega

end GraphLinear.External
