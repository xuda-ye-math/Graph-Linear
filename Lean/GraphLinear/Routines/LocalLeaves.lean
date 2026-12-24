import GraphLinear.Routines.LocalPairs
import GraphLinear.Structured.Arrays
import GraphLinear.Structured.ExampleWP

/-!
# Appending the pendant edges of a point of the gadget

`leaves s E` appends to the most recent array `E` the words of the pendant edges
`leafPairs B p c` of one constructed point of the gadget of `model lem::relations`: the slot
`p * B` of the point is in the variable `s + 5`, the number `c` of its leaves in `s + 6`, and
the variable `s + 12` counts the words of `E`. It costs exactly `7 c + 4` operations.

The rule `wp_leaves` gives the final state explicitly, as the initial state with four variables
and the array `E` updated, so that the code around a call is executed symbolically by `wp_simp`.
It rests on the extensionality of states (`HState.ext'`) and on the frame of a run.

The routine reads the constants one and two from the variables `s` and `s + 1` and assigns
`s + 12` (the number of words), `s + 13` (the leaf counter), `s + 14` (the flag) and `s + 15`
(the slot of the leaf).
-/

namespace GraphLinear.Structured

/-- Two states with the same components are equal. -/
theorem HState.ext' {σ τ : HState} (hv : ∀ x, σ.var x = τ.var x) (ha : ∀ A, σ.arr A = τ.arr A)
    (hl : σ.live = τ.live) (hi : σ.inp = τ.inp) (ho : σ.out = τ.out) (ht : σ.tape = τ.tape)
    (hh : σ.head = τ.head) : σ = τ := by
  cases σ
  cases τ
  simp only [HState.mk.injEq]
  exact ⟨funext hv, funext ha, hl, hi, ho, ht, hh⟩

/-- Replacing the most recent array `E` of the live arrays `E :: L`. -/
theorem HState.used_setArr_live {σ : HState} {E : ℕ} {L : List ℕ} (hL : σ.live = E :: L)
    (hE : E ∉ L) (l : List ℕ) :
    (σ.setArr E l).used = σ.used - (σ.arr E).length + l.length :=
  HState.used_setArr_top σ (by simp [hL]) (by simp [hL, hE]) l

end GraphLinear.Structured

namespace GraphLinear.Routines.Local

open Structured

variable {w : ℕ}

theorem flat_append (l l' : List (ℕ × ℕ)) : flat (l ++ l') = flat l ++ flat l' := by
  simp [flat]

theorem leafPairs_succ (B p c : ℕ) :
    leafPairs B p (c + 1) = leafPairs B p c ++ [(p * B, p * B + (c + 1))] := by
  simp [leafPairs, List.range_succ]

/-- One leaf: `g := g + 1; push the slot of the point; push g; m := m + 2; j := j + 1;
f := j < c`. -/
def leafStep (s E : ℕ) : Stmt :=
  .seq (.alu .add (s + 15) (s + 15) s) <| .seq (.push E (s + 5)) <| .seq (.push E (s + 15)) <|
    .seq (.alu .add (s + 12) (s + 12) (s + 1)) <| .seq (.alu .add (s + 13) (s + 13) s)
      (.alu .lt (s + 14) (s + 13) (s + 6))

/-- Append the pendant edges of the point whose slot is in `s + 5` and whose number of leaves
is in `s + 6`. -/
def leaves (s E : ℕ) : Stmt :=
  .seq (.alu .mul (s + 15) (s + 5) s) <| .seq (.const (s + 13) 0) <|
    .seq (.alu .lt (s + 14) (s + 13) (s + 6)) (.loop (s + 14) (leafStep s E))

theorem leaves_core {s E B p c v : ℕ} {l : List (ℕ × ℕ)} {L : List ℕ} (hEL : E ∉ L)
    (hw : p * B + c < 2 ^ w) (hcap : 2 * (l.length + c) + v < 2 ^ w) {σ : HState}
    (h0 : σ.var s = 1) (h1 : σ.var (s + 1) = 2) (h5 : σ.var (s + 5) = p * B)
    (h6 : σ.var (s + 6) = c) (h12 : σ.var (s + 12) = 2 * l.length) (hE : σ.arr E = flat l)
    (hL : σ.live = E :: L) (hu : σ.used = 2 * l.length + v) :
    WP w (leaves s E) (fun k σ' => k = 7 * c + 4 ∧ σ'.var (s + 15) = p * B + c ∧
      σ'.var (s + 13) = c ∧ σ'.var (s + 14) = 0 ∧ σ'.var (s + 12) = 2 * (l.length + c) ∧
      σ'.arr E = flat (l ++ leafPairs B p c)) σ := by
  wp_simp [leaves, h0, h5, h6]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const c (fun j ρ => ρ.var (s + 13) = j ∧
      ρ.var (s + 14) = (if j < c then 1 else 0) ∧ ρ.var (s + 15) = p * B + j ∧
      ρ.var s = 1 ∧ ρ.var (s + 1) = 2 ∧ ρ.var (s + 5) = p * B ∧ ρ.var (s + 6) = c ∧
      ρ.var (s + 12) = 2 * (l.length + j) ∧ ρ.arr E = flat (l ++ leafPairs B p j) ∧
      ρ.live = E :: L ∧ ρ.used = 2 * (l.length + j) + v) 6 ?_ ?_ ?_ ?_
  · rintro j ρ hj ⟨-, g14, -⟩
    rw [g14]; split_ifs <;> simp <;> omega
  · rintro j ρ hj ⟨g13, g14, g15, g0, g1, g5, g6, g12, gE, gL, gu⟩
    have hlen : (flat (l ++ leafPairs B p j)).length = 2 * (l.length + j) := by
      rw [length_flat]; simp
    wp_simp [leafStep, g13, g15, g0, g1, g5, g6, g12, gE, gL, gu, hlen,
      HState.used_setArr_top, hEL]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by split_ifs <;> omega,
      by omega, by omega, ?_, by omega⟩
    rw [leafPairs_succ, ← List.append_assoc, flat_append (l ++ leafPairs B p j)]
    simp [flat, Nat.add_assoc]
  · rintro ρ ⟨g13, g14, g15, -, -, -, -, g12, gE, -, -⟩
    exact ⟨by ring, g15, g13, by simpa using g14, g12, gE⟩
  · simp [h0, h1, h5, h6, h12, hE, hL, hu, leafPairs]

/-- **Appending the pendant edges of a point.** If `E` is the most recent array and holds the
words of the pairs `l`, counted in `s + 12`, the slot `p * B` of a point is in `s + 5` and
the number `c` of its leaves in `s + 6`, then `leaves s E` costs exactly `7 c + 4` operations
and ends in the initial state with the words of `leafPairs B p c` appended to `E`, the count
`s + 12` advanced and the scratch variables `s + 13, s + 14, s + 15` set. -/
theorem wp_leaves {s E B p c v : ℕ} {l : List (ℕ × ℕ)} {L : List ℕ} {Q : ℕ → HState → Prop}
    (hEL : E ∉ L) (hw : p * B + c < 2 ^ w) (hcap : 2 * (l.length + c) + v < 2 ^ w)
    {σ : HState} (h0 : σ.var s = 1) (h1 : σ.var (s + 1) = 2) (h5 : σ.var (s + 5) = p * B)
    (h6 : σ.var (s + 6) = c) (h12 : σ.var (s + 12) = 2 * l.length) (hE : σ.arr E = flat l)
    (hL : σ.live = E :: L) (hu : σ.used = 2 * l.length + v)
    (hQ : Q (7 * c + 4) (((((σ.setVar (s + 15) (p * B + c)).setVar (s + 13) c).setVar
      (s + 14) 0).setVar (s + 12) (2 * (l.length + c))).setArr E
        (flat (l ++ leafPairs B p c)))) :
    WP w (leaves s E) Q σ := by
  refine ((leaves_core (B := B) (p := p) hEL hw hcap h0 h1 h5 h6 h12 hE hL hu).frame').mono
    fun k σ' ⟨⟨hk, g15, g13, g14, g12, gE⟩, hf⟩ => ?_
  have hσ' : σ' = ((((σ.setVar (s + 15) (p * B + c)).setVar (s + 13) c).setVar
      (s + 14) 0).setVar (s + 12) (2 * (l.length + c))).setArr E
        (flat (l ++ leafPairs B p c)) := by
    refine HState.ext' (fun x => ?_) (fun A => ?_) hf.live
      (hf.inp (by simp [leaves, leafStep, Stmt.Reads]))
      (hf.out (by simp [leaves, leafStep, Stmt.Prints]))
      (hf.tape (by simp [leaves, leafStep, Stmt.Moves])).1
      (hf.tape (by simp [leaves, leafStep, Stmt.Moves])).2
    · simp only [HState.setArr_var, HState.setVar_apply]
      split_ifs with a1 a2 a3 a4
      · rw [a1, g12]
      · rw [a2, g14]
      · rw [a3, g13]
      · rw [a4, g15]
      · exact hf.var x (by simp [leaves, leafStep, Stmt.Assigns]; omega)
    · simp only [HState.setArr_arr, HState.setVar_arr]
      split_ifs with a1
      · rw [a1, gE]
      · exact hf.arr A (by simp [leaves, leafStep, Stmt.Writes]; exact a1)
  rw [hk, hσ']
  exact hQ

end GraphLinear.Routines.Local
