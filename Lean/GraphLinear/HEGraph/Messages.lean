import GraphLinear.HEGraph.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lex
import Mathlib.Order.WithBot

/-!
# Directed messages and colours

For a set `S` of seeds with names `nm`, the message of an arc (`kernel def::messages`) is the
least pair (length, seed name) over the nonbacktracking walks of length at most `R` that start at a
seed and end with the arc, or the missing symbol `⊤`. It is also given by the recursion of
`kernel lem::queue` (`msgRec`). A seed is coloured by its name; any other vertex by the two least
finite messages on its incoming arcs. The ambiguous vertices are those whose colour class has more
than one vertex.
-/

namespace GraphLinear.HEGraph

open Finset

/-- A message: a pair (walk length, seed name) in lexicographic order; `⊤` is the missing
symbol. -/
abbrev Msg := WithTop (ℕ ×ₗ ℕ)

/-- A message one arc longer. -/
def bump : Msg → Msg := WithTop.map fun p => toLex ((ofLex p).1 + 1, (ofLex p).2)

/-- Drop messages longer than `R`. -/
def cap (R : ℕ) (m : Msg) : Msg :=
  WithTop.recTopCoe ⊤ (fun p => if (ofLex p).1 ≤ R then (p : Msg) else ⊤) m

/-- The pair of a finite message (`(0, 0)` for the missing symbol, which never occurs where it is
used). -/
def msgVal (m : Msg) : ℕ × ℕ := ofLex (m.untopD (toLex (0, 0)))

/-- A colour of the kernel procedure: a seed name, or the sorted list of at most two pairs. -/
abbrev Colour := ℕ ⊕ List (ℕ × ℕ)

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]
variable (S : Finset V) (nm : V → ℕ)

/-- The pair `(t, a)` is realized at the arc `h`: some nonbacktracking walk of length `t` starts
at a seed named `a` and ends with `h`. -/
def Realizes (h : H) (t a : ℕ) : Prop :=
  ∃ s ∈ S, nm s = a ∧ ∃ w : List H, w.length = t ∧ X.IsNonbacktracking w ∧
    X.WalkFromTo s w (X.head h) ∧ w.getLast? = some h

open scoped Classical in
/-- The message of the arc `h` (`kernel def::messages`): the least pair (length, seed name) over
the nonbacktracking walks of length at most `R` that start at a seed and end with `h`; `⊤` if
there is none. -/
noncomputable def msgWalk (R : ℕ) (h : H) : Msg :=
  ((((range (R + 1)) ×ˢ (S.image nm)).filter fun p => X.Realizes S nm h p.1 p.2).image
    fun p => toLex p).min

/-- The message by the recursion of `kernel lem::queue`: an arc leaving a seed carries length one
and the seed's name; any other arc carries the least admissible incoming message lengthened by
one, where the only inadmissible incoming arc is its own reverse. The first argument bounds the
length. -/
def msgRec : ℕ → H → Msg
  | 0, _ => ⊤
  | t + 1, h =>
    if X.vtx h ∈ S then ((toLex (1, nm (X.vtx h)) : ℕ ×ₗ ℕ) : Msg)
    else (univ.filter fun h' => X.head h' = X.vtx h ∧ h' ≠ X.opp h).inf fun h' => bump (msgRec t h')

/-- The finite messages arriving at `v`, as a multiset over the arcs with head `v` (equal values on
two arcs count twice). -/
noncomputable def inMsgs (R : ℕ) (v : V) : Multiset Msg :=
  ((univ.filter fun h => X.head h = v).val.map (X.msgWalk S nm R)).filter (· ≠ ⊤)

/-- The colour `χ` (`kernel def::messages`): a seed keeps its name (tag `inl`); any other vertex
gets the sorted list of the two least finite messages on its incoming arcs, or the shorter list of
all of them (tag `inr`). -/
noncomputable def colour (R : ℕ) (v : V) : Colour :=
  if v ∈ S then Sum.inl (nm v)
  else Sum.inr (((X.inMsgs S nm R v).sort (· ≤ ·)).take 2 |>.map msgVal)

open scoped Classical in
/-- The vertices whose colour class has more than one vertex. -/
noncomputable def ambiguous [Fintype V] (R : ℕ) : Finset V :=
  univ.filter fun v => ∃ w, w ≠ v ∧ X.colour S nm R w = X.colour S nm R v

omit [DecidableEq H] in
/-- Membership in the ambiguous set. -/
theorem mem_ambiguous [Fintype V] {R : ℕ} {v : V} :
    v ∈ X.ambiguous S nm R ↔ ∃ w, w ≠ v ∧ X.colour S nm R w = X.colour S nm R v := by
  simp [ambiguous]

omit [DecidableEq H] in
/-- With names injective on the seeds, seeds have singleton colours. -/
theorem disjoint_ambiguous [Fintype V] (R : ℕ) (hnm : Set.InjOn nm S) :
    Disjoint S (X.ambiguous S nm R) := by
  rw [Finset.disjoint_left]
  intro v hv hamb
  obtain ⟨w, hwv, hc⟩ := (X.mem_ambiguous S nm).mp hamb
  simp only [colour, hv, ite_true] at hc
  by_cases hw : w ∈ S
  · simp only [hw, ite_true, Sum.inl.injEq] at hc
    exact hwv (hnm hw hv hc)
  · simp [hw] at hc

/-! ### Invariance under isomorphisms -/

section Iso

variable {X S nm} {W K : Type*} [DecidableEq W] [Fintype K] [DecidableEq K] {Y : HEGraph W K}
variable {S' : Finset W} {nm' : W → ℕ} (φ : X.Iso Y)

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
/-- Isomorphisms carry realized pairs to realized pairs when they carry seeds to seeds and keep
the names. -/
theorem Realizes.of_iso (hS : ∀ v, φ.vmap v ∈ S' ↔ v ∈ S) (hnm : ∀ v, nm' (φ.vmap v) = nm v)
    {h : H} {t a : ℕ} (hr : X.Realizes S nm h t a) : Y.Realizes S' nm' (φ.hmap h) t a := by
  obtain ⟨s, hs, rfl, w, hw, hnb, hwalk, hlast⟩ := hr
  refine ⟨φ.vmap s, (hS s).mpr hs, hnm s, w.map φ.hmap, by simpa using hw,
    φ.isNonbacktracking_map_iff.mpr hnb, ?_, by simp [hlast]⟩
  rw [φ.head_hmap]
  exact φ.walkFromTo_map_iff.mpr hwalk

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
/-- Isomorphisms preserve realized pairs when they carry seeds to seeds and keep the names. -/
theorem Iso.realizes_iff (hS : ∀ v, φ.vmap v ∈ S' ↔ v ∈ S) (hnm : ∀ v, nm' (φ.vmap v) = nm v)
    {h : H} {t a : ℕ} : Y.Realizes S' nm' (φ.hmap h) t a ↔ X.Realizes S nm h t a := by
  refine ⟨fun hr => ?_, Realizes.of_iso φ hS hnm⟩
  have hS' : ∀ w, φ.symm.vmap w ∈ S ↔ w ∈ S' := fun w => by
    rw [← hS, Iso.symm]
    simp
  have hnm' : ∀ w, nm (φ.symm.vmap w) = nm' w := fun w => by
    rw [← hnm, Iso.symm]
    simp
  simpa [Iso.symm] using Realizes.of_iso φ.symm hS' hnm' hr

omit [DecidableEq V] [Fintype H] [DecidableEq H] [DecidableEq W] [Fintype K] [DecidableEq K] in
/-- Isomorphisms preserve messages when they carry seeds to seeds and keep the names. -/
theorem Iso.msgWalk_eq (hS : ∀ v, φ.vmap v ∈ S' ↔ v ∈ S) (hnm : ∀ v, nm' (φ.vmap v) = nm v)
    (R : ℕ) (h : H) : Y.msgWalk S' nm' R (φ.hmap h) = X.msgWalk S nm R h := by
  have himg : S'.image nm' = S.image nm := by
    ext a
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨φ.vmap.symm w, (hS _).mp (by rwa [Equiv.apply_symm_apply]), ?_⟩
      rw [← hnm, Equiv.apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨φ.vmap v, (hS v).mpr hv, hnm v⟩
  unfold msgWalk
  rw [himg]
  congr 2
  classical
  exact filter_congr fun p _ => φ.realizes_iff hS hnm

omit [DecidableEq H] [DecidableEq K] in
/-- Isomorphisms preserve colours when they carry seeds to seeds and keep the names. -/
theorem Iso.colour_eq (hS : ∀ v, φ.vmap v ∈ S' ↔ v ∈ S) (hnm : ∀ v, nm' (φ.vmap v) = nm v)
    (R : ℕ) (v : V) : Y.colour S' nm' R (φ.vmap v) = X.colour S nm R v := by
  unfold colour
  by_cases hv : v ∈ S
  · rw [ite_eq_left ((hS v).mpr hv), ite_eq_left hv, hnm]
  · rw [ite_eq_right (fun h => hv ((hS v).mp h)), ite_eq_right hv]
    congr 4
    unfold inMsgs
    rw [φ.filter_univ_eq (p := fun h => X.head h = v) fun k => by
      rw [φ.head_hmap, φ.vmap.apply_eq_iff_eq]]
    rw [map_val, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun k _ => φ.msgWalk_eq hS hnm R k

omit [DecidableEq H] [DecidableEq K] in
/-- Isomorphisms preserve the ambiguous vertices when they carry seeds to seeds and keep the
names. -/
theorem Iso.mem_ambiguous [Fintype V] [Fintype W] (hS : ∀ v, φ.vmap v ∈ S' ↔ v ∈ S)
    (hnm : ∀ v, nm' (φ.vmap v) = nm v) (R : ℕ) (v : V) :
    φ.vmap v ∈ Y.ambiguous S' nm' R ↔ v ∈ X.ambiguous S nm R := by
  rw [HEGraph.mem_ambiguous, HEGraph.mem_ambiguous, φ.colour_eq hS hnm]
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨φ.vmap.symm w, fun h => hw (by rw [← h, Equiv.apply_symm_apply]), ?_⟩
    rw [← φ.colour_eq hS hnm, Equiv.apply_symm_apply, hc]
  · rintro ⟨w, hw, hc⟩
    exact ⟨φ.vmap w, fun h => hw (φ.vmap.injective h), by rw [φ.colour_eq hS hnm, hc]⟩

end Iso

end GraphLinear.HEGraph
