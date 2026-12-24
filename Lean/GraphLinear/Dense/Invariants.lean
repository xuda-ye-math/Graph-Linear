import GraphLinear.Dense.Layout
import GraphLinear.Dense.RefData
import GraphLinear.Dense.Tables
import GraphLinear.Routines.TapeSpec

/-!
# The invariants of the stages of the dense branch

What the block of the dense branch holds between its stages:

* `Selected`: after the selection phase, the success flag and the selection colouring;
* `PropAt k`: the state `k` of the propagation phase (propagation def::steps): the names, an
  enumeration of the active set with the colours and the codes of its members;
* `Named I`: the input of the residual completion (records prop::residual);
* `Comps I`: the global colours, the residual components and the table of their histogram;
* `BranchOut`: the result of the branch: the flag, the labelling array of an admissible output
  and the data a later run is compared with.

A run either records its own data or is compared with the data of an earlier run stored in a
separate block (`RefMode`, `RefIn`); `SizeRef` says that the compared sizes are readable.
-/

namespace GraphLinear.Dense

open Finset Scales Input Structured Refine Propagation Pilot Routines
open scoped Classical

variable {n : ℕ}

/-- After the selection phase: the success flag and, on success, the selection colouring. -/
structure Selected (v d : ℕ) (X : Graph n) (σ : HState) : Prop where
  flag : σ.var (v + 4) = if (selection X).isSome then 1 else 0
  col : ∀ c, selection X = some c → σ.arr d = List.ofFn c

/-- The state `k` of the propagation phase on the machine: the step counter, the names in their
order, and an enumeration `l` of the active set `S_{k-1}` with its length, the colours of its
members and the codes `stCode` of all vertices. -/
structure PropAt (v d : ℕ) (X : Graph n) (c : Fin n → ℕ) (k : ℕ) (σ : HState) : Prop where
  step : σ.var (v + 8) = k
  nn : σ.var (v + 6) = (stateAt X c k).names.length
  names : (σ.arr (d + 3)).take (stateAt X c k).names.length = (stateAt X c k).names.map (·.val)
  act : ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = Sset X c k ∧ σ.var (v + 7) = l.length ∧
    (σ.arr (d + 5)).take l.length = l.map (·.val) ∧
    (σ.arr (d + 6)).take l.length = l.map (colAt X c k) ∧
    σ.arr (d + 4) = tab n (stCode (l.map (·.val)))

/-- The number of active vertices of the state `k`. -/
theorem PropAt.na {v d : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {σ : HState}
    (h : PropAt v d X c k σ) : σ.var (v + 7) = #(Sset X c k) := by
  obtain ⟨l, hl, hs, hv, -⟩ := h.act
  rw [hv, ← hs, List.toFinset_card_of_nodup hl]

/-- A state of the propagation phase is kept by a change outside its variables and arrays. -/
theorem PropAt.of_ext {v d : ℕ} {X : Graph n} {c : Fin n → ℕ} {k : ℕ} {σ τ : HState}
    {V As : ℕ → Prop} {new : List ℕ} {e : ℕ} (h : PropAt v d X c k σ)
    (he : Ext V As new e σ τ) (hV : ∀ i, 6 ≤ i → i ≤ 8 → ¬ V (v + i))
    (hA : ∀ i, 3 ≤ i → i ≤ 6 → ¬ As (d + i)) : PropAt v d X c k τ := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h.act
  exact
    { step := (he.var _ (hV 8 (by omega) (by omega))).trans h.step
      nn := (he.var _ (hV 6 (by omega) (by omega))).trans h.nn
      names := by rw [he.arr _ (hA 3 (by omega) (by omega))]; exact h.names
      act := ⟨l, h1, h2, (he.var _ (hV 7 (by omega) (by omega))).trans h3,
        by rw [he.arr _ (hA 5 (by omega) (by omega))]; exact h4,
        by rw [he.arr _ (hA 6 (by omega) (by omega))]; exact h5,
        by rw [he.arr _ (hA 4 (by omega) (by omega))]; exact h6⟩ }

/-- The input of the residual completion on the machine: the names in their order, the marks
of the remaining vertices and the colours on the remaining vertices. -/
structure Named (v d : ℕ) (I : Residual.Input n) (σ : HState) : Prop where
  nn : σ.var (v + 6) = I.names.length
  names : (σ.arr (d + 3)).take I.names.length = I.names.map (·.val)
  marks : σ.arr (d + 4) = List.ofFn fun x : Fin n => if x ∈ Residual.rest I then 1 else 0
  cols : ∀ x ∈ Residual.rest I, (σ.arr d)[x.val]? = some (I.col x)

/-- The residual components on the machine: the input, the global colours `sigRank`, an
enumeration `Ts` of the components (each a list of its vertices) stored component by component
with the offsets of the components, and the table of the histogram. -/
structure Comps (v d : ℕ) (X : Graph n) (I : Residual.Input n) (σ : HState) : Prop where
  named : Named v d I σ
  sr : ∀ x ∈ Residual.rest I, (σ.arr (d + 10))[x.val]? = some (Residual.sigRank X I x)
  comps : ∃ Ts : List (List (Fin n)), (∀ T ∈ Ts, T.Nodup) ∧ (Ts.map List.toFinset).Nodup ∧
    (∀ T, T ∈ Residual.components X I ↔ T ∈ Ts.map List.toFinset) ∧
    σ.var (v + 9) = Ts.length ∧
    (σ.arr (d + 12)).take Ts.flatten.length = Ts.flatten.map (·.val) ∧
    (σ.arr (d + 13)).take (Ts.length + 1) =
      tab (Ts.length + 1) (offs (Ts.map fun T => T.map (·.val)))
  hist : σ.arr (d + 8) = tab (n + 1) fun i => (Residual.histogram X I).count i

/-- The components are kept by a change outside their variables and arrays. -/
theorem Comps.of_ext {v d : ℕ} {X : Graph n} {I : Residual.Input n} {σ τ : HState}
    {V As : ℕ → Prop} {new : List ℕ} {e : ℕ} (h : Comps v d X I σ)
    (he : Ext V As new e σ τ) (hV : ∀ i, 6 ≤ i → i ≤ 9 → ¬ V (v + i))
    (hA : ∀ i, i ≤ 13 → ¬ As (d + i)) : Comps v d X I τ := by
  obtain ⟨Ts, h1, h2, h3, h4, h5, h6⟩ := h.comps
  have hd : τ.arr d = σ.arr d := he.arr _ (hA 0 (by omega))
  exact
    { named :=
        { nn := (he.var _ (hV 6 (by omega) (by omega))).trans h.named.nn
          names := by rw [he.arr _ (hA 3 (by omega))]; exact h.named.names
          marks := by rw [he.arr _ (hA 4 (by omega))]; exact h.named.marks
          cols := fun x hx => by rw [hd]; exact h.named.cols x hx }
      sr := fun x hx => by rw [he.arr _ (hA 10 (by omega))]; exact h.sr x hx
      comps := ⟨Ts, h1, h2, h3, (he.var _ (hV 9 (by omega) (by omega))).trans h4,
        by rw [he.arr _ (hA 12 (by omega))]; exact h5,
        by rw [he.arr _ (hA 13 (by omega))]; exact h6⟩
      hist := by rw [he.arr _ (hA 8 (by omega))]; exact h.hist }

/-- The result of the branch on `X`: the success flag, and on success the labelling array of an
admissible output of the residual completion, the sizes of the active sets and the table of the
histogram (the data a later run is compared with). -/
structure BranchOut (v d : ℕ) (C : Relations.GraphCanonizer) (X : Graph n) (σ : HState) :
    Prop where
  flag : σ.var (v + 4) = if (selection X).isSome then 1 else 0
  out : ∀ c, selection X = some c →
    (∃ π : Equiv.Perm (Fin n),
      Residual.IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X (residualInput X c) π ∧
        σ.arr (d + 9) = permWords π) ∧
    (∀ k ≤ b n, (σ.arr (d + 7))[k]? = some #(Sset X c k)) ∧
    σ.arr (d + 8) = tab (n + 1) fun i => (Residual.histogram X (residualInput X c)).count i

/-- The compared data `R` of an earlier run are stored in the block `vref`, `dref`. -/
structure RefIn (vref dref n : ℕ) (R : RefData) (σ : HState) : Prop where
  flag : σ.var (vref + 4) = if R.flag then 1 else 0
  size : R.flag = true → ∀ k ≤ b n, (σ.arr (dref + 7))[k]? = some (R.size k)
  hist : R.flag = true → σ.arr (dref + 8) = tab (n + 1) R.hist

/-- The result of the branch stores the compared data of its run. -/
theorem BranchOut.refIn {v d : ℕ} {C : Relations.GraphCanonizer} {X : Graph n} {σ : HState}
    (h : BranchOut v d C X σ) : RefIn v d n (refOf X) σ := by
  cases hsel : selection X with
  | none =>
    exact ⟨by simpa [refOf, hsel] using h.flag, by simp [refOf, hsel], by simp [refOf, hsel]⟩
  | some c =>
    obtain ⟨-, h2, h3⟩ := h.out c hsel
    refine ⟨by simpa [refOf, hsel] using h.flag, fun _ k hk => ?_, fun _ => ?_⟩
    · simpa [refOf, colOrZero_of_eq_some hsel] using h2 k hk
    · simpa [refOf, propInput_of_eq_some hsel] using h3

/-- The two modes of a run: it records (the compared data are its own and live in its own
block), or it compares with the data of an earlier run stored in a separate block. -/
def RefMode (v d vref dref : ℕ) (X : Graph n) (R : RefData) (σ : HState) : Prop :=
  (vref = v ∧ dref = d ∧ R = refOf X) ∨
    ((vref + 200 ≤ v ∨ v + 200 ≤ vref) ∧ (dref + 100 ≤ d ∨ d + 100 ≤ dref) ∧
      RefIn vref dref n R σ)

/-- The sizes compared by the steps are readable: the run records, or they are stored in a
separate block. -/
def SizeRef (d dref : ℕ) (X : Graph n) (c : Fin n → ℕ) (R : ℕ → ℕ) (σ : HState) : Prop :=
  (dref = d ∧ ∀ k, R k = #(Sset X c k)) ∨
    ((dref + 100 ≤ d ∨ d + 100 ≤ dref) ∧ ∀ k ≤ b n, (σ.arr (dref + 7))[k]? = some (R k))

section Modes

variable {v d vref dref lo : ℕ} {L : Prop} {X : Graph n} {R : RefData} {σ τ : HState}
  {c : Fin n → ℕ}

/-- A stage keeps the mode. -/
theorem RefMode.of_fr (h : RefMode v d vref dref X R σ) (hf : Fr lo L v d σ τ) :
    RefMode v d vref dref X R τ := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, ?_, fun hfl k hk => ?_, fun hfl => ?_⟩
    · rw [hf.ext.var _ (by simp only [win]; omega)]; exact h3.flag
    · rw [hf.ext.arr _ (by omega)]; exact h3.size hfl k hk
    · rw [hf.ext.arr _ (by omega)]; exact h3.hist hfl

/-- The flag of the compared data is readable after the selection phase. -/
theorem RefMode.flag (h : RefMode v d vref dref X R σ) (hS : Selected v d X σ) :
    σ.var (vref + 4) = if R.flag then 1 else 0 := by
  rcases h with ⟨rfl, -, rfl⟩ | ⟨-, -, h3⟩
  · exact hS.flag
  · exact h3.flag

/-- The sizes of the compared data are readable when both selections succeed. -/
theorem RefMode.sizeRef (h : RefMode v d vref dref X R σ) (hsel : selection X = some c)
    (hfl : R.flag = true) : SizeRef d dref X c R.size σ := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h2, h3⟩
  · exact Or.inl ⟨rfl, fun k => by simp [refOf, colOrZero_of_eq_some hsel]⟩
  · exact Or.inr ⟨h2, h3.size hfl⟩

/-- The table of the histogram of the compared data is readable after the components are
found. -/
theorem RefMode.hist (h : RefMode v d vref dref X R σ) (hsel : selection X = some c)
    (hfl : R.flag = true) (hC : Comps v d X (residualInput X c) σ) :
    σ.arr (dref + 8) = tab (n + 1) R.hist := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, -, h3⟩
  · rw [hC.hist]
    exact tab_congr fun i _ => by simp [refOf, propInput_of_eq_some hsel]
  · exact h3.hist hfl

/-- A stage keeps the readable sizes. -/
theorem SizeRef.of_fr {S : ℕ → ℕ} (h : SizeRef d dref X c S σ) (hf : Fr lo L v d σ τ) :
    SizeRef d dref X c S τ := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, fun k hk => by rw [hf.ext.arr _ (by omega)]; exact h2 k hk⟩

/-- After the number of active vertices of the state `j` is stored in the array of the sizes,
the size `S j` of the compared data is read at `j` in the block of the compared data. -/
theorem SizeRef.read_after_store {S : ℕ → ℕ} {j : ℕ} (h : SizeRef d dref X c S σ)
    (hj : j ≤ b n) (hlen : (σ.arr (d + 7)).length = b n + 1) (hk : σ.var (v + 8) = j)
    (hna : σ.var (v + 7) = #(Sset X c j)) :
    ((σ.setArr (d + 7) ((σ.arr (d + 7)).set (σ.var (v + 8)) (σ.var (v + 7)))).arr
      (dref + 7))[j]? = some (S j) := by
  rcases h with ⟨rfl, hR⟩ | ⟨hsep, hR⟩
  · simp only [HState.setArr_arr, ↓reduceIte, hk, hna]
    rw [List.getElem?_set_self (by rw [hlen]; omega), hR]
  · simp only [HState.setArr_arr, show dref + 7 ≠ d + 7 by omega, ↓reduceIte]
    exact hR j hj

end Modes

/-- The mode is kept by a change inside the block of the run. -/
theorem RefMode.of_ext {v d vref dref : ℕ} {X : Graph n} {R : RefData} {σ τ : HState}
    {V As : ℕ → Prop}
    {new : List ℕ} {e : ℕ} (h : RefMode v d vref dref X R σ) (he : Ext V As new e σ τ)
    (hV : ∀ x, V x → win v 0 200 x) (hA : ∀ B, As B → d ≤ B ∧ B < d + 100) :
    RefMode v d vref dref X R τ := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · have hv : τ.var (vref + 4) = σ.var (vref + 4) :=
      he.var _ fun hx => by have := hV _ hx; simp only [win] at this; omega
    have h7 : τ.arr (dref + 7) = σ.arr (dref + 7) :=
      he.arr _ fun hx => by have := hA _ hx; omega
    have h8 : τ.arr (dref + 8) = σ.arr (dref + 8) :=
      he.arr _ fun hx => by have := hA _ hx; omega
    exact Or.inr ⟨h1, h2, hv.trans h3.flag, fun hfl k hk => by rw [h7]; exact h3.size hfl k hk,
      fun hfl => by rw [h8]; exact h3.hist hfl⟩

/-- The result of the branch gives an admissible output of the second procedure on success of
the selection. -/
theorem BranchOut.secondOutput {v d : ℕ} {C : Relations.GraphCanonizer} {X : Graph n}
    {σ : HState}
    (h : BranchOut v d C X σ) {c : Fin n → ℕ} (hsel : selection X = some c) :
    ∃ π : Equiv.Perm (Fin n), SecondOutput C X π ∧ σ.arr (d + 9) = permWords π := by
  obtain ⟨⟨π, hπ, harr⟩, -⟩ := h.out c hsel
  exact ⟨π, secondOutput_of_isOutput hsel hπ, harr⟩

end GraphLinear.Dense
