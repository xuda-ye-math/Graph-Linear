import GraphLinear.Phases.Canonical

/-!
# The counted cost of the second procedure

components lem::order: phase `i` with `u` active vertices and `h` ones of `A` inside the active
set costs `t (u + h) + ∑_{X removed} f(|X|)` (`phaseWork`, `phaseCalls`); the counted cost of
the phases is the sum over the phases (`phaseCount`). components thm::independent: the counted
cost of the second procedure is `n + m` for the naming, its tests and the preparation, then the
phases on the unnamed part, or the call on the whole graph when the naming declines
(`indepCount`). The counted cost is an isomorphism invariant (`indepCount_iso`).
-/

namespace GraphLinear.Phases

open Finset Blocks Components Scales
open scoped Classical

variable {n : ℕ}

/-! ### Definitions -/

/-- components lem::order: the counted work of phase `i` outside the general calls, `t (u + h)`
with `t = 2 ^ i`, `u` the active order and `h` the number of ones of the fixed matrix inside the
active set at the start of the phase (ordered pairs; a loop counts once). It is zero when no
vertex is active. -/
noncomputable def phaseWork (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ :=
  2 ^ i * (#(actAt A s₀ i) + onesOn A (actAt A s₀ i))

/-- components lem::order: the cost `∑ fc |X|` of the general calls of phase `i`, over the
removed components `X`. -/
noncomputable def phaseCalls (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) (i : ℕ) : ℕ :=
  Pieces.calls fc (cutAt A s₀ i) (removedAt A s₀ i)

/-- **components lem::order, the counted cost of the phases**: the sum over the phases of
`t (u + h) + ∑_{X removed} fc |X|`. The phases `i ≥ b n` have no active vertex and contribute
nothing (`phaseCount_eq_sum`). -/
noncomputable def phaseCount (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) : ℕ :=
  ∑ i ∈ range (b n), (phaseWork A s₀ i + phaseCalls fc A s₀ i)

/-- The counted cost of the second procedure after the naming: the general call on the whole
graph when the naming declines, and the counted cost of the phases on the unnamed part
otherwise. -/
noncomputable def restCount (a j : ℕ) (N : NamingRule) (G : Graph n) : ℕ :=
  (N.sides G).elim (f a j n) fun I => phaseCount (f a j) (matOf G I) (stateOf G I)

/-- **The counted cost of the second procedure** (components thm::independent), a pure function
of the graph: `n + m` for the naming, its tests and
the preparation of the phases (`|E(J)| ≤ m`), then `restCount`. The constants `a`, `j` are those
of the bound `f a j` of the exact routine. -/
noncomputable def indepCount (a j : ℕ) (N : NamingRule) (G : Graph n) : ℕ :=
  n + Input.edgeCount G + restCount a j N G

/-! ### Basic facts -/



/-- A phase without active vertex does no work. -/
theorem phaseWork_of_empty {A : Mat n} {s₀ : State n} {i : ℕ} (h : actAt A s₀ i = ∅) :
    phaseWork A s₀ i = 0 := by
  unfold phaseWork
  rw [h]
  simp [onesOn]

/-- A phase that removes no vertex makes no general call. -/
theorem phaseCalls_of_empty (fc : ℕ → ℕ) {A : Mat n} {s₀ : State n} {i : ℕ}
    (h : removedAt A s₀ i = ∅) : phaseCalls fc A s₀ i = 0 := by
  unfold phaseCalls Pieces.calls
  rw [h]
  simp [comps]

/-- The sum over the phases may be taken over any range that contains the `b n` first phases
(the loop of the machine runs until no vertex is active). -/
theorem phaseCount_eq_sum (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) {B : ℕ} (hB : b n ≤ B) :
    phaseCount fc A s₀ = ∑ i ∈ range B, (phaseWork A s₀ i + phaseCalls fc A s₀ i) := by
  unfold phaseCount
  refine sum_subset (range_mono hB) fun i _ hi => ?_
  have hi' : b n ≤ i := by simpa using hi
  rw [phaseWork_of_empty (actAt_eq_empty A s₀ hi'),
    phaseCalls_of_empty fc (removedAt_eq_empty A s₀ hi'), Nat.add_zero]

/-- records lem::pieces through the histogram: the cost of the general calls of a phase is a
function of the component order histogram of `E_i` (which is compared before the first call). -/
theorem phaseCalls_eq_hist (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) (i : ℕ) :
    phaseCalls fc A s₀ i = (((histAt A s₀ i).filter (· ≤ 2 * 2 ^ i)).map fc).sum :=
  Pieces.calls_small fc (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i)

/-- The histogram of a phase fixes the next active order. -/
theorem card_actAt_succ (A : Mat n) (s₀ : State n) (i : ℕ) :
    #(actAt A s₀ (i + 1)) + ((histAt A s₀ i).filter (· ≤ 2 * 2 ^ i)).sum = #(actAt A s₀ i) := by
  have h1 : #(removedAt A s₀ i) = ((histAt A s₀ i).filter (· ≤ 2 * 2 ^ i)).sum :=
    Pieces.card_small (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i)
  rw [actAt_succ, ← h1]
  exact card_sdiff_add_card_eq_card (removedAt_subset A s₀ i)

/-- components prop::marked, "the general calls together cost at most `u f(2t)`". -/
theorem phaseCalls_le {fc : ℕ → ℕ} (hf : Monotone fc) (A : Mat n) (s₀ : State n) (i : ℕ) :
    phaseCalls fc A s₀ i ≤ #(removedAt A s₀ i) * fc (2 * 2 ^ i) :=
  Pieces.calls_small_le hf (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i)

/-- records lem::pieces inside a phase: the counted cost of ordering the removed components is
at most twice the work of the phase plus its general calls (`E_i` has at most `2 h` ones,
refinement lem::cut). -/
theorem piecesCount_le (fc : ℕ → ℕ) (A : Mat n) (s₀ : State n) (i : ℕ) :
    Pieces.count fc (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i) ≤
      2 * phaseWork A s₀ i + phaseCalls fc A s₀ i := by
  have h1 : onesOn (cutAt A s₀ i) (actAt A s₀ i) ≤ 2 * onesOn A (actAt A s₀ i) :=
    onesOn_cut_le A _ _ _
  have h2 : 1 * (#(actAt A s₀ i) + onesOn A (actAt A s₀ i)) ≤
      2 ^ i * (#(actAt A s₀ i) + onesOn A (actAt A s₀ i)) :=
    Nat.mul_le_mul_right _ Nat.one_le_two_pow
  have h3 : Pieces.calls fc (cutAt A s₀ i) (Pieces.small (cutAt A s₀ i) (actAt A s₀ i) (2 * 2 ^ i))
      = phaseCalls fc A s₀ i := rfl
  rw [Pieces.count, h3, phaseWork]
  omega

/-- On a decline the part after the naming is the call on the whole graph. -/
theorem restCount_of_fails (a j : ℕ) (N : NamingRule) {G : Graph n} (h : Fails N G) :
    restCount a j N G = f a j n := by
  unfold Fails at h
  simp [restCount, h]

/-- On a successful naming the part after the naming is the counted cost of the phases. -/
theorem restCount_of_sides (a j : ℕ) (N : NamingRule) {G : Graph n} {I : Residual.Input n}
    (h : N.sides G = some I) :
    restCount a j N G = phaseCount (f a j) (matOf G I) (stateOf G I) := by
  simp [restCount, h]

/-- On a decline the counted cost is that of the naming attempt and of the call on the whole
graph. -/
theorem indepCount_of_fails (a j : ℕ) (N : NamingRule) {G : Graph n} (h : Fails N G) :
    indepCount a j N G = n + Input.edgeCount G + f a j n := by
  rw [indepCount, restCount_of_fails a j N h]

/-- On a decline the counted cost covers the naming attempt and the call on the whole graph. -/
theorem le_indepCount_of_fails (a j : ℕ) (N : NamingRule) {G : Graph n} (h : Fails N G) :
    n + Input.edgeCount G + f a j n ≤ indepCount a j N G :=
  (indepCount_of_fails a j N h).ge

/-- On a successful naming the counted cost is `n + m` and the counted cost of the phases on the
unnamed part. -/
theorem indepCount_of_sides (a j : ℕ) (N : NamingRule) {G : Graph n} {I : Residual.Input n}
    (h : N.sides G = some I) :
    indepCount a j N G =
      n + Input.edgeCount G + phaseCount (f a j) (matOf G I) (stateOf G I) := by
  rw [indepCount, restCount_of_sides a j N h]

/-! ### Monotonicity in the bound of the local calls -/

/-- The counted cost of the phases is monotone in the cost of the general calls. -/
theorem phaseCount_mono {fc fc' : ℕ → ℕ} (h : ∀ k, fc k ≤ fc' k) (A : Mat n) (s₀ : State n) :
    phaseCount fc A s₀ ≤ phaseCount fc' A s₀ := by
  unfold phaseCount phaseCalls Pieces.calls
  exact sum_le_sum fun i _ => Nat.add_le_add_left (sum_le_sum fun T _ => h #T) _

/-- The part after the naming is monotone in the constant `a` of the bound `f a j`. -/
theorem restCount_mono {a a' : ℕ} (j : ℕ) (h : a ≤ a') (N : NamingRule) (G : Graph n) :
    restCount a j N G ≤ restCount a' j N G := by
  rcases hI : N.sides G with _ | I
  · rw [restCount_of_fails a j N hI, restCount_of_fails a' j N hI]
    exact f_mono_A j n h
  · rw [restCount_of_sides a j N hI, restCount_of_sides a' j N hI]
    exact phaseCount_mono (fun k => f_mono_A j k h) _ _

/-- **The counted cost of the second procedure is monotone in the constant `a` of the bound
`f a j` of the local calls and of the call on the whole graph.** -/
theorem indepCount_mono {a a' : ℕ} (j : ℕ) (h : a ≤ a') (N : NamingRule) (G : Graph n) :
    indepCount a j N G ≤ indepCount a' j N G :=
  Nat.add_le_add_left (restCount_mono j h N G) _

/-! ### Invariance (components lem::order: every counted quantity is an isomorphism
invariant) -/

/-- The matrix of a copy inside the active set of a phase. -/
theorem IsCopy.mat_actAt {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) {x y : Fin n} (hx : x ∈ actAt A s₀ i)
    (hy : y ∈ actAt A s₀ i) : A' (σ x) (σ y) = A x y :=
  (h.stateAt_copy i).mat x hx y hy

theorem IsCopy.card_actAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) : #(actAt A' s₀' i) = #(actAt A s₀ i) := by
  rw [h.actAt_eq, card_map]

theorem IsCopy.onesOn_actAt_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) :
    onesOn A' (actAt A' s₀' i) = onesOn A (actAt A s₀ i) := by
  rw [h.actAt_eq]
  exact onesOn_copy fun x hx y hy => h.mat_actAt i hx hy

theorem IsCopy.phaseWork_eq {σ : Equiv.Perm (Fin n)} {A A' : Mat n} {s₀ s₀' : State n}
    (h : IsCopy σ A A' s₀ s₀') (i : ℕ) : phaseWork A' s₀' i = phaseWork A s₀ i := by
  unfold phaseWork
  rw [h.card_actAt_eq, h.onesOn_actAt_eq]

theorem IsCopy.phaseCalls_eq (fc : ℕ → ℕ) {σ : Equiv.Perm (Fin n)} {A A' : Mat n}
    {s₀ s₀' : State n} (h : IsCopy σ A A' s₀ s₀') (i : ℕ) :
    phaseCalls fc A' s₀' i = phaseCalls fc A s₀ i := by
  unfold phaseCalls
  rw [h.removedAt_eq]
  exact Pieces.calls_copy fc fun x hx y hy =>
    h.cutAt_eq i (removedAt_subset A s₀ i hx) (removedAt_subset A s₀ i hy)

/-- The counted cost of the phases of a copy. -/
theorem IsCopy.phaseCount_eq (fc : ℕ → ℕ) {σ : Equiv.Perm (Fin n)} {A A' : Mat n}
    {s₀ s₀' : State n} (h : IsCopy σ A A' s₀ s₀') : phaseCount fc A' s₀' = phaseCount fc A s₀ := by
  unfold phaseCount
  exact sum_congr rfl fun i _ => by rw [h.phaseWork_eq, h.phaseCalls_eq]

/-- The part after the naming of a relabelled graph. -/
theorem restCount_smul (a j : ℕ) (N : NamingRule) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    restCount a j N (σ • G) = restCount a j N G := by
  have hs := N.sides_smul σ G
  rcases hI : N.sides G with _ | I
  · rw [hI] at hs
    have hs' : N.sides (σ • G) = none := hs
    rw [restCount_of_fails a j N hI, restCount_of_fails a j N hs']
  · rw [hI] at hs
    have hs' : N.sides (σ • G) = some (σ • I) := hs
    rw [restCount_of_sides a j N hI, restCount_of_sides a j N hs']
    exact (isCopy_matOf σ G I).phaseCount_eq (f a j)

/-- The counted cost of a relabelled graph. -/
theorem indepCount_smul (a j : ℕ) (N : NamingRule) (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    indepCount a j N (σ • G) = indepCount a j N G := by
  unfold indepCount
  rw [restCount_smul, ← Input.edgeCount_iso (smulIso σ G)]

/-- **The counted cost of the second procedure is an isomorphism invariant.** -/
theorem indepCount_iso (a j : ℕ) (N : NamingRule) {G G' : Graph n} (φ : G ≃g G') :
    indepCount a j N G' = indepCount a j N G := by
  rw [← φ.toEquiv_smul]
  exact indepCount_smul a j N _ G

end GraphLinear.Phases
