import GraphLinear.External.Hypotheses
import GraphLinear.Input.Spec
import GraphLinear.Relations.Canonizer
import GraphLinear.Structured.Arrays

/-!
# The canonization program of the Wiebking hypothesis as a function

`WiebkingHyp A j` (`model lem::relations`) provides a tape program `W`, a constant `κW` and an
isomorphism-invariant canonical form `F`; `WiebkingSpec A j W κW F` is its body for fixed
witnesses. Runs are unique (`HaltsIn.unique`) and the tape of the encoding of a permutation
determines the permutation (`listTape_permBits_injective`), so the number of steps and the
permutation that `W` writes on the encoding of a graph `K` on words of `w` bits are functions
`tapeTime w W K` and `tapeLabel w W K` (`Writes`, `Writes.unique`). For
`w ≥ κW ⌈log₂ (u + 2)⌉` the run exists, takes at most `f A j u` steps and relabels `K` to
`F u K` (`WiebkingSpec.writes`). Hence `tapeLabel w W` is a canonical labelling rule in the
sense of `model def::canonical` (`WiebkingSpec.isCanonical`): the labelling may depend on `w`
and on the numbering of `K`, the canonical copy `F u K` does not. The rule at the least
admissible word length is a `GraphCanonizer` (`WiebkingSpec.canonizer`).

The module also collects the facts about tapes used by the routines that prepare the input of
`W` and read its output: writing a list bit by bit (`listTape_append`), the cells of matrices
written row by row (`matBits`, `getElem?_matBits`), the encodings of graphs and permutations as
such matrices (`graphBits_eq_matBits`, `permBits_eq_matBits`), and erasing a tape cell by cell
(`eraseBelow`).
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured

/-! ### Tapes holding lists -/

theorem listTape_natCast (l : List Bool) (i : ℕ) : listTape l (i : ℤ) = l.getD i false := by
  simp [listTape]

@[simp] theorem listTape_nil : listTape [] = fun _ => false := by
  funext z
  simp [listTape]

/-- Writing the bit `β` into the first cell after the list `l` gives the tape of `l ++ [β]`. -/
theorem listTape_append (l : List Bool) (β : Bool) :
    Function.update (listTape l) (l.length : ℤ) β = listTape (l ++ [β]) := by
  funext z
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    simp [listTape_natCast]
  · simp only [listTape]
    split_ifs with hz
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
      split_ifs with hl
      · rfl
      · have : z.toNat ≠ l.length := fun e => h (by omega)
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

/-- Two lists of the same length with the same tape are equal. -/
theorem listTape_inj {l l' : List Bool} (hl : l.length = l'.length)
    (h : listTape l = listTape l') : l = l' := by
  refine List.ext_getElem hl fun i h₁ h₂ => ?_
  have := congrFun h (i : ℤ)
  rwa [listTape_natCast, listTape_natCast, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some, Option.getD_some] at this

/-- The tape `T` with the cells below `k` erased. -/
def eraseBelow (k : ℕ) (T : ℤ → Bool) : ℤ → Bool := fun z => if z < k then false else T z

theorem eraseBelow_zero_listTape (l : List Bool) : eraseBelow 0 (listTape l) = listTape l := by
  funext z
  simp only [eraseBelow, Nat.cast_zero]
  split_ifs with h
  · simp [listTape, not_le.2 h]
  · rfl

/-- Erasing one more cell. -/
theorem eraseBelow_succ (k : ℕ) (T : ℤ → Bool) :
    Function.update (eraseBelow k T) (k : ℤ) false = eraseBelow (k + 1) T := by
  funext z
  simp only [Function.update_apply, eraseBelow]
  split_ifs <;> first | rfl | omega

/-- A list tape erased below its length is blank. -/
theorem eraseBelow_length (l : List Bool) : eraseBelow l.length (listTape l) = fun _ => false := by
  funext z
  simp only [eraseBelow, listTape]
  split_ifs with h1 h2
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  · rfl

theorem eraseBelow_apply (k : ℕ) (T : ℤ → Bool) : eraseBelow k T k = T k := by
  simp [eraseBelow]

/-! ### Matrices written row by row -/

/-- The bits `g a b` of a `u × u` matrix, row by row. -/
def matBits (u : ℕ) (g : ℕ → ℕ → Bool) : List Bool :=
  (List.range u).flatMap fun a => (List.range u).map (g a)

/-- The entries of a concatenation of blocks of equal length `k`. -/
theorem getElem?_flatMap_block {α β : Type*} (l : List α) (g : α → List β) {k : ℕ}
    (hg : ∀ x ∈ l, (g x).length = k) {i j : ℕ} (hi : i < l.length) (hj : j < k) :
    (l.flatMap g)[i * k + j]? = (g l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := hg x (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [List.getElem?_append_left (show j < (g x).length by omega)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [hx]; nlinarith), hx,
        show (i + 1) * k + j - k = i * k + j by rw [Nat.succ_mul]; omega]
      exact ih (fun y hy => hg y (by simp [hy])) (by simpa using hi)

theorem length_flatMap_block {α β : Type*} (l : List α) (g : α → List β) {k : ℕ}
    (hg : ∀ x ∈ l, (g x).length = k) : (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, hg x (by simp),
      ih fun y hy => hg y (by simp [hy]), List.length_cons, Nat.succ_mul]
    omega

@[simp] theorem length_matBits (u : ℕ) (g : ℕ → ℕ → Bool) : (matBits u g).length = u * u := by
  rw [matBits, length_flatMap_block _ _ (k := u) (fun _ _ => by simp), List.length_range]

theorem getElem?_matBits {u a b : ℕ} (g : ℕ → ℕ → Bool) (ha : a < u) (hb : b < u) :
    (matBits u g)[a * u + b]? = some (g a b) := by
  rw [matBits, getElem?_flatMap_block _ _ (k := u) (fun _ _ => by simp) (by simpa using ha) hb]
  simp [hb]

/-- The bits of a matrix given on `Fin u` written with natural indices. -/
theorem flatMap_finRange_eq_matBits {u : ℕ} (h : Fin u → Fin u → Bool) (g : ℕ → ℕ → Bool)
    (hg : ∀ a b : Fin u, g a b = h a b) :
    ((List.finRange u).flatMap fun a => (List.finRange u).map fun b => h a b) = matBits u g := by
  rw [matBits, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_map]
  exact List.map_congr_left fun b _ => (hg a b).symm

/-! ### The encodings of graphs and permutations -/

/-- The encoding of a graph: `u` ones, a zero and the adjacency matrix row by row, for any bit
function `g` that agrees with adjacency on `[u]`. -/
theorem graphBits_eq_matBits {u : ℕ} (K : Graph u) (g : ℕ → ℕ → Bool)
    (hg : ∀ a b : Fin u, g a b = true ↔ K.Adj a b) :
    graphBits K = List.replicate u true ++ false :: matBits u g := by
  classical
  rw [graphBits, flatMap_finRange_eq_matBits _ g fun a b => ?_]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact hg a b

theorem length_graphBits {u : ℕ} (K : Graph u) : (graphBits K).length = u + 1 + u * u := by
  classical
  rw [graphBits_eq_matBits K (fun a b => if h : a < u ∧ b < u then
    decide (K.Adj ⟨a, h.1⟩ ⟨b, h.2⟩) else false) fun a b => by simp]
  simp
  ring

/-- The images of a permutation of `[u]` as a function on the natural numbers. -/
def permTab {u : ℕ} (π : Equiv.Perm (Fin u)) (a : ℕ) : ℕ := if h : a < u then π ⟨a, h⟩ else 0

theorem permTab_lt {u : ℕ} (π : Equiv.Perm (Fin u)) {a : ℕ} (ha : a < u) : permTab π a < u := by
  simp [permTab, ha]

/-- The encoding of a permutation: its permutation matrix. -/
theorem permBits_eq_matBits {u : ℕ} (π : Equiv.Perm (Fin u)) :
    permBits π = matBits u fun a b => decide (permTab π a = b) := by
  rw [permBits, flatMap_finRange_eq_matBits _ _ fun a b => ?_]
  simp [permTab, Fin.ext_iff]

theorem length_permBits {u : ℕ} (π : Equiv.Perm (Fin u)) : (permBits π).length = u * u := by
  rw [permBits_eq_matBits, length_matBits]

/-- The cell `(a, b)` of the encoding of `π` is set exactly when `π a = b`. -/
theorem getElem?_permBits {u a b : ℕ} (π : Equiv.Perm (Fin u)) (ha : a < u) (hb : b < u) :
    (permBits π)[a * u + b]? = some (decide (permTab π a = b)) := by
  rw [permBits_eq_matBits, getElem?_matBits _ ha hb]

theorem permBits_injective {u : ℕ} : Function.Injective (permBits (u := u)) := by
  intro π π' h
  ext a
  have := getElem?_permBits π a.2 (permTab_lt π' a.2)
  rw [h, getElem?_permBits π' a.2 (permTab_lt π' a.2)] at this
  simpa [permTab, eq_comm] using this

/-- The tape holding the encoding of a permutation determines the permutation. -/
theorem listTape_permBits_injective {u : ℕ} :
    Function.Injective fun π : Equiv.Perm (Fin u) => listTape (permBits π) :=
  fun π π' h => permBits_injective
    (listTape_inj (by rw [length_permBits, length_permBits]) h)

/-- The images `π 0, …, π (u - 1)` are the table of `permTab π`. -/
theorem permWords_eq_tab {u : ℕ} (π : Equiv.Perm (Fin u)) :
    Input.permWords π = tab u (permTab π) := by
  rw [Input.permWords, List.ofFn_eq_map, tab, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun a _ => by simp [permTab]

/-! ### The program of the hypothesis as a function -/

/-- The body of `WiebkingHyp A j` for the witnesses `W`, `κW` and `F`. -/
def WiebkingSpec (A j : ℕ) (W : Program) (κW : ℕ) (F : ∀ u, Graph u → Graph u) : Prop :=
  TapeProgram W ∧ (∀ u (K K' : Graph u), Nonempty (K ≃g K') → F u K = F u K') ∧
    ∀ (u w : ℕ) (K : Graph u), κW * Scales.b u ≤ w →
      ∃ (t : ℕ) (s : State), t ≤ Scales.f A j u ∧
        HaltsIn w W (tapeStart (listTape (graphBits K)) 0) t s ∧ s.head = 0 ∧
        ∃ π : Equiv.Perm (Fin u), K.map π.toEmbedding = F u K ∧ s.tape = listTape (permBits π)

theorem wiebkingHyp_iff {A j : ℕ} :
    WiebkingHyp A j ↔ ∃ W κW F, WiebkingSpec A j W κW F := Iff.rfl

/-- On words of `w` bits, the tape program `W` started at cell `0` on the encoding of `K` halts
after exactly `t` steps with the head at `0` and the encoding of `π` on the tape. -/
def Writes (w : ℕ) (W : Program) {u : ℕ} (K : Graph u) (t : ℕ) (π : Equiv.Perm (Fin u)) :
    Prop :=
  ∃ s : State, HaltsIn w W (tapeStart (listTape (graphBits K)) 0) t s ∧ s.head = 0 ∧
    s.tape = listTape (permBits π)

variable {w : ℕ} {W : Program} {u : ℕ}

/-- The number of steps and the permutation are unique. -/
theorem Writes.unique {K : Graph u} {t t' : ℕ} {π π' : Equiv.Perm (Fin u)}
    (h : Writes w W K t π) (h' : Writes w W K t' π') : t = t' ∧ π = π' := by
  obtain ⟨s, hs, -, hπ⟩ := h
  obtain ⟨s', hs', -, hπ'⟩ := h'
  obtain ⟨rfl, rfl⟩ := hs.unique hs'
  exact ⟨rfl, listTape_permBits_injective (hπ.symm.trans hπ')⟩

/-- The run of `W` on the encoding of `K`: its number of steps and the permutation it writes,
if it halts in this way (and `(0, 1)` otherwise). -/
noncomputable def tapeRun (w : ℕ) (W : Program) (K : Graph u) : ℕ × Equiv.Perm (Fin u) := by
  classical
  exact if h : ∃ p : ℕ × Equiv.Perm (Fin u), Writes w W K p.1 p.2 then h.choose else (0, 1)

/-- The number of steps of `W` on the encoding of `K`. -/
noncomputable def tapeTime (w : ℕ) (W : Program) (K : Graph u) : ℕ := (tapeRun w W K).1

/-- The permutation that `W` writes on the encoding of `K`. -/
noncomputable def tapeLabel (w : ℕ) (W : Program) (K : Graph u) : Equiv.Perm (Fin u) :=
  (tapeRun w W K).2

theorem writes_tapeRun {K : Graph u} {t : ℕ} {π : Equiv.Perm (Fin u)} (h : Writes w W K t π) :
    tapeTime w W K = t ∧ tapeLabel w W K = π := by
  classical
  have hex : ∃ p : ℕ × Equiv.Perm (Fin u), Writes w W K p.1 p.2 := ⟨(t, π), h⟩
  have hc := hex.choose_spec
  simp only [tapeTime, tapeLabel, tapeRun, hex, ↓reduceDIte]
  exact (hc.unique h)

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u}

/-- **What the hypothesis gives.** On words of at least `κW ⌈log₂ (u + 2)⌉` bits, `W` halts on
the encoding of every graph `K` on `[u]` within `f A j u` steps with the encoding of
`tapeLabel w W K` on the tape, and this permutation relabels `K` to its canonical form. -/
theorem WiebkingSpec.writes (h : WiebkingSpec A j W κW F) (hw : κW * Scales.b u ≤ w)
    (K : Graph u) :
    Writes w W K (tapeTime w W K) (tapeLabel w W K) ∧ tapeTime w W K ≤ Scales.f A j u ∧
      tapeLabel w W K • K = F u K := by
  obtain ⟨t, s, ht, hs, hh, π, hπ, htape⟩ := h.2.2 u w K hw
  obtain ⟨e1, e2⟩ := writes_tapeRun (W := W) ⟨s, hs, hh, htape⟩
  rw [e1, e2]
  exact ⟨⟨s, hs, hh, htape⟩, ht, by rw [smul_eq_map]; exact hπ⟩

/-- The canonical form of the hypothesis is an isomorphism invariant. -/
theorem WiebkingSpec.isCanonForm (h : WiebkingSpec A j W κW F) : Input.IsCanonForm F := h.2.1

/-- **The tape program is a canonical labelling rule** (`model def::canonical`) on every
admissible word length. -/
theorem WiebkingSpec.isCanonical (h : WiebkingSpec A j W κW F) (hw : κW * Scales.b u ≤ w) :
    IsCanonical (tapeLabel w W : Graph u → Equiv.Perm (Fin u)) := by
  intro σ K
  rw [(h.writes hw (σ • K)).2.2, (h.writes hw K).2.2]
  exact h.2.1 u _ _ ⟨(smulIso σ K).symm⟩

/-- The permutation written by `W` as an isomorphism from `K` onto its canonical form. -/
noncomputable def WiebkingSpec.labelIso (h : WiebkingSpec A j W κW F) (hw : κW * Scales.b u ≤ w)
    (K : Graph u) : K ≃g F u K :=
  isoOfSmulEq (h.writes hw K).2.2

@[simp] theorem WiebkingSpec.labelIso_apply (h : WiebkingSpec A j W κW F)
    (hw : κW * Scales.b u ≤ w) (K : Graph u) (v : Fin u) :
    h.labelIso hw K v = tapeLabel w W K v := rfl

/-- The tape program at the least admissible word length of every order is a graph
canonizer. -/
noncomputable def WiebkingSpec.canonizer (h : WiebkingSpec A j W κW F) :
    Relations.GraphCanonizer :=
  ⟨fun N => tapeLabel (κW * Scales.b N) W, fun _ => h.isCanonical le_rfl⟩

/-- `WiebkingHyp` yields a graph canonizer. -/
theorem nonempty_canonizer_of_wiebkingHyp (h : WiebkingHyp A j) :
    Nonempty Relations.GraphCanonizer := by
  obtain ⟨W, κW, F, hs⟩ := h
  exact ⟨WiebkingSpec.canonizer (W := W) (κW := κW) (F := F) hs⟩

end GraphLinear.Routines.Tape
