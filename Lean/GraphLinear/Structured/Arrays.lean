import GraphLinear.Structured.Logic
import GraphLinear.Structured.Layout

/-!
# Arrays

Reasoning about the arrays of structured programs.

* **Tables.** An array is a list of words; `tab n f = [f 0, …, f (n - 1)]` views it as a
  function on `[n]`, and loads, stores and pushes become evaluation, `Function.update` and
  extension of the function (`getD_tab`, `set_tab`, `tab_succ`).
* **Frames by syntax.** `Stmt.Writes s A` (a store into, a push onto or a scope of `A`),
  `Stmt.Pushes s A`, `Stmt.Reads`, `Stmt.Prints` and `Stmt.Moves` over-approximate the effects
  of `s`. A run leaves unchanged every array that `s` does not write, the input if `s` does not
  read, the output if `s` does not print, and the tape if `s` does not move it (`Exec.frame`,
  `WP.frame'`). A run keeps the length of every live array that it does not push onto, so a
  statement without pushes onto live arrays keeps the number of used cells (`Exec.used_eq`).
* **Used cells.** The number of cells of the live arrays after a store, a push, an allocation
  and a release (`HState.used_setArr`, `used_setArr_top`, `used_append`, `used_alloc`,
  `used_free`).
* **Word bounds.** On words of `wordSize κ n` bits every number below `(n + 2) ^ κ` is a word,
  and so is `C (n + m + 1)` for `m ≤ n²` once `C ≤ 2 ^ (κ - 2)`
  (`linear_lt_two_pow_wordSize`): the value and index bounds of a linear-time routine on a
  graph of order `n` follow from one hypothesis.
-/

namespace GraphLinear.Structured

open Machine

/-! ### Tables -/

/-- The list `[f 0, …, f (n - 1)]`: an array of length `n` viewed as a function. -/
def tab (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).map f

@[simp] theorem length_tab (n : ℕ) (f : ℕ → ℕ) : (tab n f).length = n := by simp [tab]

@[simp] theorem tab_zero (f : ℕ → ℕ) : tab 0 f = [] := rfl

theorem tab_succ (n : ℕ) (f : ℕ → ℕ) : tab (n + 1) f = tab n f ++ [f n] := by
  simp [tab, List.range_succ]

theorem getElem?_tab {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) : (tab n f)[i]? = some (f i) := by
  simp [tab, List.getElem?_range hi]

theorem getD_tab {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) : (tab n f)[i]?.getD 0 = f i := by
  rw [getElem?_tab f hi, Option.getD_some]

theorem tab_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem set_tab (n i : ℕ) (f : ℕ → ℕ) (v : ℕ) :
    (tab n f).set i v = tab n (Function.update f i v) := by
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [tab, List.getElem_set, List.getElem_map, List.getElem_range, Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem replicate_eq_tab (n : ℕ) : List.replicate n 0 = tab n fun _ => 0 := by
  simp [tab]

/-- A list of length `n` is the table of its entries. -/
theorem eq_tab {L : List ℕ} {n : ℕ} (hL : L.length = n) : L = tab n fun i => L[i]?.getD 0 := by
  subst hL
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp [tab, List.getElem?_eq_getElem h₁]

/-! ### Syntactic effects -/

/-- The arrays a statement may change: by a store, a push or a scope. -/
def Stmt.Writes : Stmt → ℕ → Prop
  | .store A _ _, B => B = A
  | .push A _, B => B = A
  | .scope A _ s, B => B = A ∨ s.Writes B
  | .seq s t, B => s.Writes B ∨ t.Writes B
  | .ite _ s t, B => s.Writes B ∨ t.Writes B
  | .loop _ s, B => s.Writes B
  | _, _ => False

/-- The arrays a statement may push onto. -/
def Stmt.Pushes : Stmt → ℕ → Prop
  | .push A _, B => B = A
  | .scope _ _ s, B => s.Pushes B
  | .seq s t, B => s.Pushes B ∨ t.Pushes B
  | .ite _ s t, B => s.Pushes B ∨ t.Pushes B
  | .loop _ s, B => s.Pushes B
  | _, _ => False

/-- The statement may read input. -/
def Stmt.Reads : Stmt → Prop
  | .read _ => True
  | .scope _ _ s => s.Reads
  | .seq s t => s.Reads ∨ t.Reads
  | .ite _ s t => s.Reads ∨ t.Reads
  | .loop _ s => s.Reads
  | _ => False

/-- The statement may write output. -/
def Stmt.Prints : Stmt → Prop
  | .write _ => True
  | .scope _ _ s => s.Prints
  | .seq s t => s.Prints ∨ t.Prints
  | .ite _ s t => s.Prints ∨ t.Prints
  | .loop _ s => s.Prints
  | _ => False

/-- The statement may change the tape or move its head. -/
def Stmt.Moves : Stmt → Prop
  | .twrite _ => True
  | .tmove _ => True
  | .tapeCall _ => True
  | .scope _ _ s => s.Moves
  | .seq s t => s.Moves ∨ t.Moves
  | .ite _ s t => s.Moves ∨ t.Moves
  | .loop _ s => s.Moves
  | _ => False

/-- The parts of the state that a run of `s` from `σ` to `σ'` leaves unchanged, by the
syntax of `s`. -/
structure Frame (s : Stmt) (σ σ' : HState) : Prop where
  var : ∀ x, ¬ s.Assigns x → σ'.var x = σ.var x
  arr : ∀ A, ¬ s.Writes A → σ'.arr A = σ.arr A
  live : σ'.live = σ.live
  inp : ¬ s.Reads → σ'.inp = σ.inp
  out : ¬ s.Prints → σ'.out = σ.out
  tape : ¬ s.Moves → σ'.tape = σ.tape ∧ σ'.head = σ.head

variable {w : ℕ}

theorem Exec.arr_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') {A : ℕ}
    (hA : ¬ s.Writes A) : σ'.arr A = σ.arr A := by
  induction h with
  | store B i y σ _ => simp only [Stmt.Writes] at hA; simp [Function.update_of_ne hA]
  | push B y σ _ _ => simp only [Stmt.Writes] at hA; simp [Function.update_of_ne hA]
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Writes, not_or] at hA
    rw [ih₂ hA.2, ih₁ hA.1]
  | iteT _ _ ih => simp only [Stmt.Writes, not_or] at hA; exact ih hA.1
  | iteF _ _ ih => simp only [Stmt.Writes, not_or] at hA; exact ih hA.2
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂ hA, ih₁ hA]
  | scope _ _ _ ih =>
    simp only [Stmt.Writes, not_or] at hA
    simp only [HState.free_arr, HState.alloc_arr, hA.1, ↓reduceIte, ih hA.2]
  | _ => rfl

theorem Exec.inp_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    (hs : ¬ s.Reads) : σ'.inp = σ.inp := by
  induction h with
  | read => simp [Stmt.Reads] at hs
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Reads, not_or] at hs
    rw [ih₂ hs.2, ih₁ hs.1]
  | iteT _ _ ih => simp only [Stmt.Reads, not_or] at hs; exact ih hs.1
  | iteF _ _ ih => simp only [Stmt.Reads, not_or] at hs; exact ih hs.2
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂ hs, ih₁ hs]
  | scope _ _ _ ih => exact ih hs
  | _ => rfl

theorem Exec.out_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    (hs : ¬ s.Prints) : σ'.out = σ.out := by
  induction h with
  | write => simp [Stmt.Prints] at hs
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Prints, not_or] at hs
    rw [ih₂ hs.2, ih₁ hs.1]
  | iteT _ _ ih => simp only [Stmt.Prints, not_or] at hs; exact ih hs.1
  | iteF _ _ ih => simp only [Stmt.Prints, not_or] at hs; exact ih hs.2
  | loopT _ _ _ ih₁ ih₂ => rw [ih₂ hs, ih₁ hs]
  | scope _ _ _ ih => exact ih hs
  | _ => rfl

theorem Exec.tape_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    (hs : ¬ s.Moves) : σ'.tape = σ.tape ∧ σ'.head = σ.head := by
  induction h with
  | twrite => simp [Stmt.Moves] at hs
  | tmove => simp [Stmt.Moves] at hs
  | tapeCall => simp [Stmt.Moves] at hs
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.Moves, not_or] at hs
    rw [(ih₂ hs.2).1, (ih₁ hs.1).1, (ih₂ hs.2).2, (ih₁ hs.1).2]
    exact ⟨rfl, rfl⟩
  | iteT _ _ ih => simp only [Stmt.Moves, not_or] at hs; exact ih hs.1
  | iteF _ _ ih => simp only [Stmt.Moves, not_or] at hs; exact ih hs.2
  | loopT _ _ _ ih₁ ih₂ =>
    rw [(ih₂ hs).1, (ih₁ hs).1, (ih₂ hs).2, (ih₁ hs).2]
    exact ⟨rfl, rfl⟩
  | scope _ _ _ ih => exact ih hs
  | _ => exact ⟨rfl, rfl⟩

/-- **Frame rule by syntax.** -/
theorem Exec.frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') : Frame s σ σ' :=
  ⟨fun _ hx => h.var_frame hx, fun _ hA => h.arr_frame hA, h.live_eq, h.inp_frame,
    h.out_frame, h.tape_frame⟩

/-- **Frame rule by syntax**, for weakest preconditions. -/
theorem WP.frame' {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (h : WP w s Q σ) :
    WP w s (fun c σ' => Q c σ' ∧ Frame s σ σ') σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, he.frame⟩

/-- A run keeps the length of every live array that it does not push onto. -/
theorem Exec.length_frame {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') {A : ℕ}
    (hA : A ∈ σ.live) (hs : ¬ s.Pushes A) : (σ'.arr A).length = (σ.arr A).length := by
  induction h with
  | store B i y σ _ =>
    simp only [Function.update_apply]
    split_ifs with hAB
    · subst hAB; simp
    · rfl
  | push B y σ _ _ =>
    simp only [Stmt.Pushes] at hs
    simp [Function.update_of_ne hs]
  | seq h₁ _ ih₁ ih₂ =>
    simp only [Stmt.Pushes, not_or] at hs
    rw [ih₂ (by rw [h₁.live_eq]; exact hA) hs.2, ih₁ hA hs.1]
  | iteT _ _ ih => simp only [Stmt.Pushes, not_or] at hs; exact ih hA hs.1
  | iteF _ _ ih => simp only [Stmt.Pushes, not_or] at hs; exact ih hA hs.2
  | loopT _ h₁ _ ih₁ ih₂ =>
    rw [ih₂ (by rw [h₁.live_eq]; exact hA) hs, ih₁ hA hs]
  | @scope B e s₀ σ₀ σ₁ k hB _ _ ih =>
    have hAB : A ≠ B := by rintro rfl; exact hB hA
    simp only [Stmt.Pushes] at hs
    simp only [HState.free_arr, HState.alloc_arr, hAB, ↓reduceIte, ih (by simp [hA]) hs]
  | _ => rfl

/-- A run that pushes onto no live array keeps the number of used cells. -/
theorem Exec.used_eq {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ')
    (hs : ∀ A ∈ σ.live, ¬ s.Pushes A) : σ'.used = σ.used := by
  simp only [HState.used, h.live_eq]
  exact usedOf_congr fun A hA => h.length_frame hA (hs A hA)

/-- A statement that pushes onto no live array keeps the number of used cells. -/
theorem WP.used_frame {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (h : WP w s Q σ)
    (hs : ∀ A ∈ σ.live, ¬ s.Pushes A) : WP w s (fun c σ' => Q c σ' ∧ σ'.used = σ.used) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, he.used_eq hs⟩

/-! ### Used cells -/

theorem usedOf_update_of_not_mem {arr : ℕ → List ℕ} {L : List ℕ} {A : ℕ} (hA : A ∉ L)
    (l : List ℕ) : usedOf (Function.update arr A l) L = usedOf arr L :=
  usedOf_congr fun B hB => by rw [Function.update_of_ne (by rintro rfl; exact hA hB)]

theorem usedOf_update {arr : ℕ → List ℕ} {L : List ℕ} {A : ℕ} (hL : L.Nodup) (hA : A ∈ L)
    (l : List ℕ) :
    usedOf (Function.update arr A l) L + (arr A).length = usedOf arr L + l.length := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    rw [List.nodup_cons] at hL
    rw [usedOf_cons, usedOf_cons]
    by_cases hAB : A = B
    · subst hAB
      rw [Function.update_self, usedOf_update_of_not_mem hL.1]
      omega
    · rw [Function.update_of_ne (Ne.symm hAB)]
      have := ih hL.2 (by simpa [hAB] using hA)
      omega

/-- Replacing an array by a list of the same length keeps the number of used cells. -/
theorem HState.used_setArr (σ : HState) {A : ℕ} {L : List ℕ}
    (hL : L.length = (σ.arr A).length) : (σ.setArr A L).used = σ.used :=
  usedOf_congr fun B _ => by
    simp only [HState.setArr, Function.update_apply]
    split_ifs with h
    · subst h; exact hL
    · rfl

/-- Appending to a live array, the live arrays being distinct, uses one more cell. -/
theorem HState.used_append (σ : HState) {A : ℕ} (hnd : σ.live.Nodup) (hA : A ∈ σ.live) (v : ℕ) :
    (σ.setArr A (σ.arr A ++ [v])).used = σ.used + 1 := by
  have := usedOf_update (arr := σ.arr) hnd hA (σ.arr A ++ [v])
  simp only [List.length_append, List.length_singleton] at this
  simp only [HState.used, HState.setArr]
  omega

/-- Replacing the most recent array, which occurs once among the live arrays, changes the number
of used cells by the change of its length. In this form it serves as a simp lemma during
symbolic execution. -/
theorem HState.used_setArr_top (σ : HState) {A : ℕ} (hA : σ.live.head? = some A)
    (hn : A ∉ σ.live.tail) (l : List ℕ) :
    (σ.setArr A l).used = σ.used - (σ.arr A).length + l.length := by
  obtain ⟨L, hL⟩ : ∃ L, σ.live = A :: L := by
    cases h : σ.live with
    | nil => simp [h] at hA
    | cons B L => simp only [h, List.head?_cons, Option.some.injEq] at hA; exact ⟨L, hA ▸ rfl⟩
  rw [hL, List.tail_cons] at hn
  simp only [HState.used, HState.setArr, hL, usedOf_cons, Function.update_self,
    usedOf_update_of_not_mem hn]
  omega

theorem HState.used_alloc (σ : HState) {A : ℕ} (hA : A ∉ σ.live) (e : ℕ) :
    (σ.alloc A e).used = σ.used + e := by
  simp only [HState.used, HState.alloc, usedOf_cons, Function.update_self,
    List.length_replicate, usedOf_update_of_not_mem hA]
  omega

/-- Releasing the most recent array frees its cells. -/
theorem HState.used_free (σ : HState) {A : ℕ} {L : List ℕ} (hL : σ.live = A :: L)
    (hA : A ∉ L) : (σ.free A).used + (σ.arr A).length = σ.used := by
  simp only [HState.used, HState.free, hL, List.tail_cons, usedOf_cons,
    usedOf_update_of_not_mem hA]
  omega

/-- After a scope of `A` the live arrays are those before it. -/
theorem HState.live_free_of_scope {σ σ' : HState} {A e k : ℕ} {s : Stmt}
    (h : Exec w s (σ.alloc A e) k σ') : (σ'.free A).live = σ.live := by
  simp [h.live_eq]

/-! ### Word bounds -/

/-- On words of `wordSize κ n` bits every number below `(n + 2) ^ κ` is a word. -/
theorem lt_two_pow_wordSize_of_lt_pow {κ n v : ℕ} (hv : v < (n + 2) ^ κ) :
    v < 2 ^ wordSize κ n :=
  lt_of_lt_of_le hv (pow_le_two_pow_wordSize κ n)

/-- **Word bounds of linear-time routines.** For a graph of order `n` with `m ≤ n²` edges,
every number up to `C (n + m + 1)` is a word of `wordSize κ n` bits once `C ≤ 2 ^ (κ - 2)`
and `κ ≥ 2`. -/
theorem linear_lt_two_pow_wordSize {κ n m C : ℕ} (hκ : 2 ≤ κ) (hC : C ≤ 2 ^ (κ - 2))
    (hm : m ≤ n * n) : C * (n + m + 1) < 2 ^ wordSize κ n := by
  refine lt_two_pow_wordSize_of_lt_pow ?_
  have h2 : 2 ^ (κ - 2) ≤ (n + 2) ^ (κ - 2) := Nat.pow_le_pow_left (by omega) _
  have hsq : n + m + 1 < (n + 2) ^ 2 := by nlinarith
  calc C * (n + m + 1) ≤ 2 ^ (κ - 2) * (n + m + 1) := Nat.mul_le_mul_right _ hC
    _ < 2 ^ (κ - 2) * (n + 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (Nat.two_pow_pos _)
    _ ≤ (n + 2) ^ (κ - 2) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ h2
    _ = (n + 2) ^ κ := by rw [← pow_add]; congr 1; omega

end GraphLinear.Structured
