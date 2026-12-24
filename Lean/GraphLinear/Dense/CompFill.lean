import GraphLinear.Dense.CompFam

/-!
# The family of the positions of the named neighbours on the word RAM

`famFill a v d` writes, for every vertex `x` of the list `K` in the array `d + 21`, the
positions `POS[z]` of the entries `z` of the row of `x` with mark `0`, in the order of the row:
the entries are pushed onto the array `d + 23` (the concatenation `(rawFam R mk pos K).flatten`)
and the offsets of the lists are stored in the array `d + 22` (`famFill_wp`). It costs at most
`12 |K| + 10 ∑_{x ∈ K} |R x| + 5` operations and uses the variables `v + 23, …, v + 38`.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines

variable {w : ℕ}

/-- One entry `z` of a row: if its mark is `0`, push `POS[z]` onto `d + 23`. -/
def famEntry (a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 34) (v + 30) (v + 32)) <| .seq (.load (v + 35) (a + 2) (v + 34)) <|
  .seq (.load (v + 36) (d + 4) (v + 35)) <|
  .ite (v + 36) .skip
    (.seq (.load (v + 37) (d + 20) (v + 35)) <| .seq (.push (d + 23) (v + 37))
      (.alu .add (v + 28) (v + 28) (v + 21)))

/-- One vertex `x = K[c]`: store the offset of its list, then scan its row. -/
def famRound (a v d : ℕ) : Stmt :=
  .seq (.store (d + 22) (v + 23) (v + 28)) <| .seq (.load (v + 29) (d + 21) (v + 23)) <|
  .seq (.load (v + 30) (a + 3) (v + 29)) <| .seq (.alu .add (v + 38) (v + 29) (v + 21)) <|
  .seq (.load (v + 31) (a + 3) (v + 38)) <| .seq (.alu .sub (v + 31) (v + 31) (v + 30)) <|
  forLoop (v + 32) (v + 31) (v + 33) (v + 21) (famEntry a v d)

/-- The family of the positions of the named neighbours of the vertices of `K` (`|K|` in the
variable `v + 26`), and the last offset. -/
def famFill (a v d : ℕ) : Stmt :=
  .seq (.const (v + 28) 0) <|
  .seq (forLoop (v + 23) (v + 26) (v + 24) (v + 21) (famRound a v d)) <|
  .store (d + 22) (v + 26) (v + 28)

/-- The list pushed for the first `j` entries of the row of `x`. -/
def rowPart (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (x j : ℕ) : List ℕ :=
  (((R x).take j).filter fun z => mk z = 0).map pos

theorem rowPart_zero (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (x : ℕ) : rowPart R mk pos x 0 = [] := by
  simp [rowPart]

theorem rowPart_succ {R : ℕ → List ℕ} {mk pos : ℕ → ℕ} {x j : ℕ} (hj : j < (R x).length) :
    rowPart R mk pos x (j + 1) =
      rowPart R mk pos x j ++ if mk (R x)[j] = 0 then [pos (R x)[j]] else [] := by
  simp only [rowPart, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.filter_append, List.filter_singleton, List.map_append]
  split_ifs with h <;> simp_all

theorem rowPart_length (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (x : ℕ) :
    rowPart R mk pos x (R x).length = ((R x).filter fun z => mk z = 0).map pos := by
  simp [rowPart]

theorem length_rowPart_le (R : ℕ → List ℕ) (mk pos : ℕ → ℕ) (x j : ℕ) :
    (rowPart R mk pos x j).length ≤ (R x).length := by
  simp only [rowPart, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The offsets of a family are the lengths of its prefixes. -/
theorem offs_eq_length_take (ls : List (List ℕ)) (i : ℕ) :
    offs ls i = (ls.take i).flatten.length := by
  rw [offs, List.length_flatten, List.map_take]

theorem take_succ_flatten {ls : List (List ℕ)} {c : ℕ} (hc : c < ls.length) :
    (ls.take (c + 1)).flatten = (ls.take c).flatten ++ ls[c] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

theorem length_flatten_rawFam_le {R : ℕ → List ℕ} {mk pos : ℕ → ℕ} (K : List ℕ) :
    (rawFam R mk pos K).flatten.length ≤ (K.map fun x => (R x).length).sum := by
  rw [List.length_flatten, rawFam, List.map_map]
  refine List.sum_le_sum fun x _ => ?_
  simp only [Function.comp_apply, List.length_map]
  exact List.length_filter_le _ _

/-- **One entry of a row.** -/
theorem famEntry_wp {a v d n x j : ℕ} {R : ℕ → List ℕ} {ρ : HState} (hR : RowsAt a n R ρ)
    (hx : x < n) (hj : j < (R x).length) (h30 : ρ.var (v + 30) = ofsR R x)
    (h32 : ρ.var (v + 32) = j) (h1 : ρ.var (v + 21) = 1) (h4 : (ρ.arr (d + 4)).length = n)
    (h20 : (ρ.arr (d + 20)).length = n) {L : List ℕ} (hL : ρ.live = (d + 23) :: L)
    (hEL : d + 23 ∉ L) (hcap : ρ.used + 1 < 2 ^ w) (hw : ofsR R n + 1 < 2 ^ w)
    (h28 : ρ.var (v + 28) + 1 < 2 ^ w) :
    WP w (famEntry a v d) (fun c ρ' => c ≤ 7 ∧
      ρ'.arr (d + 23) = ρ.arr (d + 23) ++
        (if (ρ.arr (d + 4))[(R x)[j]]?.getD 0 = 0
          then [(ρ.arr (d + 20))[(R x)[j]]?.getD 0] else []) ∧
      ρ'.var (v + 28) = ρ.var (v + 28) +
        (if (ρ.arr (d + 4))[(R x)[j]]?.getD 0 = 0 then 1 else 0) ∧
      ρ'.used = ρ.used + (if (ρ.arr (d + 4))[(R x)[j]]?.getD 0 = 0 then 1 else 0) ∧
      Frame (famEntry a v d) ρ ρ') ρ := by
  set m := (ρ.arr (d + 4))[(R x)[j]]?.getD 0 with hmdef
  set q := (ρ.arr (d + 20))[(R x)[j]]?.getD 0 with hqdef
  refine ((?_ : WP w (famEntry a v d) (fun c ρ' => c ≤ 7 ∧
      ρ'.arr (d + 23) = ρ.arr (d + 23) ++ (if m = 0 then [q] else []) ∧
      ρ'.var (v + 28) = ρ.var (v + 28) + (if m = 0 then 1 else 0) ∧
      ρ'.used = ρ.used + (if m = 0 then 1 else 0)) ρ).frame').mono
    fun c ρ' ⟨h, hf⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf⟩
  obtain ⟨hlt, hget⟩ := hR.entry hx hj
  have hz : (R x)[j] < n := hR.lt x hx _ (List.getElem_mem hj)
  have hp : ofsR R x + j < ofsR R n := by
    have := ofsR_mono R (show x + 1 ≤ n by omega)
    rw [ofsR_succ] at this
    omega
  have hused : ∀ l, (ρ.setArr (d + 23) l).used = ρ.used - (ρ.arr (d + 23)).length + l.length :=
    fun l => HState.used_setArr_top ρ (by rw [hL]; rfl) (by rw [hL]; exact hEL) l
  have hle : (ρ.arr (d + 23)).length ≤ ρ.used := by
    rw [HState.used, hL, usedOf_cons]; omega
  by_cases hm : m = 0
  · wp_simp [famEntry, h30, h32, hget, ← hmdef, ← hqdef, hm, h1, hL]
    refine ⟨by omega, hlt, by rw [h4]; exact hz, by rw [h20]; exact hz, by omega, by omega,
      le_rfl, ?_⟩
    show (ρ.setArr (d + 23) _).used = _
    rw [hused, List.length_append, List.length_singleton]
    omega
  · wp_simp [famEntry, h30, h32, hget, ← hmdef, hm]
    exact ⟨by omega, hlt, by rw [h4]; exact hz, by omega, by simp⟩

/-- **The scan of the row of `x`.** From a state where the variable `v + 30` holds the offset of
the row and `v + 31` its length, the loop pushes the positions of the entries of mark `0`. -/
theorem rowScan_wp {a v d n x : ℕ} {R : ℕ → List ℕ} {mk pos : ℕ → ℕ} {pre L : List ℕ}
    {U : ℕ} {ρ : HState} (hR : RowsAt a n R ρ) (hx : x < n)
    (h30 : ρ.var (v + 30) = ofsR R x) (h31 : ρ.var (v + 31) = (R x).length)
    (h1 : ρ.var (v + 21) = 1) (h4 : (ρ.arr (d + 4)).length = n)
    (h20 : (ρ.arr (d + 20)).length = n) (hmk : ∀ z, (ρ.arr (d + 4))[z]?.getD 0 = mk z)
    (hpos : ∀ z, (ρ.arr (d + 20))[z]?.getD 0 = pos z) (hL : ρ.live = (d + 23) :: L)
    (hEL : d + 23 ∉ L) (hE : ρ.arr (d + 23) = pre) (h28 : ρ.var (v + 28) = pre.length)
    (hU : ρ.used = U + pre.length) (hcap : U + pre.length + (R x).length + 1 < 2 ^ w)
    (hw : ofsR R n + 1 < 2 ^ w) (ha2 : a + 2 ≠ d + 23) (ha3 : a + 3 ≠ d + 23) :
    WP w (forLoop (v + 32) (v + 31) (v + 33) (v + 21) (famEntry a v d)) (fun c ρ' =>
      c ≤ 10 * (R x).length + 3 ∧
      ρ'.arr (d + 23) = pre ++ ((R x).filter fun z => mk z = 0).map pos ∧
      ρ'.var (v + 28) = (pre ++ ((R x).filter fun z => mk z = 0).map pos).length ∧
      ρ'.used = U + (pre ++ ((R x).filter fun z => mk z = 0).map pos).length ∧
      (∀ B, B ≠ d + 23 → ρ'.arr B = ρ.arr B) ∧ ρ'.live = ρ.live ∧
      (∀ y, y ≠ v + 28 → (y < v + 32 ∨ v + 37 < y) → ρ'.var y = ρ.var y) ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧ ρ'.head = ρ.head) ρ := by
  refine forLoop_wp_const (R x).length (fun j ρ' =>
      ρ'.arr (d + 23) = pre ++ rowPart R mk pos x j ∧
      ρ'.var (v + 28) = (pre ++ rowPart R mk pos x j).length ∧
      ρ'.used = U + (pre ++ rowPart R mk pos x j).length ∧
      (∀ B, B ≠ d + 23 → ρ'.arr B = ρ.arr B) ∧ ρ'.live = ρ.live ∧
      (∀ y, y ≠ v + 28 → (y < v + 32 ∨ v + 37 < y) → ρ'.var y = ρ.var y) ∧
      ρ'.inp = ρ.inp ∧ ρ'.out = ρ.out ∧ ρ'.tape = ρ.tape ∧ ρ'.head = ρ.head) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [famEntry, Stmt.Assigns]) (by simp [famEntry, Stmt.Assigns])
    (by simp [famEntry, Stmt.Assigns]) h31 h1 (by have := length_le_ofsR R hx; omega)
    (fun j ρ' y h => ?_) (fun j ρ' y h => ?_) ?_ (fun j ρ' hj hI hi _ hone => ?_)
    (fun c ρ' hc hI _ _ _ _ => ?_)
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
    exact ⟨by simpa using e1, by simpa using e2, by simpa using e3, by simpa using e4, e5,
      fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e6 z hz hz',
      e7, e8, e9, e10⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
    exact ⟨by simpa using e1, by simpa using e2, by simpa using e3, by simpa using e4, e5,
      fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e6 z hz hz',
      e7, e8, e9, e10⟩
  · rw [rowPart_zero, List.append_nil]
    exact ⟨hE, h28, hU, fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hI
    have hRρ : RowsAt a n R ρ' := hR.of_eq (e4 _ ha2) (e4 _ ha3)
    have hpl := length_rowPart_le R mk pos x j
    refine (famEntry_wp hRρ hx hj (by rw [e6 _ (by omega) (by omega), h30]) hi hone
      (by rw [e4 _ (by omega), h4]) (by rw [e4 _ (by omega), h20])
      (by rw [e5, hL]) hEL (by rw [e3]; simp only [List.length_append]; omega) hw
      (by rw [e2]; simp only [List.length_append]; omega)).mono
      fun c ρ'' ⟨hc, f1, f2, f3, hf⟩ => ⟨hc, ?_⟩
    have hm : (ρ'.arr (d + 4))[(R x)[j]]?.getD 0 = mk (R x)[j] := by
      rw [e4 _ (by omega), hmk]
    have hp : (ρ'.arr (d + 20))[(R x)[j]]?.getD 0 = pos (R x)[j] := by
      rw [e4 _ (by omega), hpos]
    rw [hm, hp] at f1
    rw [hm] at f2 f3
    have hsucc := rowPart_succ (mk := mk) (pos := pos) hj
    refine ⟨by rw [f1, e1, hsucc, List.append_assoc], ?_, ?_, fun B hB => ?_, ?_,
      fun y hy hy' => ?_, ?_, ?_, ?_, ?_⟩
    · rw [f2, e2, hsucc]
      split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_nil] <;>
        omega
    · rw [f3, e3, hsucc]
      split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_nil] <;>
        omega
    · rw [hf.arr B (by simp [famEntry, Stmt.Writes]; exact hB), e4 B hB]
    · rw [hf.live, e5]
    · rw [hf.var y (by simp [famEntry, Stmt.Assigns]; omega), e6 y hy hy']
    · rw [hf.inp (by simp [famEntry, Stmt.Reads]), e7]
    · rw [hf.out (by simp [famEntry, Stmt.Prints]), e8]
    · rw [(hf.tape (by simp [famEntry, Stmt.Moves])).1, e9]
    · rw [(hf.tape (by simp [famEntry, Stmt.Moves])).2, e10]
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hI
    rw [rowPart_length] at e1 e2 e3
    exact ⟨by omega, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩

/-- **The family of the positions of the named neighbours.** With the list `K` of vertices
in the array `d + 21` (`|K|` in `v + 26`), the marks in `d + 4` and the positions in `d + 20`,
the array `d + 23` (the most recent live array, empty) receives the concatenation of the family
`rawFam R mk pos K` and the array `d + 22` (`|K| + 1` cells) its offsets. -/
theorem famFill_wp {a v d n : ℕ} {R : ℕ → List ℕ} {K L : List ℕ} {σ : HState}
    (hR : RowsAt a n R σ) (hK : ∀ x ∈ K, x < n) (h21 : σ.arr (d + 21) = K)
    (h26 : σ.var (v + 26) = K.length) (h1 : σ.var (v + 21) = 1)
    (h4 : (σ.arr (d + 4)).length = n) (h20 : (σ.arr (d + 20)).length = n)
    (h22 : (σ.arr (d + 22)).length = K.length + 1) (hE : σ.arr (d + 23) = [])
    (hL : σ.live = (d + 23) :: L) (hEL : d + 23 ∉ L)
    (hcap : σ.used + (K.map fun x => (R x).length).sum + 1 < 2 ^ w)
    (hw : n + ofsR R n + 1 < 2 ^ w) (hKn : K.length ≤ n) (ha : a + 4 ≤ d ∨ d + 100 ≤ a) :
    WP w (famFill a v d) (fun c τ =>
      c ≤ 12 * K.length + 10 * (K.map fun x => (R x).length).sum + 5 ∧
      τ.arr (d + 23) = (rawFam R (fun z => (σ.arr (d + 4))[z]?.getD 0)
        (fun z => (σ.arr (d + 20))[z]?.getD 0) K).flatten ∧
      τ.var (v + 28) = (rawFam R (fun z => (σ.arr (d + 4))[z]?.getD 0)
        (fun z => (σ.arr (d + 20))[z]?.getD 0) K).flatten.length ∧
      τ.used = σ.used + (rawFam R (fun z => (σ.arr (d + 4))[z]?.getD 0)
        (fun z => (σ.arr (d + 20))[z]?.getD 0) K).flatten.length ∧
      τ.arr (d + 22) = tab (K.length + 1) (offs (rawFam R (fun z => (σ.arr (d + 4))[z]?.getD 0)
        (fun z => (σ.arr (d + 20))[z]?.getD 0) K)) ∧
      τ.var (v + 26) = K.length ∧
      Keeps (win v 23 39) (fun B => B = d + 22 ∨ B = d + 23) σ τ ∧ τ.live = σ.live) σ := by
  set mk : ℕ → ℕ := fun z => (σ.arr (d + 4))[z]?.getD 0 with hmk
  set pos : ℕ → ℕ := fun z => (σ.arr (d + 20))[z]?.getD 0 with hpos
  set fam := rawFam R mk pos K with hfam
  set S : ℕ → ℕ := fun c => ((K.take c).map fun x => (R x).length).sum with hS
  have hflen : ∀ c, ((fam.take c).flatten).length ≤ S c := fun c => by
    rw [hfam, rawFam, ← List.map_take, ← rawFam]
    exact length_flatten_rawFam_le _
  have hSsucc : ∀ c (hc : c < K.length), S (c + 1) = S c + (R K[c]).length := fun c hc => by
    simp only [hS, List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hSle : ∀ c, S c ≤ (K.map fun x => (R x).length).sum := fun c => by
    have := congrArg (fun l => (l.map fun x => (R x).length).sum) (List.take_append_drop c K)
    simp only [List.map_append, List.sum_append] at this
    simp only [hS]
    omega
  have hKc : ∀ c (hc : c < K.length), K[c] < n := fun c hc => hK _ (List.getElem_mem hc)
  have hda : a ≠ d + 19 := by omega
  rw [famFill, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine forLoop_wp K.length (fun c ρ =>
      ρ.arr (d + 23) = (fam.take c).flatten ∧ ρ.var (v + 28) = (fam.take c).flatten.length ∧
      ρ.used = σ.used + (fam.take c).flatten.length ∧
      ρ.arr (d + 22) = tab (K.length + 1)
        (fun i => if i < c then offs fam i else (σ.arr (d + 22))[i]?.getD 0) ∧
      (∀ B, B ≠ d + 22 → B ≠ d + 23 → ρ.arr B = σ.arr B) ∧ ρ.live = σ.live ∧
      (∀ y, y ≠ v + 28 → (y < v + 23 ∨ v + 38 < y) → ρ.var y = σ.var y) ∧
      ρ.inp = σ.inp ∧ ρ.out = σ.out ∧ ρ.tape = σ.tape ∧ ρ.head = σ.head)
    (fun c => 10 * (R (K.getD c 0)).length + 9)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [famRound, famEntry, forLoop, Stmt.Assigns])
    (by simp [famRound, famEntry, forLoop, Stmt.Assigns])
    (by simp [famRound, famEntry, forLoop, Stmt.Assigns]) (by simp [h26]) (by simp [h1])
    (by omega) (fun c ρ y h => ?_) (fun c ρ y h => ?_) ?_ (fun c ρ hc hI hi _ hone => ?_)
    (fun k ρ hk hI _ _ _ _ => ?_)
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
    exact ⟨by simpa using e1, by simpa using e2, by simpa using e3, by simpa using e4,
      fun B h₁ h₂ => by simpa using e5 B h₁ h₂, e6, fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e7 z hz hz',
      e8, e9, e10, e11⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
    exact ⟨by simpa using e1, by simpa using e2, by simpa using e3, by simpa using e4,
      fun B h₁ h₂ => by simpa using e5 B h₁ h₂, e6, fun z hz hz' => by
        rw [HState.setVar_var, Function.update_of_ne (by omega)]; exact e7 z hz hz',
      e8, e9, e10, e11⟩
  · refine ⟨by simp [hE], by simp, by simp, ?_, fun B _ _ => rfl, rfl,
      fun z hz _ => by simp [hz], rfl, rfl, rfl, rfl⟩
    simp only [HState.setVar_arr, Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab h22
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hI
    have hx := hKc c hc
    have hRρ : RowsAt a n R ρ := hR.of_eq (e5 _ (by omega) (by omega)) (e5 _ (by omega) (by omega))
    obtain ⟨o1, o2, o3, o4⟩ := hRρ.offs_get hx
    have hKρ : (ρ.arr (d + 21))[c]?.getD 0 = K[c] := by
      rw [e5 _ (by omega) (by omega), h21, List.getElem?_eq_getElem hc]; rfl
    have hK21 : c < (ρ.arr (d + 21)).length := by rw [e5 _ (by omega) (by omega), h21]; exact hc
    have h22ρ : c < (ρ.arr (d + 22)).length := by rw [e4, length_tab]; omega
    wp_simp [famRound, hi, e2, hKρ, o3, o4, hone, hda]
    have hle := length_le_ofsR R hx
    refine ⟨h22ρ, hK21, o1, by omega, o2, by omega, ?_⟩
    have hda2 : a ≠ d + 20 := by omega
    have hpre := hflen c
    have hS1 := hSsucc c hc
    have hS2 := hSle (c + 1)
    have hfc : fam[c]'(by simp [hfam, hc]) = ((R K[c]).filter fun z => mk z = 0).map pos := by
      simp [hfam, rawFam]
    refine (rowScan_wp (mk := mk) (pos := pos) (pre := (fam.take c).flatten) (U := σ.used)
      (L := L) (hRρ.of_eq (by simp [hda2]) (by simp [hda])) hx (by simp) (by simp)
      (by simp [hone]) (by simp [e5 _ (show d + 4 ≠ d + 22 by omega) (by omega), h4])
      (by simp [e5 _ (show d + 20 ≠ d + 22 by omega) (by omega), h20])
      (fun z => by simp [e5 _ (show d + 4 ≠ d + 22 by omega) (by omega), hmk])
      (fun z => by simp [e5 _ (show d + 20 ≠ d + 22 by omega) (by omega), hpos])
      (by simp [e6, hL]) hEL (by simp [e1]) (by simp [e2])
      (by simp [HState.used_setArr _ (List.length_set ..), e3]) (by omega) (by omega)
      (by omega) (by omega)).mono fun c' ρ' ⟨hc', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ => ?_
    have htake : (fam.take (c + 1)).flatten =
        (fam.take c).flatten ++ ((R K[c]).filter fun z => mk z = 0).map pos := by
      rw [take_succ_flatten (by simp [hfam, hc]), hfc]
    have hKg : K.getD c 0 = K[c] := by simp [List.getElem?_eq_getElem hc]
    refine ⟨by rw [hKg]; omega, by rw [htake, f1], by rw [htake, f2], by rw [htake, f3], ?_,
      fun B h₁ h₂ => ?_, by rw [f5]; simp [e6], fun y hy hy' => ?_, by rw [f7]; simp [e8],
      by rw [f8]; simp [e9], by rw [f9]; simp [e10], by rw [f10]; simp [e11]⟩
    · rw [f4 _ (by omega)]
      simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, e4, set_tab]
      refine tab_congr fun i hi' => ?_
      rw [Function.update_apply]
      by_cases h₁ : i = c
      · subst h₁; simp [offs_eq_length_take]
      · simp only [h₁, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · rw [f4 B h₂]
      simp [h₁, e5 B h₁ h₂]
    · rw [f6 y hy (by omega)]
      simp only [HState.setVar_var]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact e7 y hy hy'
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hI
    rename_i hlim _
    have hflen' : fam.length = K.length := by simp [hfam]
    have hfull : fam.take K.length = fam := List.take_of_length_le (by omega)
    rw [hfull] at e1 e2 e3
    have hsum : ∑ i ∈ range K.length, (10 * (R (K.getD i 0)).length + 9 + 3) =
        12 * K.length + 10 * (K.map fun x => (R x).length).sum := by
      rw [← sum_range_getD (fun x => (R x).length) K, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range]
      simp only [smul_eq_mul]
      omega
    wp_simp [hlim, e2]
    have hoff : (ρ.arr (d + 22)).set K.length fam.flatten.length =
        tab (K.length + 1) (offs fam) := by
      rw [e4, set_tab]
      refine tab_congr fun i hi' => ?_
      rw [Function.update_apply]
      by_cases h₁ : i = K.length
      · subst h₁
        simp only [↓reduceIte]
        rw [← hflen', offs_length]
      · simp only [h₁, ↓reduceIte, show i < K.length by omega]
    refine ⟨by rw [e4, length_tab]; omega, by omega, e1,
      by rw [HState.used_setArr _ (by rw [List.length_set]), e3], hoff, ?_, e6⟩
    exact
      { var := fun y hy => by
          simp only [win, not_and_or, not_le, not_lt] at hy
          simp only [HState.setArr_var]
          exact e7 y (by omega) (by omega)
        arr := fun B hB => by
          simp only [not_or] at hB
          simp only [HState.setArr_arr, hB.1, ↓reduceIte]
          exact e5 B hB.1 hB.2
        inp := e8
        out := e9
        tape := e10
        head := e11 }

end GraphLinear.Dense.Comp
