import GraphLinear.Driver.Complement
import GraphLinear.Driver.Copy
import GraphLinear.Driver.Frames
import GraphLinear.Linear.Flow

/-!
# The orientation on the word RAM

`orient t a k` decides whether the stored graph `G` has more edges than nonedges (`Linear.Flips`:
`n (n - 1) / 2 < 2 m`) and stores an edge list of the working graph `Linear.work G` in the new
array `a + 100`, with `n` in the variable `t + 200` and twice its length in `t + 201`; then it
runs `k`. When the graph is not flipped, the stored edge words are copied (`keepEdges`). When it
is flipped, the adjacency matrix of the stored edges is built in the array `a + 13` and scanned
(`complement`); this costs `O(n²)` operations, which is `O(n + m)` because `n² ≤ 4 m + n` for
a flipped graph (`Linear.sq_le_of_flips`).

`orient_runs`: the routine costs at most `70 (n + m + 1)` operations and its continuation
starts in a state described by `Oriented`.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Pilot Linear

variable {w : ℕ}

/-- The complement: build the adjacency matrix of the stored edges in the array `a + 13`, scan
it into the new array `a + 100`, and run `k`. -/
def complement (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 182) t t) <|
  .seq (.alu .div (t + 190) (t + 1) (t + 185)) <|
  .seq (.const (t + 201) 0) <|
  .scope (a + 13) (t + 182) <|
  .seq (forLoop (t + 183) (t + 190) (t + 184) (t + 4) (markEdge t a)) <|
  .scope (a + 100) (t + 201) <|
  .seq (forLoop (t + 183) (t + 182) (t + 184) (t + 4) (scanCell t a)) k

/-- The graph itself: copy the stored edge words into the new array `a + 100` and run `k`. -/
def keepEdges (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 201) (t + 1) (t + 4)) <|
  .scope (a + 100) (t + 201) <| .seq (copyArr (t + 183) (t + 201) (t + 4) a (a + 100)) k

/-- **The orientation.** Set the constant `1` (variable `t + 4`), copy `n` to `t + 200`, test
`n (n - 1) / 2 < 2 m`, and store the edges of the working graph in the array `a + 100`. -/
def orient (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 4) 1) <|
  .seq (.alu .mul (t + 200) t (t + 4)) <|
  .seq (.alu .sub (t + 180) t (t + 4)) <|
  .seq (.alu .mul (t + 180) t (t + 180)) <|
  .seq (.const (t + 185) 2) <|
  .seq (.alu .div (t + 180) (t + 180) (t + 185)) <|
  .seq (.alu .lt (t + 181) (t + 180) (t + 1)) <|
  .ite (t + 181) (complement t a k) (keepEdges t a k)

/-- The state after the orientation of `G`: an edge list of the working graph in the array
`a + 100`, with `n` in `t + 200`, twice its length in `t + 201` and the constant `1` in
`t + 4`; the routine changes only the variables `t + 4` and `t + 180, …, t + 201` and the
arrays `a + 13` and `a + 100`, and adds at most `3 n²` cells. -/
structure Oriented (t a n : ℕ) (G : Graph n) (σ τ : HState) : Prop where
  edges : ∃ es : List (Fin n × Fin n), IsEdgeList (work G) es ∧
    τ.arr (a + 100) = flat (vals es) ∧ τ.var (t + 201) = 2 * es.length
  var_n : τ.var (t + 200) = n
  one : τ.var (t + 4) = 1
  grows : Grows (fun x => x = t + 4 ∨ win t 180 202 x) (fun B => B = a + 13 ∨ B = a + 100)
    (3 * (n * n)) σ τ

theorem markLoop_assigns {t a x : ℕ}
    (h : (forLoop (t + 183) (t + 190) (t + 184) (t + 4) (markEdge t a)).Assigns x) :
    win t 180 200 x := by
  simp [forLoop, markEdge, Stmt.Assigns] at h
  simp only [win]
  omega

theorem scanLoop_assigns {t a x : ℕ}
    (h : (forLoop (t + 183) (t + 182) (t + 184) (t + 4) (scanCell t a)).Assigns x) :
    win t 180 200 x ∨ x = t + 201 := by
  simp [forLoop, scanCell, Stmt.Assigns] at h
  simp only [win]
  omega

/-- **Keeping the graph.** The stored edge words are copied into the new array `a + 100`, in
`12 m + 5` operations. -/
theorem keepEdges_runs (t a : ℕ) (E : List ℕ) :
    Runs w (keepEdges t a)
      (fun σ => σ.var (t + 1) = E.length ∧ σ.var (t + 4) = 1 ∧ σ.arr a = E ∧
        a + 100 ∉ σ.live ∧ σ.used + E.length < 2 ^ w ∧ E.length + 1 < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 100) = E ∧ τ.var (t + 201) = E.length ∧
        Grows (fun x => win t 180 200 x ∨ x = t + 201) (· = a + 100) E.length σ τ)
      (fun _ => 6 * E.length + 5) := by
  rintro k Q σ hQ ⟨h1, h4, hE, hl, hcap, hw⟩ - hk
  have hk' := hk not_false
  rw [keepEdges, wp_seq, wp_alu]
  simp only [AluOp.eval, h1, h4, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_scope]
  simp only [HState.setVar_live, HState.setVar_apply, ↓reduceIte, HState.used_setVar]
  refine ⟨hl, by omega, ?_⟩
  set σ₂ := (σ.setVar (t + 201) E.length).alloc (a + 100) E.length with hσ₂
  have hne : a ≠ a + 100 := by omega
  rw [wp_seq]
  refine (((copyArr_wp (σ := σ₂) (N := E.length) (s := t + 183) (lim := t + 201)
    (one := t + 4) (src := a) (dst := a + 100) (by omega) (by omega) (by simp [hσ₂])
    (by simp [hσ₂, h4]) (by simp [hσ₂, hE]) (by simp [hσ₂]) hne hw).frame').used_frame
    (fun B _ => copyArr_quiet.1 B)).mono fun c₁ τ ⟨⟨⟨hc₁, hcopy⟩, hf⟩, hu⟩ => ?_
  have hv : ∀ x, ¬ (win t 180 200 x ∨ x = t + 201) → τ.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    rw [hf.var x fun h => by have := copyArr_assigns h; omega]
    simp [hσ₂, show x ≠ t + 201 by omega]
  have g : Grows (fun x => win t 180 200 x ∨ x = t + 201) (· = a + 100) E.length σ τ :=
    { var := hv
      arr := fun B hB => by
        rw [hf.arr B fun h => hB (copyArr_writes h)]
        simp [hσ₂, show B ≠ a + 100 from hB]
      live := fun B hB hl' => by
        rw [hf.live] at hl'
        simpa [hσ₂, show B ≠ a + 100 from hB] using hl'
      used := by rw [hu, hσ₂, HState.used_alloc _ (by simpa using hl)]; simp
      inp := by rw [hf.inp copyArr_quiet.2.1]; simp [hσ₂]
      out := by rw [hf.out copyArr_quiet.2.2.1]; simp [hσ₂]
      tape := by rw [(hf.tape copyArr_quiet.2.2.2).1]; simp [hσ₂]
      head := by rw [(hf.tape copyArr_quiet.2.2.2).2]; simp [hσ₂] }
  refine (hk' τ ⟨by rw [hcopy]; simp [hσ₂, hE], ?_, g⟩).mono fun c τ' h => ?_
  · rw [hf.var _ fun h => by have := copyArr_assigns h; omega]
    simp [hσ₂]
  · simp only [HState.free_out]
    exact hQ _ _ _ (by beta_reduce; omega) h

/-- **The complement.** The edge list of the complement of the stored graph is written into the
new array `a + 100`, in at most `13 n² + 13 m + 12` operations. -/
theorem complement_runs (t a : ℕ) {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) :
    Runs w (complement t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 1) = 2 * es.length ∧ σ.var (t + 4) = 1 ∧
        σ.var (t + 185) = 2 ∧ σ.arr a = flat (vals es) ∧ a + 13 ∉ σ.live ∧
        a + 100 ∉ σ.live ∧ σ.used + 3 * (n * n) + 2 < 2 ^ w)
      (fun _ => False)
      (fun σ τ => (∃ es' : List (Fin n × Fin n), IsEdgeList Gᶜ es' ∧
          τ.arr (a + 100) = flat (vals es') ∧ τ.var (t + 201) = 2 * es'.length) ∧
        Grows (fun x => win t 180 200 x ∨ x = t + 201) (fun B => B = a + 13 ∨ B = a + 100)
          (3 * (n * n)) σ τ)
      (fun _ => 13 * (n * n) + 13 * es.length + 12) := by
  rintro k Q σ hQ ⟨h0, h1, h4, h2, hE, hl13, hl100, hcap⟩ - hk
  have hk' := hk not_false
  have hmn := two_mul_edgeCount_add_le G
  rw [← hes.length_eq] at hmn
  have hlv : (vals es).length = es.length := by simp [vals]
  rw [complement]
  wp_simp [h0, h1, h2]
  refine ⟨by omega, by omega, hl13, by omega, ?_⟩
  set σ₃ := (((σ.setVar (t + 182) (n * n)).setVar (t + 190) (2 * es.length / 2)).setVar
    (t + 201) 0).alloc (a + 13) (n * n) with hσ₃
  have u₃ : σ₃.used = σ.used + n * n := by
    rw [hσ₃, HState.used_alloc _ (by simpa using hl13)]; simp
  refine (((markLoop_wp (σ := σ₃) (n := n) (es := vals es) (Parse.vals_lt es)
    (by simp [hσ₃, h0]) (by simp [hσ₃, h4]) (by simp [hσ₃, hlv])
    (by simp [hσ₃, hE]) (by simp [hσ₃, replicate_eq_tab]) (by omega)).frame').used_frame
    (fun B _ => by simp [forLoop, markEdge, Stmt.Pushes])).mono
    fun c₁ τ₁ ⟨⟨⟨hc₁, hM₁⟩, hf₁⟩, hu₁⟩ => ?_
  have v₁ : ∀ x, ¬ (win t 180 200 x ∨ x = t + 201) → τ₁.var x = σ.var x := fun x hx => by
    rw [hf₁.var x fun h => hx (Or.inl (markLoop_assigns h))]
    simp only [win] at hx
    simp [hσ₃, show x ≠ t + 182 by omega, show x ≠ t + 190 by omega,
      show x ≠ t + 201 by omega]
  have v₁201 : τ₁.var (t + 201) = 0 := by
    rw [hf₁.var _ (by simp [forLoop, markEdge, Stmt.Assigns])]
    simp [hσ₃]
  have l₁ : τ₁.live = (a + 13) :: σ.live := by rw [hf₁.live]; simp [hσ₃]
  rw [v₁201]
  refine ⟨by simp [l₁, hl100], by omega, ?_⟩
  set τ₂ := τ₁.alloc (a + 100) 0 with hτ₂
  have u₂ : τ₂.used = σ.used + n * n := by
    rw [hτ₂, HState.used_alloc _ (by simp [l₁, hl100]), hu₁, u₃]; simp
  refine ((scanLoop_wp (σ := τ₂) (n := n) (u₀ := σ.used + n * n) (mat := adjMat n (vals es))
    (L := (a + 13) :: σ.live)
    (by rw [hτ₂, HState.alloc_var, v₁ t (by simp [win]), h0])
    (by rw [hτ₂, HState.alloc_var, v₁ _ (by simp [win]), h4])
    (by rw [hτ₂, HState.alloc_var, hf₁.var _ (by simp [forLoop, markEdge, Stmt.Assigns])]
        simp [hσ₃, h2])
    (by rw [hτ₂, HState.alloc_var, hf₁.var _ (by simp [forLoop, markEdge, Stmt.Assigns])]
        simp [hσ₃])
    (by rw [hτ₂, HState.alloc_var, v₁201]) (by simp [hτ₂, hM₁]) (by simp [hτ₂])
    (by simp [hτ₂, l₁]) (by simp [hl100]) u₂ (by omega)).frame').mono
    fun c₂ τ₃ ⟨⟨hc₂, hX₃, hc₃, hu₃⟩, hf₃⟩ => ?_
  obtain ⟨es', hes', hv'⟩ := exists_isEdgeList_compl hes
  have hlen' : (scanPairs n (adjMat n (vals es)) (n * n)).length = es'.length := by
    rw [← hv']; simp [vals]
  have hle' := length_scanPairs_le n (adjMat n (vals es)) (n * n)
  have g : Grows (fun x => win t 180 200 x ∨ x = t + 201) (fun B => B = a + 13 ∨ B = a + 100)
      (3 * (n * n)) σ τ₃ :=
    { var := fun x hx => by
        rw [hf₃.var x fun h => hx (scanLoop_assigns h), hτ₂, HState.alloc_var, v₁ x hx]
      arr := fun B hB => by
        have hB1 : B ≠ a + 13 := fun h => hB (Or.inl h)
        have hB2 : B ≠ a + 100 := fun h => hB (Or.inr h)
        rw [hf₃.arr B (by simp [forLoop, scanCell, Stmt.Writes, hB2]), hτ₂,
          HState.alloc_arr, ite_eq_right hB2,
          hf₁.arr B (by simp [forLoop, markEdge, Stmt.Writes, hB1])]
        simp [hσ₃, hB1]
      live := fun B hB hl' => by
        have hB1 : B ≠ a + 13 := fun h => hB (Or.inl h)
        have hB2 : B ≠ a + 100 := fun h => hB (Or.inr h)
        rw [hf₃.live] at hl'
        simpa [hτ₂, l₁, hB1, hB2] using hl'
      used := by rw [hu₃]; omega
      inp := by
        rw [hf₃.inp (by simp [forLoop, scanCell, Stmt.Reads]), hτ₂, HState.alloc_inp,
          hf₁.inp (by simp [forLoop, markEdge, Stmt.Reads])]
        simp [hσ₃]
      out := by
        rw [hf₃.out (by simp [forLoop, scanCell, Stmt.Prints]), hτ₂, HState.alloc_out,
          hf₁.out (by simp [forLoop, markEdge, Stmt.Prints])]
        simp [hσ₃]
      tape := by
        rw [(hf₃.tape (by simp [forLoop, scanCell, Stmt.Moves])).1, hτ₂, HState.alloc_tape,
          (hf₁.tape (by simp [forLoop, markEdge, Stmt.Moves])).1]
        simp [hσ₃]
      head := by
        rw [(hf₃.tape (by simp [forLoop, scanCell, Stmt.Moves])).2, hτ₂, HState.alloc_head,
          (hf₁.tape (by simp [forLoop, markEdge, Stmt.Moves])).2]
        simp [hσ₃] }
  refine (hk' τ₃ ⟨⟨es', hes', by rw [hX₃, hv'], by rw [hc₃, hlen']⟩, g⟩).mono
    fun c τ' h => ?_
  refine hQ _ _ _ ?_ h
  have : 2 * es.length / 2 = es.length := Nat.mul_div_cancel_left _ (by norm_num)
  beta_reduce
  rw [hlv] at hc₁
  omega

/-- **The orientation.** Cost `70 (n + m + 1)`. -/
theorem orient_runs (t a : ℕ) {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) :
    Runs w (orient t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 1) = 2 * es.length ∧ σ.arr a = flat (vals es) ∧
        a + 13 ∉ σ.live ∧ a + 100 ∉ σ.live ∧ σ.used + 3 * (n * n) + 2 < 2 ^ w)
      (fun _ => False) (Oriented t a n G) (fun _ => 70 * (n + edgeCount G + 1)) := by
  rintro k Q σ hQ ⟨h0, h1, hE, hl13, hl100, hcap⟩ - hk
  have hk' := hk not_false
  have hm := hes.length_eq
  have hmn := two_mul_edgeCount_add_le G
  have hch : n * (n - 1) / 2 = n.choose 2 := (Nat.choose_two_right n).symm
  have hle : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hdiv : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
  have hlf : (flat (vals es)).length = 2 * es.length := by rw [length_flat]; simp [vals]
  rw [orient]
  wp_simp [h0, h1, hch]
  have hc2 : n.choose 2 ≤ n * n := by rw [← hch]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by split_ifs <;> omega, ?_⟩
  -- the frame of the straight-line part
  have key : ∀ {σ₁ τ : HState} {As : ℕ → Prop} {c : ℕ},
      Grows (fun x => win t 180 200 x ∨ x = t + 201) As c σ₁ τ →
      (∀ x, ¬ (x = t + 4 ∨ win t 180 202 x) → σ₁.var x = σ.var x) → σ₁.arr = σ.arr →
      σ₁.live = σ.live → σ₁.inp = σ.inp → σ₁.out = σ.out → σ₁.tape = σ.tape →
      σ₁.head = σ.head → (∀ B, As B → B = a + 13 ∨ B = a + 100) → c ≤ 3 * (n * n) →
      Grows (fun x => x = t + 4 ∨ win t 180 202 x) (fun B => B = a + 13 ∨ B = a + 100)
        (3 * (n * n)) σ τ := by
    intro σ₁ τ As c g hv ha hl hi ho ht hh hAs hc
    have hu : σ₁.used = σ.used := by simp only [HState.used, ha, hl]
    exact
      { var := fun x hx => (g.var x fun h => hx (Or.inr (by
          simp only [win] at h ⊢; omega))).trans (hv x hx)
        arr := fun B hB => (g.arr B fun h => hB (hAs B h)).trans (by rw [ha])
        live := fun B hB hl' => by
          have := g.live B (fun h => hB (hAs B h)) hl'
          rwa [hl] at this
        used := by have := g.used; omega
        inp := g.inp.trans hi
        out := g.out.trans ho
        tape := g.tape.trans ht
        head := g.head.trans hh }
  by_cases hf : Flips G
  · have hf' : n.choose 2 < 2 * es.length := by rw [hm]; exact hf
    have hsq := sq_le_of_flips hf
    simp only [hf', ↓reduceIte, one_ne_zero]
    refine complement_runs t a hes k _ _ (fun c c' o hc h => hQ _ _ o (by omega) h)
      ⟨by simp [h0], by simp [h1], by simp, by simp, by simpa using hE, by simpa using hl13,
        by simpa using hl100, by simpa using hcap⟩ (fun h => h.elim)
      fun _ τ ⟨⟨es', hes', hX, hc⟩, g⟩ => ?_
    refine (hk' τ ⟨⟨es', by rw [work_of_flips hf]; exact hes', hX, hc⟩, ?_, ?_,
      key g (fun x hx => ?_) rfl rfl rfl rfl rfl rfl (fun B h => h) le_rfl⟩).mono
      fun c τ' h => hQ _ _ _ ?_ h
    · rw [g.var _ (by simp [win])]; simp
    · rw [g.var _ (by simp [win])]; simp
    · simp only [win, not_or] at hx
      simp [show x ≠ t + 4 by omega, show x ≠ t + 200 by omega, show x ≠ t + 180 by omega,
        show x ≠ t + 185 by omega, show x ≠ t + 181 by omega]
    · beta_reduce
      rw [hm] at *
      omega
  · have hf' : ¬ n.choose 2 < 2 * es.length := by rw [hm]; exact hf
    simp only [hf', ↓reduceIte]
    refine keepEdges_runs t a (flat (vals es)) k _ _
      (fun c c' o hc h => hQ _ _ o (by omega) h)
      ⟨by simp [h1, hlf], by simp, by simpa using hE, by simpa using hl100,
        by simp only [HState.used_setVar]; omega, by omega⟩ (fun h => h.elim)
      fun _ τ ⟨hX, hc, g⟩ => ?_
    refine (hk' τ ⟨⟨es, by rw [work_of_not_flips hf]; exact hes, hX, by rw [hc, hlf]⟩, ?_, ?_,
      key g (fun x hx => ?_) rfl rfl rfl rfl rfl rfl (fun B h => Or.inr h)
        (by omega)⟩).mono fun c τ' h => hQ _ _ _ ?_ h
    · rw [g.var _ (by simp [win])]; simp
    · rw [g.var _ (by simp [win])]; simp
    · simp only [win, not_or] at hx
      simp [show x ≠ t + 4 by omega, show x ≠ t + 200 by omega, show x ≠ t + 180 by omega,
        show x ≠ t + 185 by omega, show x ≠ t + 181 by omega]
    · beta_reduce
      rw [hm] at *
      omega

end GraphLinear.Driver
