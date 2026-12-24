import GraphLinear.DriverV2.Contracts
import GraphLinear.Driver.Front
import GraphLinear.Pilot.Number
import GraphLinear.Pilot.Theorem

/-!
# The driver of the new algorithm: the two-round shortcut on the original graph

The first stage of `linear def::algorithm` is the front of the pilot program, all of whose
routines are proved: read the presentation, build the incidence lists of the ORIGINAL graph,
run two counting rounds from one colour and write the check log with the discreteness bit in
`t + 9` (`shortG`). On the second graph the reading stops at the edge count of the first graph
and the check log is compared with the log of the first graph (`shortH`): the run rejects
exactly when the edge counts or the check logs differ, both isomorphism invariants. When the
colours are distinct the numbering by colour is copied into the array `a + 4` (`shortNum`).

The bases `t`, `a` of a graph own the variables `t, …, t + 119` and the arrays `a, …, a + 10`,
`a + 20, …, a + 79` in this stage; the scratch arrays of the two rounds are released.
-/

namespace GraphLinear.DriverV2

open Machine Input Structured Structured.Incidence Scales Pilot
open scoped Classical

section Programs

/-- **The shortcut stage on the first graph** (the front of the pilot program): read the
presentation, build the incidence lists of the ORIGINAL graph, two counting rounds from one
colour, the check log with the discreteness bit in `t + 9`. -/
def shortG (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt :=
  readG fmt t a <| build t a <| colours Pilot.procs t a <| logCells t a k

/-- **The shortcut stage on the second graph**: read with the cutoff at the edge count of the
first graph (`2 m(G)` in `tG + 1`), the same front, and the check of the check logs against the
log of the first graph in `aG + 10` (reject at a difference). -/
def shortH (fmt : Format) (tG aG t a : ℕ) (k : Stmt) : Stmt :=
  readH fmt t a (tG + 1) <| build t a <| colours Pilot.procs t a <| logCells t a <|
    checkLogs aG t a k

/-- **The numbering of the shortcut**: allocate `Π` (array `a + 4`, `n` cells) and copy the
colours after round two into it. -/
def shortNum (t a : ℕ) (k : Stmt) : Stmt := .scope (a + 4) t (.seq (copyColours t a) k)

end Programs

/-! ### The runs of the shortcut stage -/

section Short

variable {w : ℕ}

/-- The state after the shortcut stage on `G`, for an edge list `es` of `G`: the stored edge
words and the incidence lists of the ORIGINAL graph, the colours after round two, the check log
and the discreteness bit. -/
structure Shorted (t a n : ℕ) (G : Graph n) (es : List (Fin n × Fin n)) (τ : HState) : Prop where
  /-- The incidence lists of the original graph. -/
  rows : HasRows t a n (vals es) τ
  /-- The stored edge words. -/
  edges : τ.arr a = flat (vals es)
  /-- The colours after round two. -/
  col2 : τ.arr (a + 9) = List.ofFn (mrounds G 2)
  /-- The check log. -/
  log : τ.arr (a + 10) = cellLog G
  /-- The discreteness bit. -/
  bit : τ.var (t + 9) = discBit G
  /-- The arrays of the later stages are dead. -/
  dead : ∀ B, a + 11 ≤ B → B < a + 104 → B ∉ τ.live

/-- **The shortcut stage on the first graph.** Cost `2100 (n + m + 1)`; it adds the arrays `a`,
`a + 1, …, a + 3`, `a + 7, …, a + 10` and at most `8 (n² + n + 1)` cells; the scratch arrays
`a + 20, …, a + 79` of the two rounds are released. -/
theorem shortG_runs (fmt : Format) (t a : ℕ) {n : ℕ} {G : Graph n} {x : List ℕ}
    (hx : Presents fmt n G x) (rest : List ℕ) :
    Runs w (shortG fmt t a)
      (fun σ => σ.inp = x ++ rest ∧ (∀ B, a ≤ B → B < a + 104 → B ∉ σ.live) ∧
        σ.used + 256 * (n * n + n + 1) < 2 ^ w ∧ 4096 * (n + n * n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => ∃ es : List (Fin n × Fin n), IsEdgeList G es ∧ Shorted t a n G es τ ∧
        Driver.Grows (win t 0 120) (fun B => B = a ∨ (a + 1 ≤ B ∧ B ≤ a + 3) ∨
          (a + 7 ≤ B ∧ B ≤ a + 10) ∨ (a + 20 ≤ B ∧ B < a + 80)) (8 * (n * n + n + 1))
          (σ.setInp rest) τ)
      (fun _ => 2100 * (n + edgeCount G + 1)) := by
  rintro k Q σ hQ ⟨hin, hl, hcap, hw⟩ - hk
  have hmn := edgeCount_le_sq G
  have hwl : 4096 * (n + edgeCount G + 1) < 2 ^ w := by nlinarith
  unfold shortG
  -- 1. the parser
  refine readG_runs fmt t a hx rest _ Q σ hQ ⟨hin, hl a le_rfl (by omega), by omega, by omega⟩
    (fun h => h.elim) fun _ τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁⟩, e₁⟩ => ?_
  have hlen : (vals es).length = edgeCount G := by rw [length_vals, hes.length_eq]
  have hesl : es.length = edgeCount G := hes.length_eq
  have l₁ : τ₁.live = a :: σ.live := by simpa using e₁.live
  have u₁ : τ₁.used = σ.used + 2 * edgeCount G := e₁.used
  have nl₁ : ∀ B, a < B → B < a + 104 → B ∉ τ₁.live := fun B h1 h2 => by
    rw [l₁, List.mem_cons, not_or]
    exact ⟨by omega, hl B (by omega) h2⟩
  -- 2. the incidence lists of the original graph
  refine build_runs t a (Parse.vals_lt es) _ _ τ₁ (hQ.shift _)
    ⟨by rw [u₁, hlen]; omega, v₁0, by rw [v₁1, hlen], a₁, nl₁ _ (by omega) (by omega),
      nl₁ _ (by omega) (by omega), nl₁ _ (by omega) (by omega)⟩ (fun h => h.elim)
    fun _ τ₂ b₂ => ?_
  have r₂ : HasRows t a n (vals es) τ₂ := b₂.hasRows v₁0 (by rw [v₁1, hlen])
  have u₂ : τ₂.used = τ₁.used + 2 * n + 2 * (vals es).length + 1 := b₂.used
  have nl₂ : ∀ B, a + 3 < B → B < a + 104 → B ∉ τ₂.live := fun B h1 h2 => by
    rw [b₂.live]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, nl₁ B (by omega) h2⟩
  -- 3. two rounds of refinement
  refine colours_runs (R := Pilot.procs) contracts.nbrLists contracts.rankSigs t a hes _ _ τ₂
    ((hQ.shift _).shift _)
    ⟨r₂, fun i h1 h2 => nl₂ _ (by omega) (by omega), fun i h1 h2 => nl₂ _ (by omega) (by omega),
      by rw [u₂, u₁, hlen, hesl]; omega, by rw [hesl]; omega⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃8, a₃9, i₃, e₃⟩ => ?_
  have r₃ : HasRows t a n (vals es) τ₃ := r₂.ext e₃ (by simp [win]) (by simp [win])
    (by simp [win]) (by frame_tac) (by frame_tac) (by frame_tac)
  have u₃ : τ₃.used = τ₂.used + 3 * n := e₃.used
  -- 4. the check log and the discreteness bit
  refine logCells_spec w t a n G _ _ τ₃ (((hQ.shift _).shift _).shift _)
    ⟨r₃.var_n, r₃.var_one, a₃8, a₃9, by
      rw [e₃.live]
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, nl₂ _ (by omega) (by omega)⟩,
      by rw [u₃, u₂, u₁, hlen]; omega, by omega⟩ (fun h => h.elim)
    fun _ τ₄ ⟨a₄10, v₄9, i₄, e₄⟩ => ?_
  have r₄ : HasRows t a n (vals es) τ₄ := r₃.ext e₄ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  have a₄0 : τ₄.arr a = flat (vals es) := by
    rw [e₄.arr a (by simp), e₃.arr a (by frame_tac), b₂.arr a (by omega) (by omega) (by omega)]
    exact a₁
  have a₄9 : τ₄.arr (a + 9) = List.ofFn (mrounds G 2) := by
    rw [e₄.arr _ (by simp)]; exact a₃9
  -- the frame of the stage
  have g₁ : Driver.Grows (win t 0 12) (· = a) (2 * edgeCount G) (σ.setInp rest) τ₁ := by
    have := Driver.grows_setInp e₁ (c := 2 * edgeCount G) (fun B hB => by simpa using hB) le_rfl
    rwa [i₁] at this
  have g₂ := b₂.ext.grows b₂.inp (fun B hB => by simp at hB; omega) le_rfl
  have g₃ := e₃.grows i₃ (fun B hB => by simp at hB; omega) le_rfl
  have g₄ := e₄.grows i₄ (fun B hB => by simp at hB; omega) le_rfl
  have d₄ : ∀ B, a + 11 ≤ B → B < a + 104 → B ∉ τ₄.live := fun B h1 h2 => by
    rw [e₄.live, e₃.live]
    simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, nl₂ B (by omega) h2⟩
  refine (hk not_false τ₄ ⟨es, hes, ⟨r₄, a₄0, a₄9, a₄10, v₄9, d₄⟩,
    (((g₁.trans g₂).trans g₃).trans g₄).mono (fun x hx => by simp only [win] at hx ⊢; omega)
      (fun B hB => by omega) (by rw [hlen]; omega)⟩).mono
    fun c τ' h => hQ _ _ _ ?_ h
  beta_reduce
  rw [hlen, hesl]
  omega

/-- **The shortcut stage on the second graph**, after the first graph with `m` edges (`2 m` in
`tG + 1`) and the check log `L` (in `aG + 10`). The run rejects exactly when `H` does not have
`m` edges or its check log is not `L`. Cost `2100 (n + m + 1)`, in terms of the first graph. -/
theorem shortH_runs (fmt : Format) (tG aG t a : ℕ) {n : ℕ} {H : Graph n} {y : List ℕ}
    (hy : Presents fmt n H y) (rest : List ℕ) (m : ℕ) (L : List ℕ) (hc : tG + 1 < t)
    (ha : aG + 10 < a) :
    Runs w (shortH fmt tG aG t a)
      (fun σ => σ.inp = y ++ rest ∧ σ.var (tG + 1) = 2 * m ∧ m ≤ n * n ∧
        σ.arr (aG + 10) = L ∧ L.length = 2 * n + 1 ∧
        (∀ B, a ≤ B → B < a + 104 → B ∉ σ.live) ∧
        σ.used + 256 * (n * n + n + 1) < 2 ^ w ∧ 4096 * (n + n * n + 1) < 2 ^ w)
      (fun _ => edgeCount H ≠ m ∨ cellLog H ≠ L)
      (fun σ τ => ∃ es : List (Fin n × Fin n), IsEdgeList H es ∧ Shorted t a n H es τ ∧
        Driver.Grows (win t 0 120) (fun B => B = a ∨ (a + 1 ≤ B ∧ B ≤ a + 3) ∨
          (a + 7 ≤ B ∧ B ≤ a + 10) ∨ (a + 20 ≤ B ∧ B < a + 80)) (8 * (n * n + n + 1))
          (σ.setInp rest) τ)
      (fun _ => 2100 * (n + m + 1)) := by
  rintro k Q σ hQ ⟨hin, hcv, hm, hL, hLl, hl, hcap, hw⟩ hex hk
  have hwl : 4096 * (n + m + 1) < 2 ^ w := by nlinarith
  unfold shortH
  -- 1. the parser, with the cutoff at `m` edges
  refine readH_runs fmt t a (tG + 1) hy rest m (by omega) _ Q σ hQ
    ⟨hin, hcv, hm, hl a le_rfl (by omega), by omega, by omega⟩
    (fun hne => hQ _ _ _ (by beta_reduce; omega) (hex (Or.inl hne)))
    fun hmH τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁⟩, e₁⟩ => ?_
  have hmH' : edgeCount H = m := not_not.1 hmH
  have hlen : (vals es).length = m := by rw [length_vals, hes.length_eq, hmH']
  have hesl : es.length = m := by rw [hes.length_eq, hmH']
  have l₁ : τ₁.live = a :: σ.live := by simpa using e₁.live
  have u₁ : τ₁.used = σ.used + 2 * m := e₁.used
  have nl₁ : ∀ B, a < B → B < a + 104 → B ∉ τ₁.live := fun B h1 h2 => by
    rw [l₁, List.mem_cons, not_or]
    exact ⟨by omega, hl B (by omega) h2⟩
  -- 2. the incidence lists
  refine build_runs t a (Parse.vals_lt es) _ _ τ₁ (hQ.shift _)
    ⟨by rw [u₁, hlen]; omega, v₁0, by rw [v₁1, hlen], a₁, nl₁ _ (by omega) (by omega),
      nl₁ _ (by omega) (by omega), nl₁ _ (by omega) (by omega)⟩ (fun h => h.elim)
    fun _ τ₂ b₂ => ?_
  have r₂ : HasRows t a n (vals es) τ₂ := b₂.hasRows v₁0 (by rw [v₁1, hlen])
  have u₂ : τ₂.used = τ₁.used + 2 * n + 2 * (vals es).length + 1 := b₂.used
  have nl₂ : ∀ B, a + 3 < B → B < a + 104 → B ∉ τ₂.live := fun B h1 h2 => by
    rw [b₂.live]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, nl₁ B (by omega) h2⟩
  -- 3. two rounds of refinement
  refine colours_runs (R := Pilot.procs) contracts.nbrLists contracts.rankSigs t a hes _ _ τ₂
    ((hQ.shift _).shift _)
    ⟨r₂, fun i h1 h2 => nl₂ _ (by omega) (by omega), fun i h1 h2 => nl₂ _ (by omega) (by omega),
      by rw [u₂, u₁, hlen, hesl]; omega, by rw [hesl]; omega⟩ (fun h => h.elim)
    fun _ τ₃ ⟨a₃8, a₃9, i₃, e₃⟩ => ?_
  have r₃ : HasRows t a n (vals es) τ₃ := r₂.ext e₃ (by simp [win]) (by simp [win])
    (by simp [win]) (by frame_tac) (by frame_tac) (by frame_tac)
  have u₃ : τ₃.used = τ₂.used + 3 * n := e₃.used
  -- 4. the check log
  refine logCells_spec w t a n H _ _ τ₃ (((hQ.shift _).shift _).shift _)
    ⟨r₃.var_n, r₃.var_one, a₃8, a₃9, by
      rw [e₃.live]
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, nl₂ _ (by omega) (by omega)⟩,
      by rw [u₃, u₂, u₁, hlen]; omega, by omega⟩ (fun h => h.elim)
    fun _ τ₄ ⟨a₄10, v₄9, i₄, e₄⟩ => ?_
  have r₄ : HasRows t a n (vals es) τ₄ := r₃.ext e₄ (by simp [win]) (by simp [win])
    (by simp [win]) (by simp) (by simp) (by simp)
  have keepG : τ₄.arr (aG + 10) = L := by
    rw [e₄.arr _ (by simp; omega), e₃.arr _ (by frame_tac),
      b₂.arr _ (by omega) (by omega) (by omega), e₁.arr _ (by frame_tac)]
    exact hL
  have out₄ : τ₄.out = σ.out := by rw [e₄.out, e₃.out, b₂.out, e₁.out]
  -- 5. the check of the logs
  refine checkLogs_spec w aG t a n _ _ τ₄ ((((hQ.shift _).shift _).shift _).shift _)
    ⟨r₄.var_n, r₄.var_one, by rw [keepG, hLl], by rw [a₄10, length_cellLog], by omega⟩
    (fun hne => ?_) fun hlog τ₅ ⟨i₅, e₅⟩ => ?_
  · refine hQ _ _ _ ?_ (by rw [out₄]; exact hex (Or.inr fun h => hne (by rw [keepG, a₄10, h])))
    beta_reduce
    rw [hlen, hesl]
    omega
  have hcl : cellLog H = L := by
    have := not_not.1 hlog
    rw [keepG, a₄10] at this
    exact this.symm
  have r₅ : HasRows t a n (vals es) τ₅ := r₄.ext e₅ (by simp [win]) (by simp [win])
    (by simp [win]) id id id
  have a₅0 : τ₅.arr a = flat (vals es) := by
    rw [e₅.arr a id, e₄.arr a (by simp), e₃.arr a (by frame_tac),
      b₂.arr a (by omega) (by omega) (by omega)]
    exact a₁
  -- the frame of the stage
  have g₁ : Driver.Grows (win t 0 12) (· = a) (2 * m) (σ.setInp rest) τ₁ := by
    have := Driver.grows_setInp e₁ (c := 2 * m) (fun B hB => by simpa using hB) le_rfl
    rwa [i₁] at this
  have g₂ := b₂.ext.grows b₂.inp (fun B hB => by simp at hB; omega) le_rfl
  have g₃ := e₃.grows i₃ (fun B hB => by simp at hB; omega) le_rfl
  have g₄ := e₄.grows i₄ (fun B hB => by simp at hB; omega) le_rfl
  have g₅ := e₅.grows i₅ (fun B hB => by simp at hB) le_rfl
  refine (hk (by rintro (h | h); exacts [h hmH', h hcl]) τ₅ ⟨es, hes, ⟨r₅, a₅0,
    by rw [e₅.arr _ id, e₄.arr _ (by simp)]; exact a₃9,
    by rw [e₅.arr _ id]; exact a₄10, by rw [e₅.var _ (by simp [win])]; exact v₄9, fun B h1 h2 => by
      rw [e₅.live, e₄.live, e₃.live]
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, nl₂ B (by omega) h2⟩⟩,
    ((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).mono
      (fun x hx => by simp only [win] at hx ⊢; omega)
      (fun B hB => by simp only [or_false] at hB; omega) (by rw [hlen]; omega)⟩).mono
    fun c τ' h => hQ _ _ _ ?_ h
  beta_reduce
  rw [hlen, hesl]
  omega

/-- **The numbering of the shortcut.** When the shortcut succeeds on `X`, the array `a + 4`
receives the words of the numbering by colour. Cost `6 n + 4`. -/
theorem shortNum_runs (t a : ℕ) {n : ℕ} {X : Graph n} (hX : LinearV2.Shortcut X) :
    Runs w (shortNum t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 4) = 1 ∧ σ.arr (a + 9) = List.ofFn (mrounds X 2) ∧
        a + 4 ∉ σ.live ∧ σ.used + n < 2 ^ w ∧ n + 1 < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 4) = permWords (LinearV2.shortcutLabel X) ∧ τ.inp = σ.inp ∧
        Ext (win t 20 40) (· = a + 4) [a + 4] n σ τ)
      (fun _ => 6 * n + 4) := by
  rintro k Q σ hQ ⟨hn, h1, hc, hl4, hcap, hw⟩ - hk
  have hk' := hk not_false
  rw [shortNum, wp_scope, hn]
  refine ⟨hl4, hcap, ?_⟩
  rw [wp_seq]
  set σ₂ := σ.alloc (a + 4) n with hσ₂
  refine (((copyColours_wp (n := n) (σ := σ₂) (by simp [hσ₂, hn]) (by simp [hσ₂, h1])
    (by simp [hσ₂, hc]) (by simp [hσ₂]) hw).frame').used_frame
    fun B _ => by simp [copyColours, forLoop, Stmt.Pushes]).mono
    fun c₁ τ ⟨⟨⟨hc₁, ha₄⟩, hf⟩, hu⟩ => ?_
  have hv : ∀ x, ¬ win t 20 40 x → τ.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    rw [hf.var x (by simp [copyColours, forLoop, Stmt.Assigns]; omega)]
    simp [hσ₂]
  have e : Ext (win t 20 40) (· = a + 4) [a + 4] n σ τ :=
    { var := hv
      arr := fun B hB => by
        rw [hf.arr B (by simp [copyColours, forLoop, Stmt.Writes]; omega)]
        simp [hσ₂, show B ≠ a + 4 from hB]
      live := by rw [hf.live]; simp [hσ₂]
      used := by rw [hu, hσ₂, HState.used_alloc _ hl4]
      out := by rw [hf.out (by simp [copyColours, forLoop, Stmt.Prints])]; simp [hσ₂]
      tape := by
        rw [(hf.tape (by simp [copyColours, forLoop, Stmt.Moves])).1]; simp [hσ₂]
      head := by
        rw [(hf.tape (by simp [copyColours, forLoop, Stmt.Moves])).2]; simp [hσ₂] }
  refine (hk' τ ⟨by rw [ha₄, hσ₂]; simp [hc, shortcutLabel_words hX],
    by rw [hf.inp (by simp [copyColours, forLoop, Stmt.Reads])]; simp [hσ₂], e⟩).mono
    fun c τ' h => ?_
  refine hQ _ _ _ ?_ (by simpa using h)
  omega

end Short

end GraphLinear.DriverV2
