import GraphLinear.Routines.PeelInit

/-!
# Peeling to the `k`-core on the word RAM

`peel t a O N next` computes the `k`-core of a graph on `[n]` given by its rows (`kernel
def::core`, `kernel lem::decomposition`: "use counters and a queue for peeling") and runs the
continuation `next` with the result. The rows are read from an array `O` of offsets and an array
`N` of entries, as built by `GraphLinear.Structured.Incidence.build`; `n` is in the variable `t`
and the threshold `k` in `t + 1`. The routine uses the variables `t + 2, …, t + 14` and
allocates four arrays of `n` cells: the current degrees (`a`), the state codes (`a + 1`), the
attachments (`a + 2`) and the queue (`a + 3`); it counts every vertex once, then removes queued
vertices until the queue is empty.

`peel_wp`: from every state with these inputs, the continuation starts in a state described by
`Peeled`: for some removal order `d`, the state `PeelAt … d []` of the peeling loop, from which
`Peeled.exists_isMaxPeel` reads off that `d` is a maximal peeling list, the degree array holds
the remaining degrees `rdeg R d`, the state codes are `2` on `d` and `0` elsewhere, the
attachments satisfy `ParOK`, the queue array starts with `d` and both queue pointers hold `|d|`.
For the rows of a graph `G` (`Peeled.st_eq`, `Peeled.cur_eq`, `Peeled.card_kCore`): the state code
of `v` is `0` exactly on the `k`-core, the degree array holds `degIn G (Decomp.kCore G k)`, and
`|Decomp.kCore G k| = n - |d|`. Everything else is unchanged, and the routine costs at most
`28 n + 19 M + 12` operations, `M = ∑ |R v|` (`2 m` for a graph of `m` edges), counting the
allocation and zero-filling of the four arrays, on every input.
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset

variable {w : ℕ}

/-- The peeling loop with its first test. -/
def mainPass (t a O N : ℕ) : Stmt :=
  .seq (.alu .lt (t + 5) (t + 3) (t + 4)) (.loop (t + 5) (mainRound t a O N))

/-- **Peeling.** Allocate the four arrays, initialize, peel, and run `next`. -/
def peel (t a O N : ℕ) (next : Stmt) : Stmt :=
  .scope a t <| .scope (a + 1) t <| .scope (a + 2) t <| .scope (a + 3) t <|
    .seq (initPass t a O) <| .seq (mainPass t a O N) next

variable {n k : ℕ} {R : ℕ → List ℕ} {d l : List ℕ}

theorem PeelAt.setVar {t a O N : ℕ} {ρ : HState} (h : PeelAt t a O N n k R d l ρ) {x : ℕ}
    (hx : x < t ∨ t + 4 < x) (v : ℕ) : PeelAt t a O N n k R d l (ρ.setVar x v) :=
  ⟨h.env.of_eq (by simp; omega) (by simp; omega) (by simp; omega) rfl rfl, h.good,
    by simpa using h.cur, by simpa using h.st, by simpa using h.par,
    h.queue.setVar (by omega) (by omega) v⟩

theorem mainPass_wp {t a O N : ℕ} {ρ : HState} (hR : SymRows n R)
    (hw : n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h : PeelAt t a O N n k R d l ρ) :
    WP w (mainPass t a O N) (fun c ρ' => ∃ d', PeelAt t a O N n k R d' [] ρ' ∧
      c + 11 * d.length + 19 * rowSum R d ≤ 11 * d'.length + 19 * rowSum R d' + 2) ρ := by
  have hle := h.queue.length_le
  wp_simp [mainPass, h.queue.var_hd, h.queue.var_tl]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine (mainLoop_wp hR hw hNa hNa1 hNa2 hNa3 hOa hOa1 hOa2 hOa3 (h.setVar (by omega) _) ?_).mono
    fun c ρ' ⟨d', hP, hc⟩ => ⟨d', hP, by omega⟩
  simp only [HState.setVar_apply, ↓reduceIte]
  by_cases hL : l = []
  · simp [hL]
  · have hlt := Nat.lt_add_of_pos_right (n := d.length) (List.length_pos_iff.2 hL)
    simp only [hlt, ↓reduceIte, one_ne_zero, false_iff]
    exact hL

/-! ### Footprints -/

theorem assigns_initPass {t a O x : ℕ} (h : (initPass t a O).Assigns x) :
    t + 2 ≤ x ∧ x ≤ t + 14 := by
  simp only [initPass, initRound, enq, Stmt.Assigns, false_or, or_false] at h; omega

theorem assigns_mainPass {t a O N x : ℕ} (h : (mainPass t a O N).Assigns x) :
    t + 2 ≤ x ∧ x ≤ t + 14 := by
  simp only [mainPass, mainRound, scanRound, enq, deq, Stmt.Assigns, false_or, or_false] at h
  omega

theorem writes_initPass {t a O B : ℕ} (h : (initPass t a O).Writes B) : a ≤ B ∧ B ≤ a + 3 := by
  simp only [initPass, initRound, enq, Stmt.Writes, false_or, or_false] at h; omega

theorem writes_mainPass {t a O N B : ℕ} (h : (mainPass t a O N).Writes B) :
    a ≤ B ∧ B ≤ a + 3 := by
  simp only [mainPass, mainRound, scanRound, enq, deq, Stmt.Writes, false_or, or_false] at h
  omega

theorem not_pushes_initPass (t a O B : ℕ) : ¬ (initPass t a O).Pushes B := by
  simp [initPass, initRound, enq, Stmt.Pushes]

theorem not_pushes_mainPass (t a O N B : ℕ) : ¬ (mainPass t a O N).Pushes B := by
  simp [mainPass, mainRound, scanRound, enq, deq, Stmt.Pushes]

/-! ### The routine -/

/-- The state in which the continuation of `peel` starts, from the state `σ` before: the state
of the peeling loop with an empty queue after the removal of some `d`, the variables below `t`
and above `t + 14` and the arrays other than `a, …, a + 3` unchanged, four more live arrays of
`n` cells, and the streams and the tape unchanged. -/
structure Peeled (t a O N n k : ℕ) (R : ℕ → List ℕ) (σ τ : HState) : Prop where
  peel : ∃ d, PeelAt t a O N n k R d [] τ
  var : ∀ x, x < t ∨ t + 14 < x → τ.var x = σ.var x
  arr : ∀ B, B ≠ a → B ≠ a + 1 → B ≠ a + 2 → B ≠ a + 3 → τ.arr B = σ.arr B
  live : τ.live = (a + 3) :: (a + 2) :: (a + 1) :: a :: σ.live
  used : τ.used = σ.used + 4 * n
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- **Peeling on the word RAM.** With `n` in the variable `t`, `k` in `t + 1`, the offsets of the
rows `R` of a symmetric loopless relation in the array `O` and the rows in the array `N`, and
room for `4 n` more cells, `peel` runs its continuation in a state described by `Peeled`, at a
cost of at most `28 n + 19 ∑_v |R v| + 12` operations before the continuation. -/
theorem peel_wp {t a O N : ℕ} {next : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hR : SymRows n R) (hw : σ.used + 4 * n + ofs R n + 2 < 2 ^ w)
    (hNa : N ≠ a) (hNa1 : N ≠ a + 1) (hNa2 : N ≠ a + 2) (hNa3 : N ≠ a + 3)
    (hOa : O ≠ a) (hOa1 : O ≠ a + 1) (hOa2 : O ≠ a + 2) (hOa3 : O ≠ a + 3)
    (h0 : σ.var t = n) (h1 : σ.var (t + 1) = k) (hO : σ.arr O = tab (n + 1) (ofs R))
    (hN : ∀ v < n, ∀ j < (R v).length, (σ.arr N)[ofs R v + j]? = (R v)[j]?)
    (hl : a ∉ σ.live) (hl1 : a + 1 ∉ σ.live) (hl2 : a + 2 ∉ σ.live) (hl3 : a + 3 ∉ σ.live)
    (hk : ∀ τ, Peeled t a O N n k R σ τ → WP w next (fun c τ' =>
      ∀ c₀ ≤ 28 * n + 19 * ofs R n + 12,
        Q (c + c₀) ((((τ'.free (a + 3)).free (a + 2)).free (a + 1)).free a)) τ) :
    WP w (peel t a O N next) Q σ := by
  have hw' : n + ofs R n + 2 < 2 ^ w := by omega
  wp_simp [peel, h0, hl, hl1, hl2, hl3, HState.used_alloc]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  set σ₁ := (((σ.alloc a n).alloc (a + 1) n).alloc (a + 2) n).alloc (a + 3) n with hσ₁
  have sL : σ₁.live = (a + 3) :: (a + 2) :: (a + 1) :: a :: σ.live := by rw [hσ₁]; simp
  have sU : σ₁.used = σ.used + 4 * n := by
    rw [hσ₁, HState.used_alloc _ (by simp [hl3]), HState.used_alloc _ (by simp [hl2]),
      HState.used_alloc _ (by simp [hl1]), HState.used_alloc _ hl]
    ring
  have s0 : σ₁.var t = n := by rw [hσ₁]; simp [h0]
  have s1 : σ₁.var (t + 1) = k := by rw [hσ₁]; simp [h1]
  have sO : σ₁.arr O = tab (n + 1) (ofs R) := by rw [hσ₁]; simp [hO, hOa, hOa1, hOa2, hOa3]
  have sN : ∀ v < n, ∀ j < (R v).length, (σ₁.arr N)[ofs R v + j]? = (R v)[j]? := by
    rw [hσ₁]; simpa [hNa, hNa1, hNa2, hNa3] using hN
  have sa : σ₁.arr a = tab n fun _ => 0 := by rw [hσ₁]; simp [replicate_eq_tab]
  have sa1 : σ₁.arr (a + 1) = tab n fun _ => 0 := by rw [hσ₁]; simp [replicate_eq_tab]
  have sa2 : σ₁.arr (a + 2) = tab n fun _ => 0 := by rw [hσ₁]; simp [replicate_eq_tab]
  have sa3 : (σ₁.arr (a + 3)).length = n := by rw [hσ₁]; simp
  refine (((initPass_wp (k := k) (N := N) (R := R) hw' hOa hOa1 hOa3 hNa hNa1 hNa3 s0 s1 sO sN
    sa sa1 sa2 sa3).frame').used_frame fun A _ => not_pushes_initPass t a O A).mono
    fun c₁ σ₂ ⟨⟨⟨hc₁, hP₂⟩, hf₂⟩, hu₂⟩ => ?_
  refine (((mainPass_wp hR hw' hNa hNa1 hNa2 hNa3 hOa hOa1 hOa2 hOa3 hP₂).frame').used_frame
    fun A _ => not_pushes_mainPass t a O N A).mono fun c₂ σ₃ ⟨⟨⟨d', hP₃, hc₂⟩, hf₃⟩, hu₃⟩ => ?_
  have hPeeled : Peeled t a O N n k R σ σ₃ := by
    refine ⟨⟨d', hP₃⟩, fun x hx => ?_, fun B h1 h2 h3 h4 => ?_, by rw [hf₃.live, hf₂.live, sL],
      by rw [hu₃, hu₂, sU], ?_, ?_, ?_, ?_⟩
    · rw [hf₃.var x fun h => by have := assigns_mainPass h; omega,
        hf₂.var x fun h => by have := assigns_initPass h; omega, hσ₁]
      simp
    · rw [hf₃.arr B fun h => by have := writes_mainPass h; omega,
        hf₂.arr B fun h => by have := writes_initPass h; omega, hσ₁]
      simp [h1, h2, h3, h4]
    · rw [hf₃.inp (by simp [mainPass, mainRound, scanRound, enq, deq, Stmt.Reads]),
        hf₂.inp (by simp [initPass, initRound, enq, Stmt.Reads]), hσ₁]
      simp
    · rw [hf₃.out (by simp [mainPass, mainRound, scanRound, enq, deq, Stmt.Prints]),
        hf₂.out (by simp [initPass, initRound, enq, Stmt.Prints]), hσ₁]
      simp
    · rw [(hf₃.tape (by simp [mainPass, mainRound, scanRound, enq, deq, Stmt.Moves])).1,
        (hf₂.tape (by simp [initPass, initRound, enq, Stmt.Moves])).1, hσ₁]
      simp
    · rw [(hf₃.tape (by simp [mainPass, mainRound, scanRound, enq, deq, Stmt.Moves])).2,
        (hf₂.tape (by simp [initPass, initRound, enq, Stmt.Moves])).2, hσ₁]
      simp
  refine (hk σ₃ hPeeled).mono fun c τ' H => ?_
  have hlen := hP₃.queue.length_le
  have hsum : rowSum R d' ≤ ofs R n :=
    sum_map_le_of_nodup hP₃.good.isMaxPeel.nodup hP₃.good.isMaxPeel.lt _
  simp only [List.length_nil, rowSum, List.map_nil, List.sum_nil] at hc₂ hlen
  have := H (c₁ + c₂ + 4 * n + 4) (by simp only [rowSum] at hsum; omega)
  rw [show c₁ + (c₂ + c) + n + 1 + n + 1 + n + 1 + n + 1 = c + (c₁ + c₂ + 4 * n + 4) by ring]
  exact this

/-! ### What the continuation sees -/

section Outcome

variable {t a O N : ℕ} {σ τ : HState}

/-- **The outcome of peeling.** The removal order `d` is a maximal peeling list; the degree array
holds the remaining degrees after its removal, the state codes are `2` on `d` and `0` elsewhere,
the attachments are recorded as in `ParOK`, both queue pointers hold `|d|` and the queue array
starts with `d`. -/
theorem Peeled.exists_isMaxPeel (h : Peeled t a O N n k R σ τ) :
    ∃ d par, IsMaxPeel n R k d ∧ ParOK R d par ∧ τ.arr a = tab n (rdeg R d) ∧
      τ.arr (a + 1) = tab n (fun v => if v ∈ d then 2 else 0) ∧ τ.arr (a + 2) = tab n par ∧
      τ.var (t + 3) = d.length ∧ τ.var (t + 4) = d.length ∧
      (τ.arr (a + 3)).take d.length = d := by
  obtain ⟨d, hP⟩ := h.peel
  obtain ⟨par, hpar, hpok⟩ := hP.par
  refine ⟨d, par, hP.good.isMaxPeel, hpok, hP.cur, ?_, hpar, hP.queue.var_hd, ?_, ?_⟩
  · rw [hP.st]; exact tab_congr fun v _ => by simp [stOf]
  · simpa using hP.queue.var_tl
  · simpa using hP.queue.take_eq

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- For the rows of a graph, the state code of a vertex is `0` on the `k`-core and `2`
elsewhere. -/
theorem Peeled.st_getD (hG : IsRowsOf G R) (h : Peeled t a O N n k R σ τ) (v : Fin n) :
    (τ.arr (a + 1))[v.val]?.getD 0 = if v ∈ Decomp.kCore G k then 0 else 2 := by
  obtain ⟨d, -, hd, -, -, hst, -⟩ := h.exists_isMaxPeel
  rw [hst, getD_tab _ v.2]
  by_cases hv : v.val ∈ d <;> simp [hv, mem_kCore_iff hG hd]

/-- For the rows of a graph, the degree array holds the number of neighbours in the
`k`-core. -/
theorem Peeled.cur_getD (hG : IsRowsOf G R) (h : Peeled t a O N n k R σ τ) (v : Fin n) :
    (τ.arr a)[v.val]?.getD 0 = Decomp.degIn G (Decomp.kCore G k) v := by
  obtain ⟨d, -, hd, -, hcur, -⟩ := h.exists_isMaxPeel
  rw [hcur, getD_tab _ v.2, degIn_kCore_eq_rdeg hG hd]

/-- For the rows of a graph, the read pointer counts the vertices outside the `k`-core. -/
theorem Peeled.card_kCore (hG : IsRowsOf G R) (h : Peeled t a O N n k R σ τ) :
    #(Decomp.kCore G k) + τ.var (t + 3) = n := by
  obtain ⟨d, -, hd, -, -, -, -, h3, -⟩ := h.exists_isMaxPeel
  rw [h3, card_kCore_add hG hd]

end Outcome

end GraphLinear.Routines.Peel
