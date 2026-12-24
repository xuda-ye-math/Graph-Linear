import GraphLinear.Routines.CoreData
import GraphLinear.Kernel.Seeds

/-!
# Leaf counts on the word RAM

The numbers `leafCount G v` of neighbours of degree one (`kernel def::seeds`: `d₁(v)`, the
counts behind the candidates and the bits of the seed test) for all vertices at once, from the
rows `R` of a graph (offsets in the array `O`, entries in the array `N`, as for
`GraphLinear.Routines.Peel`). `leafCounts t a O N next` allocates an array `a` of `n` cells, adds
one to the cell of the only neighbour of every vertex of degree one, and runs `next`
(`leafCounts_wp`, at most `14 n + 4` operations). The cell of `v` then holds the number of
vertices whose row is `[v]`, and for the rows of a graph `G` this is `leafCount G v`
(`leafCount_eq`).
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset Decomp

variable {w : ℕ}

/-- The number of vertices below `i` whose row is `[v]`. -/
def lcount (R : ℕ → List ℕ) (i v : ℕ) : ℕ := #((range i).filter fun x => R x = [v])

/-- One round: if the row of `i` has length one, add one to the cell of its entry. -/
def leafRound (t a O N : ℕ) : Stmt :=
  .seq (.load (t + 7) O (t + 6)) <| .seq (.alu .add (t + 14) (t + 6) (t + 2)) <|
    .seq (.load (t + 8) O (t + 14)) <| .seq (.alu .sub (t + 11) (t + 8) (t + 7)) <|
    .seq (.alu .eq (t + 13) (t + 11) (t + 2)) <|
    .seq (.ite (t + 13)
      (.seq (.load (t + 10) N (t + 7)) <| .seq (.load (t + 12) a (t + 10)) <|
        .seq (.alu .add (t + 12) (t + 12) (t + 2)) (.store a (t + 10) (t + 12))) .skip) <|
    .seq (.alu .add (t + 6) (t + 6) (t + 2)) (.alu .lt (t + 5) (t + 6) t)

/-- Allocate the array `a` of leaf counts, run the pass over all vertices and run `next`. -/
def leafCounts (t a O N : ℕ) (next : Stmt) : Stmt :=
  .scope a t <| .seq (.const (t + 6) 0) <| .seq (.alu .lt (t + 5) (t + 6) t) <|
    .seq (.loop (t + 5) (leafRound t a O N)) next

variable {n : ℕ} {R : ℕ → List ℕ}

/-- The state of the pass after `i` vertices. -/
structure LeafAt (t a O N n : ℕ) (R : ℕ → List ℕ) (i : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 2) = 1
  var_i : ρ.var (t + 6) = i
  flag : ρ.var (t + 5) = if i < n then 1 else 0
  offs : ρ.arr O = tab (n + 1) (ofs R)
  rows : ∀ v < n, ∀ j < (R v).length, (ρ.arr N)[ofs R v + j]? = (R v)[j]?
  cnt : ρ.arr a = tab n (lcount R i)

theorem lcount_le (R : ℕ → List ℕ) (i v : ℕ) : lcount R i v ≤ i :=
  (card_filter_le _ _).trans (by simp)

theorem leafRound_wp {t a O N i : ℕ} {ρ : HState} (hR : SymRows n R)
    (hw : n + ofs R n + 2 < 2 ^ w) (hOa : O ≠ a) (hNa : N ≠ a) (h : LeafAt t a O N n R i ρ)
    (hi : i < n) :
    WP w (leafRound t a O N) (fun c ρ' => c ≤ 12 ∧ LeafAt t a O N n R (i + 1) ρ') ρ := by
  obtain ⟨h0, h2, h6, h5, hO, hN, hcnt⟩ := h
  have hO1 : (ρ.arr O)[i]?.getD 0 = ofs R i := by rw [hO, getD_tab _ (by omega)]
  have hO2 : (ρ.arr O)[i + 1]?.getD 0 = ofs R (i + 1) := by rw [hO, getD_tab _ (by omega)]
  have hOlen : (ρ.arr O).length = n + 1 := by rw [hO, length_tab]
  have hd : ofs R (i + 1) - ofs R i = (R i).length := by rw [ofs_succ]; omega
  have hle : (R i).length ≤ ofs R n := length_le_ofs hi
  have hpn : ofs R (i + 1) ≤ ofs R n := ofs_mono R hi
  have hflag : (if i + 1 < n then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  by_cases h1 : (R i).length = 1
  · obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 h1
    have huR : u ∈ R i := by simp [hu]
    have hun : u < n := hR.lt i hi u huR
    have hNu : (ρ.arr N)[ofs R i + 0]? = some u := by
      rw [hN i hi 0 (by omega), hu]; rfl
    have hNlt : ofs R i < (ρ.arr N).length := by
      by_contra hc
      rw [Nat.add_zero, List.getElem?_eq_none (by omega)] at hNu
      exact absurd hNu (by simp)
    have hNu' : (ρ.arr N)[ofs R i]?.getD 0 = u := by rw [← Nat.add_zero (ofs R i), hNu]; rfl
    have hcu := lcount_le R i u
    wp_simp [leafRound, h6, h2, h0, hO1, hO2, hOlen, hd, h1, hNu', hcnt, getD_tab _ hun,
      length_tab, set_tab]
    refine ⟨by omega, by omega, by omega, by omega, by omega, hNlt, hun, by omega, hun, by omega,
      hflag, le_rfl, ?_⟩
    refine ⟨by simp [h0], by simp [h2], by simp, by simp, by simp [hO, hOa],
      by simpa [hNa] using hN, ?_⟩
    simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
    refine tab_congr fun v _ => ?_
    simp only [lcount, card_filter_range_succ, hu, List.cons.injEq, and_true]
    by_cases hv : v = u
    · subst hv; simp
    · simp [Function.update_of_ne hv, Ne.symm hv, lcount]
  · wp_simp [leafRound, h6, h2, h0, hO1, hO2, hOlen, hd, h1, hcnt]
    refine ⟨by omega, by omega, by omega, by omega, by omega, hflag, by norm_num, ?_⟩
    refine ⟨by simp [h0], by simp [h2], by simp, by simp, by simp [hO], by simpa using hN, ?_⟩
    simp only [HState.setVar_arr, hcnt]
    refine tab_congr fun v _ => ?_
    simp only [lcount, card_filter_range_succ]
    have : R i ≠ [v] := fun e => h1 (by simp [e])
    simp [this]

/-- What the pass leaves for its continuation, from the state `σ` before: the leaf counts in the
array `a`, the variables below `t + 5` and above `t + 14` and the other arrays unchanged, one
more live array of `n` cells, and the streams and the tape unchanged. -/
structure Leaves (t a n : ℕ) (R : ℕ → List ℕ) (σ τ : HState) : Prop where
  cnt : τ.arr a = tab n (lcount R n)
  var : ∀ x, x < t + 5 ∨ t + 14 < x → τ.var x = σ.var x
  arr : ∀ B, B ≠ a → τ.arr B = σ.arr B
  live : τ.live = a :: σ.live
  used : τ.used = σ.used + n
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- **Leaf counts.** With `n` in `t`, `1` in `t + 2`, the offsets of the rows of a symmetric
loopless relation in `O` and the rows in `N`, `leafCounts` runs its continuation in a state
described by `Leaves`, at a cost of at most `14 n + 4` operations before the continuation. -/
theorem leafCounts_wp {t a O N : ℕ} {next : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (hR : SymRows n R) (hw : σ.used + n + ofs R n + 2 < 2 ^ w) (hOa : O ≠ a) (hNa : N ≠ a)
    (h0 : σ.var t = n) (h2 : σ.var (t + 2) = 1) (hO : σ.arr O = tab (n + 1) (ofs R))
    (hN : ∀ v < n, ∀ j < (R v).length, (σ.arr N)[ofs R v + j]? = (R v)[j]?)
    (hl : a ∉ σ.live)
    (hk : ∀ τ, Leaves t a n R σ τ →
      WP w next (fun c τ' => ∀ c₀ ≤ 14 * n + 4, Q (c + c₀) (τ'.free a)) τ) :
    WP w (leafCounts t a O N next) Q σ := by
  wp_simp [leafCounts, h0, hl]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  set σ₁ := ((σ.alloc a n).setVar (t + 6) 0).setVar (t + 5) (if 0 < n then 1 else 0) with hσ₁
  have h0' : LeafAt t a O N n R 0 σ₁ := by
    refine ⟨by rw [hσ₁]; simp [h0], by rw [hσ₁]; simp [h2], by rw [hσ₁]; simp,
      by rw [hσ₁]; simp, by rw [hσ₁]; simp [hO, hOa], by rw [hσ₁]; simpa [hNa] using hN, ?_⟩
    rw [hσ₁]
    simp only [HState.setVar_arr, HState.alloc_arr, ↓reduceIte, replicate_eq_tab]
    exact tab_congr fun v _ => by simp [lcount]
  refine (((wp_loop_count_le n (fun i ρ => LeafAt t a O N n R i ρ) (fun _ => 12)
    (fun i ρ hi h => by rw [h.flag]; split_ifs <;> simp <;> omega)
    (fun i ρ hi h => leafRound_wp hR (by omega) hOa hNa h hi)
    (fun c ρ hc h => (show c ≤ 13 * n + 1 ∧ LeafAt t a O N n R n ρ from
      ⟨by simpa [Finset.sum_const, mul_comm] using hc, h⟩)) h0').frame').used_frame
    fun A _ => by simp [leafRound, Stmt.Pushes]).mono fun c σ₂ ⟨⟨⟨hc, hL⟩, hfr⟩, hu⟩ => ?_
  have hasg : ∀ x, x < t + 5 ∨ t + 14 < x → σ₂.var x = σ.var x := fun x hx => by
    rw [hfr.var x fun h => by
      simp only [leafRound, Stmt.Assigns, or_false] at h; omega, hσ₁]
    simp only [HState.setVar_apply, HState.alloc_var]
    split_ifs <;> first | rfl | omega
  refine (hk σ₂ ⟨hL.cnt, hasg, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun c' τ' h => ?_
  · rw [hfr.arr B fun h => by simp [leafRound, Stmt.Writes] at h; omega, hσ₁]
    simp [hB]
  · rw [hfr.live, hσ₁]; simp
  · rw [hu, hσ₁]; simp [HState.used_alloc _ hl]
  · rw [hfr.inp (by simp [leafRound, Stmt.Reads]), hσ₁]; simp
  · rw [hfr.out (by simp [leafRound, Stmt.Prints]), hσ₁]; simp
  · rw [(hfr.tape (by simp [leafRound, Stmt.Moves])).1, hσ₁]; simp
  · rw [(hfr.tape (by simp [leafRound, Stmt.Moves])).2, hσ₁]; simp
  · rw [show 1 + (1 + (c + c')) + n + 1 = c' + (c + n + 3) by ring]
    exact h _ (by omega)

/-- **Leaf counts of a graph.** For the rows of `G`, the number of vertices whose row is `[v]`
is the number `leafCount G v` of neighbours of `v` of degree one. -/
theorem leafCount_eq {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsRowsOf G R)
    (v : Fin n) : Kernel.leafCount G v = lcount R n v := by
  have hdeg : ∀ x : Fin n, G.degree x = (R x).length := fun x => by
    have := degIn_sdiff_eq_rdeg hG [] x
    simpa [degIn, ← SimpleGraph.card_neighborFinset_eq_degree] using this
  rw [Kernel.leafCount, lcount]
  rw [show (G.neighborFinset v).filter (fun x => G.degree x = 1) =
      univ.filter fun x : Fin n => G.Adj v x ∧ G.degree x = 1 by ext; simp]
  refine card_filter_fin _ _ fun x => ?_
  rw [hdeg]
  constructor
  · rintro ⟨hadj, h1⟩
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 h1
    have : v.val ∈ R x := ((hG x).2 v.val).2 ⟨v.2, hadj.symm⟩
    rw [hu, List.mem_singleton] at this
    rw [hu, this]
  · intro hx
    have : v.val ∈ R x := by simp [hx]
    obtain ⟨hv, hadj⟩ := ((hG x).2 v.val).1 this
    exact ⟨hadj.symm, by simp [hx]⟩

end GraphLinear.Routines.Peel
