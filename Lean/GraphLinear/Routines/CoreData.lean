import GraphLinear.Routines.Peel
import GraphLinear.Core.Decomposition

/-!
# Core degrees, branch vertices and their numbers on the word RAM

After peeling to the `2`-core (`GraphLinear.Routines.Peel`), one pass over the vertices gives
the data that the kernel procedure compares and stores (`kernel def::decomposition`,
`kernel prop::completion` step 1): the core degrees, the branch vertices (core degree at least
three) and the numbers of core and branch vertices.

`coreData t a next` reads the degree array `a` and the state codes `a + 1` of the peeling routine,
overwrites the degrees outside the core by `0`, writes the indicator of the branch vertices into a
new array `a + 4` of `n` cells, counts the core vertices in the variable `t + 15` and the branch
vertices in `t + 16`, and runs `next`; it costs exactly `14 n + 6` operations
(`coreData_wp`). On the output of peeling with threshold two on the rows of a graph `G`
(`coreSplit_graph`): the degree array holds `coreDeg G`, the new array the indicator of
`branchSet G`, and the counts are `|core G|` and `|branchSet G|`.
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Finset Decomp

variable {w : ℕ}

/-- The degree of `v` kept by the pass: the degree `f v` for a vertex of state code `0`, and `0`
otherwise. -/
def cdOf (f g : ℕ → ℕ) (v : ℕ) : ℕ := if g v < 1 then f v else 0

/-- The branch indicator of the pass: `1` if the kept degree is at least three. -/
def brOf (f g : ℕ → ℕ) (v : ℕ) : ℕ := if 2 < cdOf f g v then 1 else 0

/-- One round of the pass: keep or clear the degree of `v`, count `v` if it is in the core, and
mark and count it if its kept degree is at least three. -/
def coreRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 12) (a + 1) (t + 6)) <| .seq (.alu .lt (t + 13) (t + 12) (t + 2)) <|
    .seq (.load (t + 11) a (t + 6)) <| .seq (.alu .mul (t + 11) (t + 11) (t + 13)) <|
    .seq (.store a (t + 6) (t + 11)) <| .seq (.alu .add (t + 15) (t + 15) (t + 13)) <|
    .seq (.const (t + 14) 2) <| .seq (.alu .lt (t + 10) (t + 14) (t + 11)) <|
    .seq (.store (a + 4) (t + 6) (t + 10)) <| .seq (.alu .add (t + 16) (t + 16) (t + 10)) <|
    .seq (.alu .add (t + 6) (t + 6) (t + 2)) (.alu .lt (t + 5) (t + 6) t)

/-- Allocate the branch array `a + 4`, run the pass over all vertices and run `next`. -/
def coreData (t a : ℕ) (next : Stmt) : Stmt :=
  .scope (a + 4) t <| .seq (.const (t + 15) 0) <| .seq (.const (t + 16) 0) <|
    .seq (.const (t + 6) 0) <| .seq (.alu .lt (t + 5) (t + 6) t) <|
    .seq (.loop (t + 5) (coreRound t a)) next

/-- The state of the pass after `i` vertices. -/
structure CoreAt (t a n : ℕ) (f g : ℕ → ℕ) (i : ℕ) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 2) = 1
  var_i : ρ.var (t + 6) = i
  flag : ρ.var (t + 5) = if i < n then 1 else 0
  cur : ρ.arr a = tab n fun v => if v < i then cdOf f g v else f v
  st : ρ.arr (a + 1) = tab n g
  br : ρ.arr (a + 4) = tab n fun v => if v < i then brOf f g v else 0
  nc : ρ.var (t + 15) = #((range i).filter fun v => g v < 1)
  nb : ρ.var (t + 16) = #((range i).filter fun v => 2 < cdOf f g v)

theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    #((range (i + 1)).filter p) = #((range i).filter p) + if p i then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem coreRound_wp {t a n i : ℕ} {f g : ℕ → ℕ} {ρ : HState} (hw : n + 2 < 2 ^ w)
    (hf : ∀ v < n, f v < 2 ^ w) (h : CoreAt t a n f g i ρ) (hi : i < n) :
    WP w (coreRound t a) (fun c ρ' => c = 12 ∧ CoreAt t a n f g (i + 1) ρ') ρ := by
  obtain ⟨h0, h2, h6, h5, hcur, hst, hbr, hnc, hnb⟩ := h
  have hci := card_filter_range_succ (fun v => g v < 1) i
  have hbi := card_filter_range_succ (fun v => 2 < cdOf f g v) i
  have hnc_le : #((range i).filter fun v => g v < 1) ≤ i :=
    (card_filter_le _ _).trans (by simp)
  have hnb_le : #((range i).filter fun v => 2 < cdOf f g v) ≤ i :=
    (card_filter_le _ _).trans (by simp)
  have hcd : f i * (if g i < 1 then 1 else 0) = cdOf f g i := by
    simp only [cdOf]; split_ifs <;> simp
  have hbr' : (if 2 < cdOf f g i then 1 else 0) = brOf f g i := rfl
  have hfi := hf i hi
  have hcdle : cdOf f g i ≤ f i := by simp only [cdOf]; split_ifs <;> omega
  have hbrle : brOf f g i ≤ 1 := by simp only [brOf]; split_ifs <;> omega
  wp_simp [coreRound, h6, h2, h0, hcur, hst, hbr, hnc, hnb, getD_tab _ hi, set_tab, length_tab,
    hi, lt_self_iff_false, hcd, hbr']
  refine ⟨by split_ifs <;> omega, by omega, by split_ifs <;> omega, by omega, by omega,
    by omega, by omega, by split_ifs <;> omega, ?_⟩
  refine ⟨by simp [h0], by simp [h2], by simp, by simp, ?_, by simp [hst], ?_, ?_, ?_⟩
  · simp only [HState.setVar_arr, HState.setArr_arr, show a ≠ a + 4 by omega, ↓reduceIte]
    refine tab_congr fun v _ => ?_
    by_cases hv : v = i
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; split_ifs <;> first | rfl | omega
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
    refine tab_congr fun v _ => ?_
    by_cases hv : v = i
    · subst hv; simp
    · simp only [Function.update_of_ne hv]; split_ifs <;> first | rfl | omega
  · rw [hci]; simp
  · rw [hbi, hbr']; simp

theorem coreLoop_wp {t a n : ℕ} {f g : ℕ → ℕ} {ρ : HState} (hw : n + 2 < 2 ^ w)
    (hf : ∀ v < n, f v < 2 ^ w) (h : CoreAt t a n f g 0 ρ) :
    WP w (.loop (t + 5) (coreRound t a)) (fun c ρ' => c = 13 * n + 1 ∧ CoreAt t a n f g n ρ') ρ :=
  wp_loop_count_const n (fun i ρ => CoreAt t a n f g i ρ) 12
    (fun i ρ hi h => by rw [h.flag]; split_ifs <;> simp <;> omega)
    (fun i ρ hi h => coreRound_wp hw hf h hi) (fun ρ h => ⟨by ring, h⟩) h

/-- What the pass leaves for its continuation, from the state `σ` before: the kept degrees, the
state codes, the branch indicator, the two counts, the variables below `t + 5` and above
`t + 16` and the arrays other than `a` and `a + 4` unchanged, one more live array of `n`
cells, and the streams and the tape unchanged. -/
structure CoreSplit (t a n : ℕ) (f g : ℕ → ℕ) (σ τ : HState) : Prop where
  cur : τ.arr a = tab n (cdOf f g)
  st : τ.arr (a + 1) = tab n g
  br : τ.arr (a + 4) = tab n (brOf f g)
  nc : τ.var (t + 15) = #((range n).filter fun v => g v < 1)
  nb : τ.var (t + 16) = #((range n).filter fun v => 2 < cdOf f g v)
  var : ∀ x, x < t + 5 ∨ t + 16 < x → τ.var x = σ.var x
  arr : ∀ B, B ≠ a → B ≠ a + 4 → τ.arr B = σ.arr B
  live : τ.live = (a + 4) :: σ.live
  used : τ.used = σ.used + n
  inp : τ.inp = σ.inp
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

/-- **Core degrees and branch vertices.** With `n` in `t`, `1` in `t + 2`, the degrees `f` in
the array `a` and the state codes `g` in `a + 1`, `coreData` runs its continuation in a state
described by `CoreSplit`, at a cost of exactly `14 n + 6` operations before the continuation. -/
theorem coreData_wp {t a n : ℕ} {f g : ℕ → ℕ} {next : Stmt} {Q : ℕ → HState → Prop}
    {σ : HState} (hw : σ.used + n + 2 < 2 ^ w) (hf : ∀ v < n, f v < 2 ^ w)
    (h0 : σ.var t = n) (h2 : σ.var (t + 2) = 1) (ha : σ.arr a = tab n f)
    (ha1 : σ.arr (a + 1) = tab n g) (hl : a + 4 ∉ σ.live)
    (hk : ∀ τ, CoreSplit t a n f g σ τ →
      WP w next (fun c τ' => Q (c + (14 * n + 6)) (τ'.free (a + 4))) τ) :
    WP w (coreData t a next) Q σ := by
  wp_simp [coreData, h0, hl]
  refine ⟨by omega, by split_ifs <;> omega, ?_⟩
  set σ₁ := ((((σ.alloc (a + 4) n).setVar (t + 15) 0).setVar (t + 16) 0).setVar (t + 6) 0).setVar
    (t + 5) (if 0 < n then 1 else 0) with hσ₁
  have h0' : CoreAt t a n f g 0 σ₁ := by
    refine ⟨by rw [hσ₁]; simp [h0], by rw [hσ₁]; simp [h2], by rw [hσ₁]; simp,
      by rw [hσ₁]; simp, ?_, by rw [hσ₁]; simp [ha1], ?_, by rw [hσ₁]; simp, by rw [hσ₁]; simp⟩
    · simp only [hσ₁, HState.setVar_arr, HState.alloc_arr, show a ≠ a + 4 by omega,
        ↓reduceIte, ha]
      exact tab_congr fun v _ => by simp
    · simp only [hσ₁, HState.setVar_arr, HState.alloc_arr, ↓reduceIte, replicate_eq_tab]
      exact tab_congr fun v _ => by simp
  refine (((coreLoop_wp (by omega) hf h0').frame').used_frame fun A _ => by
    simp [coreRound, Stmt.Pushes]).mono fun c σ₂ ⟨⟨⟨hc, hC⟩, hfr⟩, hu⟩ => ?_
  have hasg : ∀ x, x < t + 5 ∨ t + 16 < x → σ₂.var x = σ.var x := fun x hx => by
    rw [hfr.var x fun h => by
      simp only [coreRound, Stmt.Assigns, false_or] at h; omega, hσ₁]
    simp only [HState.setVar_apply, HState.alloc_var]
    split_ifs <;> first | rfl | omega
  refine (hk σ₂ ⟨?_, hC.st, ?_, ?_, ?_, hasg, fun B h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono
    fun c' τ' h => ?_
  · rw [hC.cur]; exact tab_congr fun v hv => by simp [hv]
  · rw [hC.br]; exact tab_congr fun v hv => by simp [hv]
  · exact hC.nc
  · exact hC.nb
  · rw [hfr.arr B fun h => by simp [coreRound, Stmt.Writes] at h; omega, hσ₁]
    simp [h2]
  · rw [hfr.live, hσ₁]; simp
  · rw [hu, hσ₁]; simp [HState.used_alloc _ hl]
  · rw [hfr.inp (by simp [coreRound, Stmt.Reads]), hσ₁]; simp
  · rw [hfr.out (by simp [coreRound, Stmt.Prints]), hσ₁]; simp
  · rw [(hfr.tape (by simp [coreRound, Stmt.Moves])).1, hσ₁]; simp
  · rw [(hfr.tape (by simp [coreRound, Stmt.Moves])).2, hσ₁]; simp
  · rw [hc, show 1 + (1 + (1 + (1 + (13 * n + 1 + c')))) + n + 1 = c' + (14 * n + 6) by ring]
    exact h

/-! ### Core degrees and branch vertices of a graph -/

/-- Counting vertices of `[n]` by their numbers. -/
theorem card_filter_fin {n : ℕ} (p : ℕ → Prop) [DecidablePred p] (q : Fin n → Prop)
    [DecidablePred q] (hpq : ∀ v : Fin n, q v ↔ p v.val) :
    #((univ : Finset (Fin n)).filter q) = #((range n).filter p) := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, (hpq y).1 hy⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, (hpq ⟨x, hx⟩).2 hp, rfl⟩

variable {n : ℕ} {R : ℕ → List ℕ} {d : List ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- After peeling with threshold two, the kept degree of a vertex is its core degree. -/
theorem cdOf_eq_coreDeg (hG : IsRowsOf G R) (hd : IsMaxPeel n R 2 d) (v : Fin n) :
    cdOf (rdeg R d) (fun x => if x ∈ d then 2 else 0) v.val = coreDeg G v := by
  by_cases hv : v.val ∈ d
  · have hc : v ∉ core G := fun h => (mem_kCore_iff hG hd).1 h hv
    simp [cdOf, hv, coreDeg_eq_zero G hc]
  · have hc : v ∈ core G := (mem_kCore_iff hG hd).2 hv
    simp only [cdOf, hv, ↓reduceIte, Nat.zero_lt_one]
    rw [coreDeg_eq_degIn G hc, core, degIn_kCore_eq_rdeg hG hd]

/-- **The data of the `2`-core.** After peeling with threshold two on the rows of `G` and the
pass `coreData`, the degree array holds the core degrees, the new array the indicator of the
branch vertices, and the two counts are the numbers of core and branch vertices. -/
theorem coreSplit_graph {t a : ℕ} {σ τ : HState} (hG : IsRowsOf G R) (hd : IsMaxPeel n R 2 d)
    (h : CoreSplit t a n (rdeg R d) (fun x => if x ∈ d then 2 else 0) σ τ) :
    (∀ v : Fin n, (τ.arr a)[v.val]?.getD 0 = coreDeg G v) ∧
      (∀ v : Fin n, (τ.arr (a + 4))[v.val]?.getD 0 = if v ∈ branchSet G then 1 else 0) ∧
      τ.var (t + 15) = #(core G) ∧ τ.var (t + 16) = #(branchSet G) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_, ?_⟩
  · rw [h.cur, getD_tab _ v.2, cdOf_eq_coreDeg hG hd]
  · rw [h.br, getD_tab _ v.2, brOf, cdOf_eq_coreDeg hG hd]
    by_cases h3 : 3 ≤ coreDeg G v
    · simp [show 2 < coreDeg G v by omega, (mem_branchSet_iff G).2 h3]
    · simp [show ¬ 2 < coreDeg G v by omega, mem_branchSet_iff, h3]
  · rw [h.nc, core, kCore_eq_filter hG hd]
    refine (card_filter_fin _ _ fun v => ?_).symm
    by_cases hx : v.val ∈ d <;> simp [hx]
  · have hb : branchSet G = univ.filter fun v : Fin n =>
        2 < cdOf (rdeg R d) (fun x => if x ∈ d then 2 else 0) v.val := by
      ext v
      simp only [mem_filter, mem_univ, true_and, cdOf_eq_coreDeg hG hd, mem_branchSet_iff]
      omega
    rw [h.nb, hb]
    exact (card_filter_fin _ _ fun v => Iff.rfl).symm

end GraphLinear.Routines.Peel
