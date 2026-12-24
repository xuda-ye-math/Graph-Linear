import GraphLinear.Dense.PropStepCount
import GraphLinear.Dense.PropStepPairs
import GraphLinear.Structured.IncidenceFill

/-!
# One propagation step on the word RAM: the scan of the rows of the batch

The batch `W` of a step is stored after the `nn` names (array `d + 3`); the incidence lists
`H` give the offsets (array `a + 3`) and the rows (array `a + 2`).

* `degPass`: the variable `v + 53` receives the degree sum `D` of the batch, in at most
  `10 |W| + 4` operations (`degPass_wp`);
* `scanPass`: for every entry `y` of the row of the vertex at the position `j` of the batch
  with a nonzero code `code y` (array `d + 4`), the pair `(code y - 1, j)` is stored in the
  arrays `d + 26`, `d + 27` of `D` cells, in at most `11 D + 12 |W| + 4` operations; the
  variable `v + 68` receives the number of pairs (`scanPass_wp`). The pairs are
  `pairsUpTo code (row H) W |W|`.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Structured.Incidence Routines

variable {w : ℕ}

/-! ### The degree sum of the batch -/

/-- Add the degree of the vertex at the position `j` (variable `v + 45`) of the batch. -/
def degRound (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 47) (v + 6) (v + 45)) <| .seq (.load (v + 48) (d + 3) (v + 47)) <|
  .seq (.load (v + 49) (a + 3) (v + 48)) <| .seq (.alu .add (v + 50) (v + 48) (t + 4)) <|
  .seq (.load (v + 51) (a + 3) (v + 50)) <| .seq (.alu .sub (v + 52) (v + 51) (v + 49))
    (.alu .add (v + 53) (v + 53) (v + 52))

/-- The degree sum of the `|W|` vertices of the batch (variable `v + 43`). -/
def degPass (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 53) 0) (forLoop (v + 45) (v + 43) (v + 46) (t + 4) (degRound t a v d))

/-- The degree sum of a duplicate-free list of vertices is at most the number of incidences. -/
theorem sum_deg_le {H : List (ℕ × ℕ)} {n : ℕ} (hH : ∀ p ∈ H, p.1 < n) {W : List ℕ}
    (hnd : W.Nodup) (hWn : ∀ x ∈ W, x < n) : (W.map (deg H)).sum ≤ H.length := by
  rw [← off_eq_length hH, off, ← List.sum_toFinset _ hnd]
  exact Finset.sum_le_sum_of_subset fun x hx => Finset.mem_range.2 (hWn x (by simpa using hx))

theorem take_succ_getD' {W : List ℕ} {j : ℕ} (hj : j < W.length) :
    W.take (j + 1) = W.take j ++ [W.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

theorem degPass_core {t a v d n nn M : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hda : a + 4 ≤ d ∨ d + 100 ≤ a)
    (hM : σ.var (v + 43) = M) (hnn : σ.var (v + 6) = nn) (h1 : σ.var (t + 4) = 1)
    (hWl : W.length = M) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hnd : W.Nodup)
    (hoff : σ.arr (a + 3) = tab (n + 1) (off H)) (hH : ∀ p ∈ H, p.1 < n)
    (hw : nn + n + H.length + 2 < 2 ^ w) :
    WP w (degPass t a v d) (fun c τ => c ≤ 10 * M + 4 ∧
      τ.var (v + 53) = (W.map (deg H)).sum) σ := by
  rw [degPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  have hsum := sum_deg_le hH hnd hWn
  refine forLoop_wp_const M (fun j ρ => ρ.arr = σ.arr ∧ ρ.var (v + 6) = nn ∧
      ρ.var (v + 53) = ((W.take j).map (deg H)).sum) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [degRound, Stmt.Assigns]) (by simp [degRound, Stmt.Assigns])
    (by simp [degRound, Stmt.Assigns]; omega)
    (by simp [hM]) (by simp [show t ≠ v + 49 by omega, h1]) (by omega)
    (fun k ρ x h => by simpa [show v + 6 ≠ v + 45 by omega, show v + 53 ≠ v + 45 by omega]
      using h)
    (fun k ρ x h => by simpa [show v + 6 ≠ v + 46 by omega, show v + 53 ≠ v + 46 by omega]
      using h)
    ⟨by simp, by simp [hnn], by simp⟩ (fun j ρ hj ⟨ha, h6, h53⟩ hjv _ hone => ?_)
    (fun c ρ hc ⟨_, _, h53⟩ _ _ _ _ => ⟨by omega, by rwa [List.take_of_length_le (by omega)]
      at h53⟩)
  have hjW : j < W.length := by omega
  have hx := hWn _ (List.getD_eq_getElem W 0 hjW ▸ List.getElem_mem hjW)
  set x := W.getD j 0 with hx_def
  have hx3 : (ρ.arr (d + 3))[nn + j]?.getD 0 = x := by rw [ha]; exact hW j hj
  have ho0 : (ρ.arr (a + 3))[x]?.getD 0 = off H x := by rw [ha, hoff, getD_tab _ (by omega)]
  have ho1 : (ρ.arr (a + 3))[x + 1]?.getD 0 = off H (x + 1) := by
    rw [ha, hoff, getD_tab _ (by omega)]
  have hl3' : (ρ.arr (a + 3)).length = n + 1 := by rw [ha, hoff, length_tab]
  have hd : off H (x + 1) - off H x = deg H x := by rw [off_succ]; omega
  have hle : off H (x + 1) ≤ H.length := off_le_length hH (by omega)
  have hpre : ((W.take (j + 1)).map (deg H)).sum = ((W.take j).map (deg H)).sum + deg H x := by
    rw [take_succ_getD' hjW, List.map_append, List.sum_append]
    simp [hx_def]
  have hpre_le : ((W.take (j + 1)).map (deg H)).sum ≤ H.length := by
    refine le_trans ?_ hsum
    have := congrArg (fun L => (L.map (deg H)).sum) (List.take_append_drop (j + 1) W)
    simp only [List.map_append, List.sum_append] at this
    omega
  have e43 : t ≠ v + 43 := by omega
  have e45 : t ≠ v + 45 := by omega
  have e44 : t ≠ v + 44 := by omega
  have hl3'' : nn + j < (ρ.arr (d + 3)).length := by rw [ha]; omega
  wp_simp [degRound, hjv, h6, hx3, ho0, ho1, hl3', h53, hone, hd, e43, e44, e45]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, le_rfl, ha,
    by omega⟩

/-- **The degree sum of the batch.** With the `M` vertices of the batch `W` after the `nn`
names (array `d + 3`) and the offsets of the incidence lists `H` (array `a + 3`), the variable
`v + 53` receives `∑_{x ∈ W} deg H x` in at most `10 M + 4` operations; only the variables
`v + 45, …, v + 53` change. -/
theorem degPass_wp {t a v d n nn M : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hda : a + 4 ≤ d ∨ d + 100 ≤ a)
    (hM : σ.var (v + 43) = M) (hnn : σ.var (v + 6) = nn) (h1 : σ.var (t + 4) = 1)
    (hWl : W.length = M) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hnd : W.Nodup)
    (hoff : σ.arr (a + 3) = tab (n + 1) (off H)) (hH : ∀ p ∈ H, p.1 < n)
    (hw : nn + n + H.length + 2 < 2 ^ w) :
    WP w (degPass t a v d) (fun c τ => c ≤ 10 * M + 4 ∧
      τ.var (v + 53) = (W.map (deg H)).sum ∧ Keeps (win v 45 54) (fun _ => False) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((degPass_core ht hda hM hnn h1 hWl hW hl3 hMn hWn hnd hoff hH hw).frame').used_frame
    fun B _ => by simp [degPass, forLoop, degRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [degPass, forLoop, degRound, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by simp [degPass, forLoop, degRound, Stmt.Writes] at h)
      (by simp [degPass, forLoop, degRound, Stmt.Reads])
      (by simp [degPass, forLoop, degRound, Stmt.Prints])
      (by simp [degPass, forLoop, degRound, Stmt.Moves]), hf.live, hu⟩

/-! ### The scan of the rows of the batch -/

/-- One entry of a row: the entry `e := e₀ + r` (variables `v + 58`, `v + 62`), its vertex `y`
and the code of `y`; a nonzero code gives the pair `(code - 1, j)` (`j` in `v + 54`), stored at
the position `v + 68` of the arrays `d + 26`, `d + 27`. -/
def scanEntry (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 64) (v + 58) (v + 62)) <| .seq (.load (v + 65) (a + 2) (v + 64)) <|
  .seq (.load (v + 66) (d + 4) (v + 65)) <|
  .ite (v + 66)
    (.seq (.alu .sub (v + 67) (v + 66) (t + 4)) <| .seq (.store (d + 26) (v + 68) (v + 67)) <|
      .seq (.store (d + 27) (v + 68) (v + 54)) (.alu .add (v + 68) (v + 68) (t + 4)))
    .skip

/-- The row of the vertex at the position `j` (variable `v + 54`) of the batch. -/
def scanRound (t a v d : ℕ) : Stmt :=
  .seq (.alu .add (v + 56) (v + 6) (v + 54)) <| .seq (.load (v + 57) (d + 3) (v + 56)) <|
  .seq (.load (v + 58) (a + 3) (v + 57)) <| .seq (.alu .add (v + 59) (v + 57) (t + 4)) <|
  .seq (.load (v + 60) (a + 3) (v + 59)) <| .seq (.alu .sub (v + 61) (v + 60) (v + 58)) <|
    forLoop (v + 62) (v + 61) (v + 63) (t + 4) (scanEntry t a v d)

/-- The scan of the rows of the `|W|` vertices of the batch (variable `v + 43`). -/
def scanPass (t a v d : ℕ) : Stmt :=
  .seq (.const (v + 68) 0) (forLoop (v + 54) (v + 43) (v + 55) (t + 4) (scanRound t a v d))

/-- The pairs `P` are stored in the arrays `d + 26`, `d + 27` of `D` cells, their number in the
variable `v + 68`; the other arrays and the variable `v + 6` are those of `σ`. -/
structure ScanAt (v d D : ℕ) (σ : HState) (P : List (ℕ × ℕ)) (ρ : HState) : Prop where
  arr : ∀ B, B ≠ d + 26 → B ≠ d + 27 → ρ.arr B = σ.arr B
  vnn : ρ.var (v + 6) = σ.var (v + 6)
  p1 : ρ.arr (d + 26) = tab D fun i => (P.map Prod.fst).getD i 0
  p2 : ρ.arr (d + 27) = tab D fun i => (P.map Prod.snd).getD i 0
  len : ρ.var (v + 68) = P.length

theorem ScanAt.setVar {v d D : ℕ} {σ ρ : HState} {P : List (ℕ × ℕ)} (h : ScanAt v d D σ P ρ)
    {x : ℕ} (h6 : x ≠ v + 6) (h68 : x ≠ v + 68) (y : ℕ) : ScanAt v d D σ P (ρ.setVar x y) :=
  ⟨h.arr, by simp [Ne.symm h6, h.vnn], h.p1, h.p2, by simp [Ne.symm h68, h.len]⟩

theorem tab_pairs_append (D : ℕ) (P : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    tab D (Function.update (fun i => (P.map Prod.fst).getD i 0) P.length p.1) =
      tab D (fun i => ((P ++ [p]).map Prod.fst).getD i 0) ∧
    tab D (Function.update (fun i => (P.map Prod.snd).getD i 0) P.length p.2) =
      tab D (fun i => ((P ++ [p]).map Prod.snd).getD i 0) := by
  constructor <;> refine tab_congr fun i _ => ?_ <;>
    rw [List.map_append, List.map_cons, List.map_nil, getD_append_singleton,
      Function.update_apply, List.length_map]

theorem scanEntry_wp {t a v d n D N j x r : ℕ} {H : List (ℕ × ℕ)} {code : ℕ → ℕ}
    {P : List (ℕ × ℕ)} {σ ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hx : x < n) (hr : r < deg H x)
    (hrow : ∀ x < n, ∀ r < deg H x, (σ.arr (a + 2))[off H x + r]? = (row H x)[r]?)
    (hl2 : (σ.arr (a + 2)).length = H.length) (hH : ∀ p ∈ H, p.1 < n)
    (hRn : ∀ x < n, ∀ y ∈ row H x, y < n) (hcode : σ.arr (d + 4) = tab n code)
    (hcN : ∀ y, code y ≤ N) (hPD : P.length < D) (hDH : D ≤ H.length)
    (hw : n + H.length + N + 2 < 2 ^ w) (h : ScanAt v d D σ P ρ) (hj : ρ.var (v + 54) = j)
    (h58 : ρ.var (v + 58) = off H x)
    (hrv : ρ.var (v + 62) = r) (hone : ρ.var (t + 4) = 1) :
    WP w (scanEntry t a v d) (fun c ρ' => c ≤ 8 ∧
      ScanAt v d D σ (P ++ pairsOf code j [(row H x).getD r 0]) ρ' ∧
      ρ'.var (v + 54) = j ∧ ρ'.var (v + 58) = off H x) ρ := by
  have hle : off H (x + 1) ≤ H.length := off_le_length hH (by omega)
  have hoe : off H x + r < H.length := by rw [off_succ] at hle; omega
  have hr' : r < (row H x).length := hr
  have hy : (ρ.arr (a + 2))[off H x + r]?.getD 0 = (row H x).getD r 0 := by
    rw [h.arr _ (by omega) (by omega), hrow x hx r hr, List.getElem?_eq_getElem hr',
      List.getD_eq_getElem _ _ hr', Option.getD_some]
  have hyn : (row H x).getD r 0 < n :=
    hRn x hx _ (List.getD_eq_getElem _ _ hr' ▸ List.getElem_mem hr')
  have hcd : (ρ.arr (d + 4))[(row H x).getD r 0]?.getD 0 = code ((row H x).getD r 0) := by
    rw [h.arr _ (by omega) (by omega), hcode, getD_tab _ hyn]
  have hl2' : (ρ.arr (a + 2)).length = H.length := by rw [h.arr _ (by omega) (by omega), hl2]
  have hl4 : (ρ.arr (d + 4)).length = n := by
    rw [h.arr _ (by omega) (by omega), hcode, length_tab]
  have e60 : t ≠ v + 60 := by omega
  have e61 : t ≠ v + 61 := by omega
  have e62 : t ≠ v + 62 := by omega
  have e63 : t ≠ v + 63 := by omega
  have e64 : t ≠ v + 64 := by omega
  have hcy := hcN ((row H x).getD r 0)
  by_cases h0 : code ((row H x).getD r 0) = 0
  · wp_simp [scanEntry, h58, hrv, hy, hcd, hl2', hl4, h0, hone, e60, e61, e62, e63, e64]
    refine ⟨by omega, by omega, by omega, by omega, ?_, hj⟩
    rw [pairsOf_singleton]
    simp only [h0, ↓reduceIte, List.append_nil]
    exact ((h.setVar (by omega) (by omega) _).setVar (by omega) (by omega) _).setVar
      (by omega) (by omega) _
  · have hP1 := (tab_pairs_append D P (code ((row H x).getD r 0) - 1, j)).1
    have hP2 := (tab_pairs_append D P (code ((row H x).getD r 0) - 1, j)).2
    wp_simp [scanEntry, h58, hrv, hy, hcd, hl2', hl4, h0, hone, h.len, h.p1, h.p2, hj,
      e60, e61, e62, e63, e64, set_tab]
    refine ⟨by omega, by omega, by omega, by omega, by simp; omega, by simp; omega,
      by omega, le_rfl, ?_⟩
    rw [pairsOf_singleton]
    simp only [h0, ↓reduceIte]
    refine ⟨fun B h26 h27 => ?_, ?_, ?_, ?_, by simp⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, h26, h27, ↓reduceIte]
      exact h.arr B h26 h27
    · simp only [HState.setVar_apply, HState.setArr_var]
      simp [h.vnn]
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte,
        show d + 26 ≠ d + 27 by omega]
      exact hP1
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      exact hP2

theorem sum_take_succ (f : ℕ → ℕ) {W : List ℕ} {j : ℕ} (hj : j < W.length) :
    ((W.take (j + 1)).map f).sum = ((W.take j).map f).sum + f (W.getD j 0) := by
  rw [take_succ_getD' hj, List.map_append, List.sum_append]
  simp

theorem sum_range_getD_take (f : ℕ → ℕ) {W : List ℕ} : ∀ {j : ℕ}, j ≤ W.length →
    ((List.range j).map fun i => f (W.getD i 0)).sum = ((W.take j).map f).sum
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_getD_take f (by omega),
      sum_take_succ f (by omega)]
    simp

theorem finset_sum_getD_take (f : ℕ → ℕ) {W : List ℕ} : ∀ {j : ℕ}, j ≤ W.length →
    ∑ k ∈ Finset.range j, f (W.getD k 0) = ((W.take j).map f).sum
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Finset.sum_range_succ, finset_sum_getD_take f (by omega), sum_take_succ f (by omega)]

/-- The number of pairs of the first `j` rows is at most their degree sum. -/
theorem length_pairsUpTo_row {code : ℕ → ℕ} {H : List (ℕ × ℕ)} {W : List ℕ} {j : ℕ}
    (hj : j ≤ W.length) :
    (pairsUpTo code (row H) W j).length ≤ ((W.take j).map (deg H)).sum :=
  (length_pairsUpTo_le code (row H) W j).trans_eq (sum_range_getD_take (deg H) hj)

theorem scanRound_wp {t a v d n nn D N M j : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ}
    {code : ℕ → ℕ} {σ ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hWl : W.length = M) (hj : j < M)
    (hnn : σ.var (v + 6) = nn) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hoff : σ.arr (a + 3) = tab (n + 1) (off H))
    (hrow : ∀ x < n, ∀ r < deg H x, (σ.arr (a + 2))[off H x + r]? = (row H x)[r]?)
    (hl2 : (σ.arr (a + 2)).length = H.length) (hH : ∀ p ∈ H, p.1 < n)
    (hRn : ∀ x < n, ∀ y ∈ row H x, y < n) (hcode : σ.arr (d + 4) = tab n code)
    (hcN : ∀ y, code y ≤ N) (hDs : (W.map (deg H)).sum = D) (hDH : D ≤ H.length)
    (hw : nn + n + H.length + N + 2 < 2 ^ w)
    (h : ScanAt v d D σ (pairsUpTo code (row H) W j) ρ) (hjv : ρ.var (v + 54) = j)
    (hone : ρ.var (t + 4) = 1) :
    WP w (scanRound t a v d) (fun c ρ' => c ≤ 11 * deg H (W.getD j 0) + 9 ∧
      ScanAt v d D σ (pairsUpTo code (row H) W (j + 1)) ρ') ρ := by
  have hjW : j < W.length := by omega
  set x := W.getD j 0 with hx_def
  have hx : x < n :=
    hWn _ (by rw [hx_def, List.getD_eq_getElem W 0 hjW]; exact List.getElem_mem hjW)
  have hx3 : (ρ.arr (d + 3))[nn + j]?.getD 0 = x := by
    rw [h.arr _ (by omega) (by omega)]; exact hW j hj
  have ho0 : (ρ.arr (a + 3))[x]?.getD 0 = off H x := by
    rw [h.arr _ (by omega) (by omega), hoff, getD_tab _ (by omega)]
  have ho1 : (ρ.arr (a + 3))[x + 1]?.getD 0 = off H (x + 1) := by
    rw [h.arr _ (by omega) (by omega), hoff, getD_tab _ (by omega)]
  have hl3' : (ρ.arr (a + 3)).length = n + 1 := by
    rw [h.arr _ (by omega) (by omega), hoff, length_tab]
  have hl3'' : nn + j < (ρ.arr (d + 3)).length := by rw [h.arr _ (by omega) (by omega)]; omega
  have hdg : off H (x + 1) - off H x = deg H x := by rw [off_succ]; omega
  have hle : off H (x + 1) ≤ H.length := off_le_length hH (by omega)
  have h6 : ρ.var (v + 6) = nn := h.vnn.trans hnn
  have hsj : ((W.take j).map (deg H)).sum + deg H x ≤ D := by
    rw [← sum_take_succ (deg H) hjW, ← hDs]
    have := congrArg (fun L => (L.map (deg H)).sum) (List.take_append_drop (j + 1) W)
    simp only [List.map_append, List.sum_append] at this
    omega
  have hPj := length_pairsUpTo_row (code := code) (H := H) hjW.le
  have e52 : t ≠ v + 52 := by omega
  have e53 : t ≠ v + 53 := by omega
  have e54 : t ≠ v + 54 := by omega
  have e55 : t ≠ v + 55 := by omega
  have e56 : t ≠ v + 56 := by omega
  have e57 : t ≠ v + 57 := by omega
  have e58 : t ≠ v + 58 := by omega
  have e59 : t ≠ v + 59 := by omega
  wp_simp [scanRound, hjv, h6, hx3, ho0, ho1, hl3', hl3'', hdg, hone, e52, e53, e54, e55, e56,
    e57, e58, e59]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  set ρ₆ := ((((((ρ.setVar (v + 56) (nn + j)).setVar (v + 57) x).setVar (v + 58)
    (off H x)).setVar (v + 59) (x + 1)).setVar (v + 60) (off H (x + 1))).setVar (v + 61)
    (deg H x)) with hρ₆
  have h₆ : ScanAt v d D σ (pairsUpTo code (row H) W j) ρ₆ :=
    (((((h.setVar (by omega) (by omega) _).setVar (by omega) (by omega) _).setVar (by omega)
      (by omega) _).setVar (by omega) (by omega) _).setVar (by omega) (by omega) _).setVar
      (by omega) (by omega) _
  refine forLoop_wp_const (deg H x) (fun r ρ' => ScanAt v d D σ
      (pairsUpTo code (row H) W j ++ pairsOf code j ((row H x).take r)) ρ' ∧
      ρ'.var (v + 54) = j ∧ ρ'.var (v + 58) = off H x) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [scanEntry, Stmt.Assigns]) (by simp [scanEntry, Stmt.Assigns])
    (by simp [scanEntry, Stmt.Assigns]; omega)
    (by simp [hρ₆]) (by simp [hρ₆, hone, e52, e53, e54, e55, e56, e57])
    (by have := hle; omega)
    (fun k ρ' y ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2], by simp [h3]⟩)
    (fun k ρ' y ⟨h1, h2, h3⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2], by simp [h3]⟩)
    ⟨by simpa [pairsOf_nil] using h₆, by simp [hρ₆, hjv], by simp [hρ₆]⟩
    (fun r ρ' hr ⟨h1, h2, h3⟩ hrv _ hone' => ?_) (fun c ρ' hc ⟨h1, _, _⟩ _ _ _ _ => ?_)
  · have hrl : r < (row H x).length := hr
    have hPr : (pairsUpTo code (row H) W j ++ pairsOf code j ((row H x).take r)).length < D := by
      have := length_pairsOf_le code j ((row H x).take r)
      rw [List.length_append]
      simp only [List.length_take] at this
      have : min r (row H x).length = r := by omega
      omega
    refine (scanEntry_wp ht hda hx hr hrow hl2 hH hRn hcode hcN hPr hDH (by omega) h1 h2 h3 hrv
      hone').mono fun c ρ'' ⟨hc, h1', h2', h3'⟩ => ⟨hc, ?_, h2', h3'⟩
    rwa [take_succ_getD' hrl, pairsOf_append, ← List.append_assoc]
  · refine ⟨by omega, ?_⟩
    have e := pairsUpTo_succ code (row H) W j
    rw [← hx_def] at e
    rwa [show (row H x).take (deg H x) = row H x from List.take_of_length_le le_rfl, ← e] at h1

theorem scanPass_core {t a v d n nn D N M : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ}
    {code : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hWl : W.length = M) (hM : σ.var (v + 43) = M)
    (h1 : σ.var (t + 4) = 1)
    (hnn : σ.var (v + 6) = nn) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hoff : σ.arr (a + 3) = tab (n + 1) (off H))
    (hrow : ∀ x < n, ∀ r < deg H x, (σ.arr (a + 2))[off H x + r]? = (row H x)[r]?)
    (hl2 : (σ.arr (a + 2)).length = H.length) (hH : ∀ p ∈ H, p.1 < n)
    (hRn : ∀ x < n, ∀ y ∈ row H x, y < n) (hcode : σ.arr (d + 4) = tab n code)
    (hcN : ∀ y, code y ≤ N) (hDs : (W.map (deg H)).sum = D) (hDH : D ≤ H.length)
    (hw : nn + n + H.length + N + 2 < 2 ^ w)
    (h26 : σ.arr (d + 26) = tab D fun _ => 0) (h27 : σ.arr (d + 27) = tab D fun _ => 0) :
    WP w (scanPass t a v d) (fun c τ => c ≤ 11 * D + 12 * M + 4 ∧
      ScanAt v d D σ (pairsUpTo code (row H) W M) τ) σ := by
  rw [scanPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  have h0 : ScanAt v d D σ (pairsUpTo code (row H) W 0) (σ.setVar (v + 68) 0) :=
    ⟨fun B _ _ => rfl, by simp, by simp [pairsUpTo_zero, h26], by simp [pairsUpTo_zero, h27],
      by simp [pairsUpTo_zero]⟩
  have hsum : ∑ k ∈ Finset.range M, (11 * deg H (W.getD k 0) + 9 + 3) = 11 * D + 12 * M := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      finset_sum_getD_take (deg H) (le_of_eq hWl.symm), List.take_of_length_le (by omega), hDs]
    simp
    ring
  refine forLoop_wp M (fun j ρ => ScanAt v d D σ (pairsUpTo code (row H) W j) ρ)
    (fun j => 11 * deg H (W.getD j 0) + 9)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [scanRound, scanEntry, forLoop, Stmt.Assigns])
    (by simp [scanRound, scanEntry, forLoop, Stmt.Assigns])
    (by simp [scanRound, scanEntry, forLoop, Stmt.Assigns]; omega)
    (by simp [hM]) (by simp [show t ≠ v + 64 by omega, h1]) (by omega)
    (fun k ρ x h => h.setVar (by omega) (by omega) x)
    (fun k ρ x h => h.setVar (by omega) (by omega) x) h0
    (fun j ρ hj h hjv _ hone => scanRound_wp ht hda hWl hj hnn hW hl3 hMn hWn hoff hrow hl2 hH hRn
      hcode hcN hDs hDH hw h hjv hone)
    (fun c ρ hc h _ _ _ _ => ⟨by omega, h⟩)

/-- **The scan of the rows of the batch.** With the `M` vertices of the batch `W` after the
`nn` names (array `d + 3`), the incidence lists `H` (offsets `a + 3`, rows `a + 2`), the codes
`code ≤ N` (array `d + 4`) and two arrays `d + 26`, `d + 27` of `D = ∑_{x ∈ W} deg H x` zeros,
the pairs `pairsUpTo code (row H) W M` are stored in `d + 26`, `d + 27` and their number in the
variable `v + 68`, in at most `11 D + 12 M + 4` operations; only the variables
`v + 54, …, v + 68` and the arrays `d + 26`, `d + 27` change. -/
theorem scanPass_wp {t a v d n nn D N M : ℕ} {H : List (ℕ × ℕ)} {W : List ℕ}
    {code : ℕ → ℕ} {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hWl : W.length = M) (hM : σ.var (v + 43) = M)
    (h1 : σ.var (t + 4) = 1)
    (hnn : σ.var (v + 6) = nn) (hW : ∀ j < M, (σ.arr (d + 3))[nn + j]?.getD 0 = W.getD j 0)
    (hl3 : nn + M ≤ (σ.arr (d + 3)).length) (hMn : nn + M ≤ n) (hWn : ∀ x ∈ W, x < n)
    (hoff : σ.arr (a + 3) = tab (n + 1) (off H))
    (hrow : ∀ x < n, ∀ r < deg H x, (σ.arr (a + 2))[off H x + r]? = (row H x)[r]?)
    (hl2 : (σ.arr (a + 2)).length = H.length) (hH : ∀ p ∈ H, p.1 < n)
    (hRn : ∀ x < n, ∀ y ∈ row H x, y < n) (hcode : σ.arr (d + 4) = tab n code)
    (hcN : ∀ y, code y ≤ N) (hDs : (W.map (deg H)).sum = D) (hDH : D ≤ H.length)
    (hw : nn + n + H.length + N + 2 < 2 ^ w)
    (h26 : σ.arr (d + 26) = tab D fun _ => 0) (h27 : σ.arr (d + 27) = tab D fun _ => 0) :
    WP w (scanPass t a v d) (fun c τ => c ≤ 11 * D + 12 * M + 4 ∧
      ScanAt v d D σ (pairsUpTo code (row H) W M) τ ∧
      Keeps (win v 54 69) (fun B => B = d + 26 ∨ B = d + 27) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((scanPass_core ht hda hWl hM h1 hnn hW hl3 hMn hWn hoff hrow hl2 hH hRn hcode hcN hDs hDH
    hw h26 h27).frame').used_frame
    fun B _ => by simp [scanPass, forLoop, scanRound, scanEntry, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [scanPass, forLoop, scanRound, scanEntry, Stmt.Assigns, or_false,
          false_or] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [scanPass, forLoop, scanRound, scanEntry, Stmt.Writes, false_or,
          or_false] at h
        omega)
      (by simp [scanPass, forLoop, scanRound, scanEntry, Stmt.Reads])
      (by simp [scanPass, forLoop, scanRound, scanEntry, Stmt.Prints])
      (by simp [scanPass, forLoop, scanRound, scanEntry, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Dense.PropStep
