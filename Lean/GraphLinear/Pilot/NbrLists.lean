import GraphLinear.Pilot.Contracts
import GraphLinear.Routines.Frames
import GraphLinear.Routines.SortWithin

/-!
# The sorted lists of neighbour colours

`nbrLists t a s F` writes into the array `F` the concatenation of the sorted lists of the
colours of the neighbours of the vertices `0, …, n - 1`, from the incidence lists at the array
base `a` and a colouring in the array `s`. It allocates the colour array `COL` (`a + 21`) of
`2 m` cells, fills it with `COL[e] = s[N[e]]` for the entries `N` (`a + 2`) of the incidence
lists (`colPass`), so that `COL` is the concatenation of the colour lists of the rows, sorts
every row with `Routines.sortWithinBody` (offsets `a + 3`, arrays `a + 22, …, a + 29`,
variables `t + 60, …, t + 71`) and releases `COL`.

The entries of the incidence lists are the concatenation of the rows
(`eq_flatten_of_placed`), the offsets of the incidence lists are those of the colour lists of
the rows (`offs_colRows`), and the row of a vertex lists each of its neighbours once, so its
sorted colour list is the sorted multiset of the neighbour colours (`msetSort_colRow`). The
routine costs at most `124 m + 26 n + 46 ≤ 300 (n + m + 1)` operations (`nbrLists_wp`,
`nbrLists_spec`).
-/

namespace GraphLinear.Pilot

open Machine Input Structured Structured.Incidence Refine Routines

variable {w : ℕ}

/-! ### The functional part -/

/-- The colour of `u` read from the array `List.ofFn c` of a colouring (`0` outside the
vertices). -/
def colAt {n : ℕ} (c : Fin n → ℕ) (u : ℕ) : ℕ := (List.ofFn c)[u]?.getD 0

theorem colAt_of_lt {n : ℕ} (c : Fin n → ℕ) {u : ℕ} (hu : u < n) : colAt c u = c ⟨u, hu⟩ := by
  simp [colAt, hu]

/-- The colour lists of the rows of the incidences `hs` of the vertices `0, …, n - 1`. -/
def colRows (hs : List (ℕ × ℕ)) (n : ℕ) (col : ℕ → ℕ) : List (List ℕ) :=
  ((List.range n).map (row hs)).map (List.map col)

@[simp] theorem length_colRows (hs : List (ℕ × ℕ)) (n : ℕ) (col : ℕ → ℕ) :
    (colRows hs n col).length = n := by
  simp [colRows]

theorem flatten_colRows (hs : List (ℕ × ℕ)) (n : ℕ) (col : ℕ → ℕ) :
    (colRows hs n col).flatten = ((List.range n).map (row hs)).flatten.map col := by
  rw [colRows, List.map_flatten]

/-- The offsets of the colour lists of the rows are the offsets of the rows. -/
theorem offs_colRows (hs : List (ℕ × ℕ)) (n : ℕ) (col : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    offs (colRows hs n col) i = off hs i := by
  induction i with
  | zero => simp [offs, off]
  | succ i ih =>
    rw [offs_succ (by simp; omega), ih (by omega), off_succ]
    congr 1
    simp [len, colRows, Incidence.deg, List.getD_eq_getElem?_getD, show i < n by omega]

/-- After the filling pass, the entries of the incidence lists are the concatenation of the
rows. -/
theorem eq_flatten_of_placed {a n : ℕ} {H : List (ℕ × ℕ)} {σ : HState} (h : Placed a n H H σ)
    (hH : ∀ p ∈ H, p.1 < n) : σ.arr (a + 2) = ((List.range n).map (row H)).flatten := by
  have key : ∀ v ≤ n,
      (σ.arr (a + 2)).take (off H v) = ((List.range v).map (row H)).flatten := by
    intro v hv
    induction v with
    | zero => simp [off]
    | succ v ih =>
      rw [off_succ, List.take_add, ih (by omega), h.row_eq (by omega), List.range_succ,
        List.map_append, List.flatten_append]
      simp
  have := key n le_rfl
  rwa [off_eq_length hH, ← h.2.1, List.take_of_length_le le_rfl] at this

/-- The sorted colour list of the row of `v` is the sorted multiset of the neighbour colours
of `v`. -/
theorem msetSort_colRow {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (c : Fin n → ℕ) (v : Fin n) :
    Lists.msetSort ((row (half (vals es)) v).map (colAt c)) =
      (nbrColours X c v).sort (· ≤ ·) := by
  have hrows := isNeighbourRows_rowsOf hes v
  have hmap : (row (half (vals es)) v).map (colAt c) = (rowsOf es v).map c := by
    rw [← map_val_rowsOf, List.map_map]
    exact List.map_congr_left fun u _ => colAt_of_lt c u.2
  have hval : ((rowsOf es v : List (Fin n)) : Multiset (Fin n)) = (nbrs X v).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 hrows.1) (nbrs X v).nodup).2 fun u => by
      rw [Multiset.mem_coe, Finset.mem_val, mem_nbrs, hrows.2]
  rw [hmap, Lists.msetSort, ← Multiset.map_coe, hval, nbrColours]

/-- The sorted colour lists of the rows are the sorted lists of neighbour colours. -/
theorem map_msetSort_colRows {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList X es) (c : Fin n → ℕ) :
    (colRows (half (vals es)) n (colAt c)).map Lists.msetSort =
      List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [colRows, List.map_map, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Function.comp_apply]
  exact msetSort_colRow hes c ⟨i, by simpa using h₂⟩

/-- The entries of the rows of an edge list are vertices. -/
theorem lt_of_mem_rows {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {u : ℕ} (hu : u ∈ ((List.range n).map (row (half (vals es)))).flatten) : u < n := by
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hu
  obtain ⟨_, ⟨v, hv, rfl⟩, hu⟩ := hu
  obtain ⟨h, -⟩ := (mem_row_half_iff_adj hes ⟨v, hv⟩ u).1 hu
  exact h

/-- The colours of the colour lists of the rows are below `n`. -/
theorem lt_of_mem_colRows {n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {c : Fin n → ℕ}
    (hes : IsEdgeList X es) (hc : ∀ v, c v < n) :
    ∀ l ∈ colRows (half (vals es)) n (colAt c), ∀ x ∈ l, x < n := by
  intro l hl x hx
  simp only [colRows, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hl
  obtain ⟨v, hv, rfl⟩ := hl
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h, -⟩ := (mem_row_half_iff_adj hes ⟨v, hv⟩ u).1 hu
  rw [colAt_of_lt c h]
  exact hc _

/-! ### The colour pass -/

/-- One round of the colour pass: `COL[e] := s[N[e]]` for the position `e` in `t + 72`. -/
def colRound (t a s : ℕ) : Stmt :=
  .seq (.load (t + 75) (a + 2) (t + 72)) <| .seq (.load (t + 76) s (t + 75))
    (.store (a + 21) (t + 72) (t + 76))

/-- The colour pass: `COL[e] := s[N[e]]` for every position `e < 2 m` of the entries. -/
def colPass (t a s : ℕ) : Stmt := forLoop (t + 72) (t + 1) (t + 73) (t + 4) (colRound t a s)

/-- The colour pass writes `COL[e] = s[N[e]]` for the `L` entries `N` in at most `6 L + 3`
operations. -/
theorem colPass_core {t a s L : ℕ} {N : List ℕ} {σ : HState} (hs : s ≠ a + 21)
    (hNL : N.length = L) (hNs : ∀ u ∈ N, u < (σ.arr s).length) (hw : L + 1 < 2 ^ w)
    (hL : σ.var (t + 1) = L) (h1 : σ.var (t + 4) = 1) (hN : σ.arr (a + 2) = N)
    (hC : (σ.arr (a + 21)).length = L) :
    WP w (colPass t a s) (fun c τ => c ≤ 6 * L + 3 ∧
      τ.arr (a + 21) = N.map fun u => (σ.arr s)[u]?.getD 0) σ := by
  set S := σ.arr s with hS
  set C₀ : ℕ → ℕ := fun e => (σ.arr (a + 21))[e]?.getD 0 with hC₀
  refine forLoop_wp_const L (fun k ρ => ρ.arr (a + 2) = N ∧ ρ.arr s = S ∧
      ρ.arr (a + 21) = tab L (fun e => if e < k then S[N[e]?.getD 0]?.getD 0 else C₀ e)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [colRound, Stmt.Assigns]) (by simp [colRound, Stmt.Assigns])
    (by simp [colRound, Stmt.Assigns]) hL h1 hw (fun k ρ v h => by simpa using h)
    (fun k ρ v h => by simpa using h) ⟨hN, rfl, ?_⟩ (fun k ρ hk ⟨hN', hS', hC'⟩ hi _ _ => ?_)
    (fun c ρ hc ⟨_, _, hC'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact eq_tab hC
  · have hk' : k < N.length := by omega
    have hu : N[k]?.getD 0 < S.length := hNs _ (by
      rw [List.getElem?_eq_getElem hk', Option.getD_some]; exact List.getElem_mem _)
    wp_simp [colRound, hi, hN', hS', hC', hs, length_tab, set_tab]
    refine ⟨hk', hu, hk, le_rfl, tab_congr fun e _ => ?_⟩
    rw [Function.update_apply]
    by_cases h₁ : e = k
    · subst h₁; simp
    · simp only [h₁, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · rw [hC']
    refine List.ext_getElem (by simp [hNL]) fun i h₁ h₂ => ?_
    simp only [length_tab] at h₁
    simp [tab, h₁, List.getElem?_eq_getElem (show i < N.length by omega)]

/-- The colour pass with its frame: it changes only the variables `t + 72, …, t + 76` and the
array `COL` (`a + 21`). -/
theorem colPass_wp {t a s L : ℕ} {N : List ℕ} {σ : HState} (hs : s ≠ a + 21)
    (hNL : N.length = L) (hNs : ∀ u ∈ N, u < (σ.arr s).length) (hw : L + 1 < 2 ^ w)
    (hL : σ.var (t + 1) = L) (h1 : σ.var (t + 4) = 1) (hN : σ.arr (a + 2) = N)
    (hC : (σ.arr (a + 21)).length = L) :
    WP w (colPass t a s) (fun c τ => c ≤ 6 * L + 3 ∧
      τ.arr (a + 21) = (N.map fun u => (σ.arr s)[u]?.getD 0) ∧
      Keeps (win t 72 77) (· = a + 21) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((colPass_core hs hNL hNs hw hL h1 hN hC).frame').used_frame
    fun B _ => by simp [colPass, forLoop, colRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hC'⟩, hf⟩, hu⟩ => ⟨hc, hC', hf.keeps (fun x h => by
        simp only [colPass, forLoop, colRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [colPass, forLoop, colRound, Stmt.Writes, false_or, or_false] at h; exact h)
      (by simp [colPass, forLoop, colRound, Stmt.Reads])
      (by simp [colPass, forLoop, colRound, Stmt.Prints])
      (by simp [colPass, forLoop, colRound, Stmt.Moves]), hf.live, hu⟩

/-! ### The routine -/

/-- **The sorted lists of neighbour colours** (variables `t + 60, …, t + 89`, scratch arrays
`a + 21, …, a + 34`): the colour array `a + 21` of `2 m` cells receives the colours of the
entries of the incidence lists (`colPass`), and every row is sorted into `F`
(`Routines.sortWithinBody` with the offsets `a + 3`). -/
def nbrLists (t a s F : ℕ) : Stmt :=
  .scope (a + 21) (t + 1) <| .seq (colPass t a s) <|
    sortWithinBody (t + 60) t (t + 1) t (a + 3) (a + 21) (a + 22) F

/-- **The contract of the sorted lists of neighbour colours**, in at most
`124 m + 26 n + 46` operations. -/
theorem nbrLists_wp (w t a s F n : ℕ) (X : Graph n) (es : List (Fin n × Fin n))
    (c : Fin n → ℕ) (σ : HState) :
    IsEdgeList X es → (∀ v, c v < n) → HasRows t a n (vals es) σ → σ.arr s = List.ofFn c →
    (σ.arr F).length = 2 * es.length → F ≠ s → (∀ i, 1 ≤ i → i ≤ 3 → F ≠ a + i) →
    (∀ i, 21 ≤ i → i < 35 → F ≠ a + i ∧ s ≠ a + i ∧ a + i ∉ σ.live) →
    σ.used + 128 * (n + es.length + 1) < 2 ^ w → 4096 * (n + es.length + 1) < 2 ^ w →
    WP w (nbrLists t a s F) (fun k τ => k ≤ 300 * (n + es.length + 1) ∧
      τ.arr F = (List.ofFn fun v => (nbrColours X c v).sort (· ≤ ·)).flatten ∧
      τ.inp = σ.inp ∧
      Ext (win t 60 90) (fun B => B = F ∨ a + 21 ≤ B ∧ B < a + 35) [] 0 σ τ) σ := by
  intro hes hc hR hs hF _ _ hwin hcap hw
  set H := half (vals es) with hH
  set rows := (List.range n).map (row H) with hrows
  set ls := colRows H n (colAt c) with hls
  have hHn : ∀ p ∈ H, p.1 < n := fst_mem_half fun e he => by
    simp only [vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have hN : σ.arr (a + 2) = rows.flatten := eq_flatten_of_placed hR.placed hHn
  have hNL : rows.flatten.length = 2 * es.length := by
    rw [← hN, hR.placed.2.1, length_half, vals, List.length_map]
  have hlsL : ls.flatten.length = 2 * es.length := by
    rw [hls, flatten_colRows, List.length_map, hNL]
  have hlsn : ls.length = n := length_colRows _ _ _
  have hw21 := hwin 21 le_rfl (by norm_num)
  have hm2 : σ.var (t + 1) = 2 * es.length := by rw [hR.var_m2, vals, List.length_map]
  rw [nbrLists, wp_scope]
  refine ⟨hw21.2.2, by rw [hm2]; omega, ?_⟩
  rw [wp_seq]
  set σ₁ := σ.alloc (a + 21) (σ.var (t + 1)) with hσ₁
  have hs₁ : σ₁.arr s = List.ofFn c := by simp [hσ₁, hw21.2.1, hs]
  have hU₀ : σ₁.used = σ.used + 2 * es.length := by
    rw [hσ₁, HState.used_alloc _ hw21.2.2, hm2]
  refine (colPass_wp (σ := σ₁) (N := rows.flatten) (L := 2 * es.length) hw21.2.1 hNL
    (fun u hu => by rw [hs₁, List.length_ofFn]; exact lt_of_mem_rows hes hu) (by omega)
    (by simp [hσ₁, hm2]) (by simp [hσ₁, hR.var_one]) (by simp [hσ₁, hN])
    (by simp [hσ₁, hm2])).mono fun c₁ τ₁ ⟨hc₁, hC₁, K₁, hL₁, hU₁⟩ => ?_
  have hτ₁v : ∀ x, ¬ win t 72 77 x → τ₁.var x = σ.var x := fun x hx => by
    rw [K₁.var x hx]; simp [hσ₁]
  have hτ₁a : ∀ B, B ≠ a + 21 → τ₁.arr B = σ.arr B := fun B hB => by
    rw [K₁.arr B hB]; simp [hσ₁, hB]
  have hC₁' : τ₁.arr (a + 21) = ls.flatten := by
    rw [hC₁, hs₁, hls, flatten_colRows]
    rfl
  have hFlt : F < a + 22 ∨ a + 29 < F := by
    by_contra h
    exact (hwin (F - a) (by omega) (by omega)).1 (by omega)
  have hlive : ∀ B, a + 22 ≤ B → B ≤ a + 22 + 7 → B ∉ τ₁.live := fun B h₁ h₂ => by
    have := (hwin (B - a) (by omega) (by omega)).2.2
    rw [show a + (B - a) = B by omega] at this
    rw [hL₁, hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, this⟩
  refine (sortWithinBody_wp (t := t + 60) (nv := t) (lv := t + 1) (mv := t) (OFF := a + 3)
    (E := a + 21) (a := a + 22) (OUTE := F) (M := n) (ls := ls) (σ := τ₁)
    (lt_of_mem_colRows hes hc) (by omega) (by omega) (by omega) (by omega) (by omega) hFlt
    hw21.1 hlive (by rw [hU₁, hU₀, hlsn, hlsL]; omega)
    (by rw [hτ₁v t (by simp [win]), hR.var_n, hlsn])
    (by rw [hτ₁v (t + 1) (by simp [win]), hm2, hlsL])
    (by rw [hτ₁v t (by simp [win]), hR.var_n])
    (by
      rw [hτ₁a _ (by omega), hR.offs, hlsn]
      exact tab_congr fun i hi => (offs_colRows _ _ _ (by omega)).symm)
    hC₁' (by rw [hτ₁a F hw21.1, hF, hlsL])).mono fun c₂ τ₂ ⟨hc₂, hF₂, K₂, hL₂, hU₂⟩ => ?_
  have K : Keeps (win t 60 90) (fun B => B = F ∨ a + 21 ≤ B ∧ B < a + 35) σ
      (τ₂.free (a + 21)) :=
    ((((Keeps.refl σ).alloc (Or.inr ⟨le_rfl, by omega⟩) _).trans
      (K₁.mono (fun x h => by simp only [win] at h ⊢; omega) fun B h => Or.inr (by omega))).trans
      (K₂.mono (fun x h => by simp only [win]; omega)
        fun B h => h.elim Or.inl fun h => Or.inr (by omega))).free (Or.inr ⟨le_rfl, by omega⟩)
  have hA₂ : τ₂.arr (a + 21) = ls.flatten := by
    rw [K₂.arr _ (by omega), hC₁']
  have hL₂' : τ₂.live = (a + 21) :: σ.live := by rw [hL₂, hL₁, hσ₁, HState.alloc_live]
  have hfree := HState.used_free τ₂ hL₂' hw21.2.2
  rw [hA₂, hlsL, hU₂, hU₁, hU₀] at hfree
  refine ⟨?_, ?_, ?_, K.ext (by simp [hL₂']) (by omega)⟩
  · rw [hm2, hc₂, hlsL, hlsn]
    omega
  · simp only [HState.free_arr, hw21.1, ↓reduceIte]
    rw [hF₂, hls, map_msetSort_colRows hes c]
  · exact K.inp

/-- The routine `nbrLists` meets its contract. -/
theorem nbrLists_spec : NbrListsSpec nbrLists := nbrLists_wp

end GraphLinear.Pilot
