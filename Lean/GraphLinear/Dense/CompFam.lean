import GraphLinear.Dense.CompLists
import GraphLinear.Pilot.Code
import GraphLinear.Routines.Keeps

/-!
# The positions of the names and the remaining vertices on the word RAM

The first two loops of the global colours of the residual completion, in the block of the
dense branch (variables `v + 20, …, v + 29`):

* `posFill`: `POS[N[i]] := i` for the `nn` names `N` (the array `d + 3`, `nn` in `v + 6`) into
  the array `d + 20` (`posFill_wp`, at most `5 nn + 3` operations);
* `kBuild`: the vertices of nonzero mark (the array `d + 4`), in increasing order, pushed onto
  the array `d + 21`, and their number into `v + 25` (`kBuild_wp`, at most `7 n + 4`).

`RowsAt a n R` describes the incidence rows `R` stored at the array base `a`, with the offsets
`ofsR R`; the rows of an edge list are such rows (`rowsAt_of_hasRows`).
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines Pilot

variable {w : ℕ}

/-- An allocation leaves the other arrays. -/
theorem alloc_arr_ne {σ : HState} {A B : ℕ} (h : B ≠ A) (e : ℕ) :
    (σ.alloc A e).arr B = σ.arr B := by
  simp [h]

/-- Freeing an array leaves the other arrays. -/
theorem free_arr_ne {σ : HState} {A B : ℕ} (h : B ≠ A) : (σ.free A).arr B = σ.arr B := by
  simp [h]

/-! ### Stored rows -/

/-- The offset of the row of `x` in the concatenation of the rows. -/
def ofsR (R : ℕ → List ℕ) (x : ℕ) : ℕ := ∑ u ∈ range x, (R u).length

theorem ofsR_succ (R : ℕ → List ℕ) (x : ℕ) : ofsR R (x + 1) = ofsR R x + (R x).length :=
  sum_range_succ _ _

theorem ofsR_mono (R : ℕ → List ℕ) {x y : ℕ} (h : x ≤ y) : ofsR R x ≤ ofsR R y :=
  sum_le_sum_of_subset (range_mono h)

/-- The rows `R` of the vertices `0, …, n - 1` stored at the array base `a`: the offsets in
`a + 3`, the concatenation of the rows in `a + 2`; the rows have distinct entries below `n`. -/
structure RowsAt (a n : ℕ) (R : ℕ → List ℕ) (ρ : HState) : Prop where
  offs : ρ.arr (a + 3) = tab (n + 1) (ofsR R)
  rows : ∀ x < n, ∀ j < (R x).length, (ρ.arr (a + 2))[ofsR R x + j]? = (R x)[j]?
  lt : ∀ x < n, ∀ z ∈ R x, z < n
  nodup : ∀ x < n, (R x).Nodup

theorem RowsAt.of_eq {a n : ℕ} {R : ℕ → List ℕ} {ρ ρ' : HState} (h : RowsAt a n R ρ)
    (h2 : ρ'.arr (a + 2) = ρ.arr (a + 2)) (h3 : ρ'.arr (a + 3) = ρ.arr (a + 3)) :
    RowsAt a n R ρ' :=
  ⟨h3 ▸ h.offs, h2 ▸ h.rows, h.lt, h.nodup⟩

/-- The rows of an edge list of `X`, as left by the incidence routine, are stored rows. -/
theorem rowsAt_of_hasRows {t a n : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {ρ : HState}
    (hes : IsEdgeList X es) (h : HasRows t a n (Incidence.vals es) ρ) :
    RowsAt a n (rowsN es) ρ where
  offs := h.offs
  rows x hx j hj := h.placed.2.2 x hx j hj
  lt x hx z hz := ((Incidence.mem_row_half_iff_adj hes ⟨x, hx⟩ z).1 hz).1
  nodup x hx := by
    have h' := (Incidence.isNeighbourRows_rowsOf hes ⟨x, hx⟩).1
    rw [rowsN, show x = (⟨x, hx⟩ : Fin n).val from rfl, ← Incidence.map_val_rowsOf]
    exact h'.map Fin.val_injective

/-- An entry of a stored row. -/
theorem RowsAt.entry {a n : ℕ} {R : ℕ → List ℕ} {ρ : HState} (h : RowsAt a n R ρ) {x j : ℕ}
    (hx : x < n) (hj : j < (R x).length) :
    ofsR R x + j < (ρ.arr (a + 2)).length ∧
      (ρ.arr (a + 2))[ofsR R x + j]?.getD 0 = (R x)[j] := by
  have e := h.rows x hx j hj
  rw [List.getElem?_eq_getElem hj] at e
  refine ⟨?_, by rw [e]; rfl⟩
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at e
  exact absurd e (by simp)

/-- The offsets of two consecutive rows. -/
theorem RowsAt.offs_get {a n : ℕ} {R : ℕ → List ℕ} {ρ : HState} (h : RowsAt a n R ρ) {x : ℕ}
    (hx : x < n) :
    x < (ρ.arr (a + 3)).length ∧ x + 1 < (ρ.arr (a + 3)).length ∧
      (ρ.arr (a + 3))[x]?.getD 0 = ofsR R x ∧
      (ρ.arr (a + 3))[x + 1]?.getD 0 = ofsR R x + (R x).length := by
  rw [h.offs, length_tab, getD_tab _ (by omega), getD_tab _ (by omega), ofsR_succ]
  exact ⟨by omega, by omega, rfl, rfl⟩

theorem length_le_ofsR (R : ℕ → List ℕ) {x n : ℕ} (hx : x < n) :
    ofsR R x + (R x).length ≤ ofsR R n := by
  have := ofsR_mono R (show x + 1 ≤ n by omega)
  rwa [ofsR_succ] at this

/-- The rows of the vertices of a list of distinct vertices hold at most `ofsR R n` entries. -/
theorem sum_length_le {R : ℕ → List ℕ} {n : ℕ} {L : List ℕ} (hL : L.Nodup)
    (hlt : ∀ x ∈ L, x < n) : (L.map fun x => (R x).length).sum ≤ ofsR R n := by
  rw [← List.sum_toFinset _ hL, ofsR]
  exact sum_le_sum_of_subset fun x hx => mem_range.2 (hlt x (List.mem_toFinset.1 hx))

/-- The rows of an edge list hold `2 m` entries. -/
theorem ofsR_rowsN {n : ℕ} {es : List (Fin n × Fin n)} : ofsR (rowsN es) n = 2 * es.length := by
  have hv : ∀ e ∈ Incidence.vals es, e.1 < n ∧ e.2 < n := by
    intro e he
    simp only [Incidence.vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact ⟨f.1.2, f.2.2⟩
  have := Incidence.off_eq_length (Incidence.fst_mem_half hv)
  rw [Incidence.length_half] at this
  simpa [ofsR, Incidence.off, Incidence.deg, Incidence.vals, rowsN] using this

/-- A sum over the indices of a list is the sum over the list. -/
theorem sum_range_getD (f : ℕ → ℕ) : ∀ K : List ℕ,
    ∑ k ∈ range K.length, f (K.getD k 0) = (K.map f).sum
  | [] => by simp
  | x :: K => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD f K]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    omega

/-! ### The positions of the names -/

/-- `POS[N[i]] := i` for the `nn` names `N` in the array `d + 3` (`nn` in the variable `v + 6`),
into the array `d + 20`; the constant `1` is in the variable `v + 21`. -/
def posFill (v d : ℕ) : Stmt :=
  forLoop (v + 23) (v + 6) (v + 24) (v + 21)
    (.seq (.load (v + 25) (d + 3) (v + 23)) (.store (d + 20) (v + 25) (v + 23)))

theorem posFill_wp {v d n : ℕ} {N : List ℕ} {σ : HState}
    (hN : N.Nodup) (hlt : ∀ y ∈ N, y < n) (hnn : σ.var (v + 6) = N.length)
    (h1 : σ.var (v + 21) = 1) (h3 : (σ.arr (d + 3)).take N.length = N)
    (hP : σ.arr (d + 20) = tab n fun _ => 0) (hw : N.length + 1 < 2 ^ w) :
    WP w (posFill v d) (fun c τ => c ≤ 5 * N.length + 3 ∧
      τ.arr (d + 20) = tab n (posTab N N.length) ∧
      Keeps (win v 23 26) (· = d + 20) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hlen3 : N.length ≤ (σ.arr (d + 3)).length := by
    have := congrArg List.length h3
    rw [List.length_take] at this
    omega
  have hget : ∀ k (hk : k < N.length), (σ.arr (d + 3))[k]?.getD 0 = N[k] := fun k hk => by
    have : (σ.arr (d + 3))[k]? = N[k]? := by rw [← h3, List.getElem?_take_of_lt hk]
    rw [this, List.getElem?_eq_getElem hk]
    rfl
  refine (((?_ : WP w (posFill v d) (fun c τ => c ≤ 5 * N.length + 3 ∧
      τ.arr (d + 20) = tab n (posTab N N.length)) σ).frame').used_frame fun B _ => by
      simp [posFill, forLoop, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hτ⟩, hf⟩, hu⟩ =>
    ⟨hc, hτ, hf.keeps (fun x h => by
        simp only [posFill, forLoop, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by simpa [posFill, forLoop, Stmt.Writes] using h)
      (by simp [posFill, forLoop, Stmt.Reads]) (by simp [posFill, forLoop, Stmt.Prints])
      (by simp [posFill, forLoop, Stmt.Moves]), hf.live, hu⟩
  have h20 : d + 3 ≠ d + 20 := by omega
  refine forLoop_wp_const N.length (fun k ρ => ρ.arr (d + 3) = σ.arr (d + 3) ∧
      ρ.arr (d + 20) = tab n (posTab N k)) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hnn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, by rw [hP]; exact tab_congr fun i _ => (posTab_zero N i).symm⟩
    (fun k ρ hk ⟨h3', hP'⟩ hi _ _ => ?_) (fun c ρ hc ⟨_, hP'⟩ _ _ _ _ => ⟨by omega, hP'⟩)
  have hNk : N[k] < n := hlt _ (List.getElem_mem hk)
  wp_simp [hi, h3', hP', hget k hk, h20, length_tab]
  refine ⟨by omega, hNk, le_rfl, ?_⟩
  rw [set_tab]
  exact tab_congr fun i _ => (posTab_succ hN hk i).symm

/-! ### The remaining vertices -/

/-- Push the vertices of nonzero mark (the array `d + 4` of `n` cells, `n` in the variable
`v + 22`) onto the array `d + 21`, in increasing order, and count them in the variable `v + 26`;
the constant `1` is in the variable `v + 21`. -/
def kBuild (v d : ℕ) : Stmt :=
  .seq (.const (v + 26) 0) <| forLoop (v + 23) (v + 22) (v + 24) (v + 21)
    (.seq (.load (v + 25) (d + 4) (v + 23))
      (.ite (v + 25) (.seq (.push (d + 21) (v + 23)) (.alu .add (v + 26) (v + 26) (v + 21)))
        .skip))

/-- The vertices below `k` of nonzero mark. -/
def marked (mk : ℕ → ℕ) (k : ℕ) : List ℕ := (List.range k).filter fun x => mk x ≠ 0

theorem marked_succ (mk : ℕ → ℕ) (k : ℕ) :
    marked mk (k + 1) = marked mk k ++ if mk k ≠ 0 then [k] else [] := by
  simp only [marked, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

theorem length_marked_le (mk : ℕ → ℕ) (k : ℕ) : (marked mk k).length ≤ k := by
  simpa [marked] using List.length_filter_le _ (List.range k)

theorem kBuild_wp {v d n : ℕ} {L : List ℕ} {σ : HState}
    (hn : σ.var (v + 22) = n) (h1 : σ.var (v + 21) = 1) (h4 : (σ.arr (d + 4)).length = n)
    (hK : σ.arr (d + 21) = []) (hL : σ.live = (d + 21) :: L) (hKL : d + 21 ∉ L)
    (hw : σ.used + n + 1 < 2 ^ w) :
    WP w (kBuild v d) (fun c τ => c ≤ 7 * n + 4 ∧
      τ.arr (d + 21) = marked (fun x => (σ.arr (d + 4))[x]?.getD 0) n ∧
      τ.var (v + 26) = (marked (fun x => (σ.arr (d + 4))[x]?.getD 0) n).length ∧
      Keeps (win v 23 27) (· = d + 21) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used + (marked (fun x => (σ.arr (d + 4))[x]?.getD 0) n).length) σ := by
  set mk : ℕ → ℕ := fun x => (σ.arr (d + 4))[x]?.getD 0 with hmk
  refine ((?_ : WP w (kBuild v d) (fun c τ => c ≤ 7 * n + 4 ∧
      τ.arr (d + 21) = marked mk n ∧ τ.var (v + 26) = (marked mk n).length ∧
      τ.used = σ.used + (marked mk n).length) σ).frame').mono
    fun c τ ⟨⟨hc, hτ, hv, hu⟩, hf⟩ =>
    ⟨hc, hτ, hv, hf.keeps (fun x h => by
        simp only [kBuild, forLoop, Stmt.Assigns, or_false, false_or] at h
        simp only [win]; omega)
      (fun B h => by simpa [kBuild, forLoop, Stmt.Writes] using h)
      (by simp [kBuild, forLoop, Stmt.Reads]) (by simp [kBuild, forLoop, Stmt.Prints])
      (by simp [kBuild, forLoop, Stmt.Moves]), hf.live, hu⟩
  rw [kBuild, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const n (fun k ρ => ρ.arr (d + 4) = σ.arr (d + 4) ∧
      ρ.arr (d + 21) = marked mk k ∧ ρ.var (v + 26) = (marked mk k).length ∧
      ρ.live = σ.live ∧ ρ.used = σ.used + (marked mk k).length) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [hn]) (by simp [h1]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨by simp, by simp [hK, marked], by simp [marked], by simp, by simp [marked]⟩
    (fun k ρ hk ⟨h4', hK', hv', hL', hu'⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, hK', hv', _, hu'⟩ _ _ _ _ => ⟨by omega, hK', hv', hu'⟩)
  have hmkk : (ρ.arr (d + 4))[k]?.getD 0 = mk k := by rw [h4']
  have hk4 : k < (ρ.arr (d + 4)).length := by rw [h4', h4]; exact hk
  by_cases hm : mk k = 0
  · wp_simp [hi, hmkk, hm]
    refine ⟨hk4, by omega, ?_⟩
    simp only [marked_succ, hm, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
    exact ⟨h4', hK', hv', hL', hu'⟩
  · have hlen := length_marked_le mk k
    have hused : ∀ l, (ρ.setArr (d + 21) l).used = ρ.used - (marked mk k).length + l.length :=
      fun l => by
        rw [HState.used_setArr_top ρ (by rw [hL', hL]; rfl) (by rw [hL', hL]; exact hKL), hK']
    have hle : (marked mk k).length ≤ ρ.used := by
      rw [← hK', HState.used, hL', hL, usedOf_cons]; omega
    wp_simp [hi, hmkk, hm, hone, hL', hL, hused]
    refine ⟨hk4, by omega, by rw [hv']; omega, ?_⟩
    simp only [marked_succ, hm, ne_eq, not_false_eq_true, ↓reduceIte, List.length_append,
      List.length_singleton]
    refine ⟨le_rfl, h4', by rw [hK'], by rw [hv'], ?_⟩
    show (ρ.setArr (d + 21) (ρ.arr (d + 21) ++ [k])).used = _
    rw [hused, hK', List.length_append, List.length_singleton]
    omega

end GraphLinear.Dense.Comp
