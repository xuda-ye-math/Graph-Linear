import GraphLinear.Dense.PickLoops
import GraphLinear.Refine.RoundsBy
import GraphLinear.Structured.Parse.Build

/-!
# The choice of the cells on the word RAM

`pickCells t a v e s zv mk x` (refinement def::select, step 1) chooses the cells of the
colouring in the array `s` at the scale in the variable `zv`:

1. the degrees of the vertices into the array `mk`, from the offsets of the incidence lists
   (before any scratch array is allocated, so the offsets are read intact);
2. in the scope of the scratch arrays `e`, `e + 1`, `e + 2` of `n` cells: the sizes of the cells
   into `e`, the degree of every colour into `e + 1` (the colouring refines the degree
   partition, so the degree is common to a cell), the scan of the colours into the flag
   `v + 28` and the chosen colours `e + 2`, and the indicator of the chosen vertices into `mk`;
3. the flag into `x`.

* `degs_eq`, `hcom_of_refines`: the degrees from the offsets and their constancy on cells;
* `selTest_iff`: the test of the scan is eligibility of an occurring colour;
* `pickCells_spec`: the contract `PickCellsSpec`, with the cost `49 n + 25`.
-/

namespace GraphLinear.Dense

open Finset Machine Input Structured Structured.Incidence Refine Pilot Routines Pick Scales

/-- **The choice of the cells** of the colouring in the array `s` at the scale in `zv`: the
degrees into `mk`; in the scope of `e`, `e + 1`, `e + 2` the sizes of the cells, the degrees of
the colours, the scan of the colours (`4 m` in `v + 26`, the number of chosen vertices in
`v + 27`, the flag in `v + 28`) and the marks into `mk`; the flag into `x`. -/
def pickCells (t a v e s zv mk x : ℕ) : Stmt :=
  .seq (degLoop t v (a + 3) mk) <|
  .seq (.scope e t <| .scope (e + 1) t <| .scope (e + 2) t <|
    .seq (cntLoop t v s e) <| .seq (colDegLoop t v s mk (e + 1)) <|
    .seq (.alu .add (v + 26) (t + 1) (t + 1)) <| .seq (.const (v + 27) 0) <|
    .seq (.const (v + 28) 0) <| .seq (selLoop t v e (e + 1) (e + 2) zv)
      (markLoop t v s (e + 2) mk))
    (.alu .mul x (v + 28) (t + 4))

namespace Pick

variable {n : ℕ}

/-- The differences of the offsets of the incidence lists are the degrees. -/
theorem degs_eq (es : List (Fin n × Fin n)) :
    tab n (fun u => off (half (vals es)) (u + 1) - off (half (vals es)) u) =
      tab n (Incidence.deg (half (vals es))) :=
  tab_congr fun u _ => by rw [off_succ]; omega

theorem deg_half_eq {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    (u : Fin n) : Incidence.deg (half (vals es)) u = Refine.deg X u := by
  classical
  rw [Parse.deg_half_eq_degree hes, deg_eq_degree]

theorem deg_le (X : Graph n) (u : Fin n) : Refine.deg X u ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A colouring that refines the first round has a degree common to every cell. -/
theorem hcom_of_refines {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {c : Fin n → ℕ} (h : Refines c (rounds X 1)) (u u' : Fin n) (hu : c u = c u') :
    Incidence.deg (half (vals es)) u = Incidence.deg (half (vals es)) u' := by
  rw [deg_half_eq hes, deg_half_eq hes]
  exact deg_eq_of_rounds_succ_eq X 0 (h u u' hu)

/-- The test of the scan is eligibility of an occurring colour. -/
theorem selTest_iff {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {c : Fin n → ℕ} (h : Refines c (rounds X 1)) (z j : ℕ) :
    selTest c z (4 * edgeCount X) (colDeg (Incidence.deg (half (vals es))) c) j ↔
      j ∈ univ.image c ∧ Eligible X c z j :=
  (eligible_iff X z (deg_half_eq hes) (hcom_of_refines hes h) j).symm

/-- `ℓ n · n` is a word. -/
theorem ℓ_mul_lt {w : ℕ} (hW : Words w n) : ℓ n * n < 2 ^ w := by
  obtain ⟨-, h2, h6⟩ := hW
  by_cases h : ℓ n ≤ n + 2
  · calc ℓ n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul h (by omega)
      _ < 2 ^ w := by omega
  · have h1 : 1 ≤ ℓ n := by have := two_le_ℓ n; omega
    calc ℓ n * n ≤ ℓ n * ℓ n := Nat.mul_le_mul_left _ (by omega)
      _ = ℓ n ^ 2 := (sq _).symm
      _ ≤ ℓ n ^ 6 := Nat.pow_le_pow_right h1 (by norm_num)
      _ < 2 ^ w := h6

/-- The outcome of the scan of the colours for the choice of the cells. -/
noncomputable def pickScan (X : Graph n) (es : List (Fin n × Fin n)) (c : Fin n → ℕ) (z : ℕ) :
    Bool × Finset ℕ :=
  scan c (ℓ n) (selTest c z (4 * edgeCount X) (colDeg (Incidence.deg (half (vals es))) c)) n

theorem selectCells_eq_pickScan {X : Graph n} {es : List (Fin n × Fin n)} (hes : IsEdgeList X es)
    {c : Fin n → ℕ} (hc : ∀ u, c u < n) (h : Refines c (rounds X 1)) (z : ℕ) :
    selectCells X c z = if (pickScan X es c z).1 then some (withColour c (pickScan X es c z).2)
      else none :=
  selectCells_eq_scan X hc z _ fun j _ => selTest_iff hes h z j

end Pick

open Pick in
/-- The choice of the cells computes the scan of the colours. -/
theorem pickCells_core {w t a v e s zv mk x n z : ℕ} {X : Graph n} {es : List (Fin n × Fin n)}
    {c : Fin n → ℕ} {σ : HState} (hes : IsEdgeList X es) (hc : ∀ u, c u < n)
    (href : Refines c (rounds X 1)) (hR : HasRows t a n (vals es) σ)
    (hv : t + 5 ≤ v ∨ v + 200 ≤ t) (hl : σ.var (v + 1) = ℓ n) (hs : σ.arr s = List.ofFn c)
    (hzv : σ.var zv = z) (hz : z ≤ n) (hmk : (σ.arr mk).length = n) (hsm : s ≠ mk)
    (hzw : zv < v + 20 ∨ v + 50 ≤ zv)
    (hB : ∀ B ∈ [s, mk], (B < a + 1 ∨ a + 3 < B) ∧ (B < e ∨ e + 3 ≤ B))
    (hlive : ∀ i, i < 3 → e + i ∉ σ.live) (hcap : σ.used + 3 * (n + 1) < 2 ^ w)
    (hW : Words w n) :
    WP w (pickCells t a v e s zv mk x) (fun k τ => k ≤ 60 * (n + 1) ∧
      τ.var x = (if (pickScan X es c z).1 then 1 else 0) ∧
      τ.arr mk = List.ofFn (fun u : Fin n => if u ∈ withColour c (pickScan X es c z).2 then 1
        else 0)) σ := by
  have hBs := hB s (by simp)
  have hBm := hB mk (by simp)
  obtain ⟨hn, hm2, h1, hO, -⟩ := hR
  have hW' := hW
  obtain ⟨-, hW2, -⟩ := hW'
  have hnn : n * n + 1 < 2 ^ w := lt_of_le_of_lt (by nlinarith) hW2
  have hw1 : n + 1 < 2 ^ w := lt_of_le_of_lt (by nlinarith) hW2
  have hlen : (vals es).length = edgeCount X := by rw [← hes.length_eq]; simp [vals]
  have hmsq := edgeCount_le_sq X
  have hsq : n * n ≤ (n + 2) * (n + 2) := by nlinarith
  rw [pickCells, wp_seq]
  refine (((degLoop_wp hn h1 hv hO hmk (by omega) hw1 fun j hj => by
      rw [off_succ, Nat.add_sub_cancel_left]
      have h₁ := deg_half_eq hes ⟨j, hj⟩
      have h₂ := deg_le X ⟨j, hj⟩
      simp only at h₁
      omega).frame').used_frame fun B _ => by
      simp [degLoop, degBody, forLoop, Stmt.Pushes]).mono
    fun k₁ σ₁ ⟨⟨⟨hk₁, hmk₁⟩, hf₁⟩, hu₁⟩ => ?_
  rw [degs_eq] at hmk₁
  have v₁ : ∀ y, (y < v + 21 ∨ v + 25 < y) → σ₁.var y = σ.var y := fun y hy =>
    hf₁.var y (by simp [degLoop, degBody, forLoop, Stmt.Assigns]; omega)
  have a₁ : ∀ B, B ≠ mk → σ₁.arr B = σ.arr B := fun B hB =>
    hf₁.arr B (by simp [degLoop, degBody, forLoop, Stmt.Writes]; exact hB)
  have hn₁ : σ₁.var t = n := by rw [v₁ t (by omega), hn]
  have hm₁ : σ₁.var (t + 1) = 2 * (vals es).length := by rw [v₁ _ (by omega), hm2]
  have h1₁ : σ₁.var (t + 4) = 1 := by rw [v₁ _ (by omega), h1]
  have hl₁ : σ₁.var (v + 1) = ℓ n := by rw [v₁ _ (by omega), hl]
  have hz₁ : σ₁.var zv = z := by rw [v₁ _ (by omega), hzv]
  have hs₁ : σ₁.arr s = List.ofFn c := by rw [a₁ s hsm, hs]
  rw [wp_seq]
  simp only [wp_scope, HState.alloc_var, HState.alloc_live, hn₁, List.mem_cons, not_or]
  have hl0 := hlive 0 (by omega)
  have hl1 := hlive 1 (by omega)
  have hl2 := hlive 2 (by omega)
  simp only [Nat.add_zero] at hl0
  rw [hf₁.live] at *
  have hl0' : e ∉ σ₁.live := by rw [hf₁.live]; exact hl0
  have hu₂ : (σ₁.alloc e n).used = σ.used + n := by
    rw [HState.used_alloc _ hl0', hu₁]
  have hu₃ : ((σ₁.alloc e n).alloc (e + 1) n).used = σ.used + n + n := by
    rw [HState.used_alloc _ (by simp [hf₁.live, hl1]), hu₂]
  refine ⟨hl0, by omega, ⟨by omega, hl1⟩, by omega, ⟨by omega, by omega, hl2⟩, by omega, ?_⟩
  set σ₃ := ((σ₁.alloc e n).alloc (e + 1) n).alloc (e + 2) n with hσ₃
  have v₃ : ∀ y, σ₃.var y = σ₁.var y := fun y => by simp [hσ₃]
  have a₃ : ∀ B, B ≠ e → B ≠ e + 1 → B ≠ e + 2 → σ₃.arr B = σ₁.arr B := fun B h₀ h₁ h₂ => by
    simp [hσ₃, h₀, h₁, h₂]
  have e₃ : ∀ i, i < 3 → σ₃.arr (e + i) = List.replicate n 0 := fun i hi => by
    interval_cases i <;> simp [hσ₃]
  have hs₃ : σ₃.arr s = List.ofFn c := by rw [a₃ s (by omega) (by omega) (by omega), hs₁]
  have hmk₃ : σ₃.arr mk = tab n (Incidence.deg (half (vals es))) := by
    rw [a₃ mk (by omega) (by omega) (by omega), hmk₁]
  -- the sizes of the cells
  rw [wp_seq]
  refine ((cntLoop_wp (σ := σ₃) hc (by rw [v₃, hn₁]) (by rw [v₃, h1₁]) hv hs₃ (by omega)
    (by simpa using e₃ 0 (by omega)) hw1).frame').mono fun k₂ τ₁ ⟨⟨hk₂, hE₁⟩, hf₂⟩ => ?_
  have w₁ : ∀ y, (y < v + 21 ∨ v + 24 < y) → τ₁.var y = σ₃.var y := fun y hy =>
    hf₂.var y (by simp [cntLoop, cntBody, forLoop, Stmt.Assigns]; omega)
  have b₁ : ∀ B, B ≠ e → τ₁.arr B = σ₃.arr B := fun B hB =>
    hf₂.arr B (by simp [cntLoop, cntBody, forLoop, Stmt.Writes]; exact hB)
  -- the degrees of the colours
  rw [wp_seq]
  refine ((colDegLoop_wp (σ := τ₁) hc (hcom_of_refines hes href) (by rw [w₁ t (by omega), v₃, hn₁])
    (by rw [w₁ _ (by omega), v₃, h1₁]) hv (by rw [b₁ s (by omega), hs₃])
    (by rw [b₁ mk (by omega), hmk₃]) (by rw [b₁ _ (by omega), e₃ 1 (by omega)]) (by omega)
    (by omega) hw1).frame').mono fun k₃ τ₂ ⟨⟨hk₃, hD₂⟩, hf₃⟩ => ?_
  have w₂ : ∀ y, (y < v + 21 ∨ v + 24 < y) → τ₂.var y = σ₃.var y := fun y hy => by
    rw [hf₃.var y (by simp [colDegLoop, colDegBody, forLoop, Stmt.Assigns]; omega), w₁ y hy]
  have b₂ : ∀ B, B ≠ e → B ≠ e + 1 → τ₂.arr B = σ₃.arr B := fun B hB hB' => by
    rw [hf₃.arr B (by simp [colDegLoop, colDegBody, forLoop, Stmt.Writes]; exact hB'), b₁ B hB]
  have hE₂ : τ₂.arr e = tab n (fun j => #(cell c j)) := by
    rw [hf₃.arr e (by simp [colDegLoop, colDegBody, forLoop, Stmt.Writes]), hE₁]
    rfl
  -- the constants of the scan
  have hm₂ : τ₂.var (t + 1) = 2 * (vals es).length := by rw [w₂ _ (by omega), v₃, hm₁]
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, hm₂]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  set τ₂' := ((τ₂.setVar (v + 26) (2 * (vals es).length + 2 * (vals es).length)).setVar
    (v + 27) 0).setVar (v + 28) 0 with hτ₂'
  have w₂' : ∀ y, (y < v + 21 ∨ v + 28 < y) → τ₂'.var y = σ₁.var y := fun y hy => by
    rw [hτ₂']
    simp only [HState.setVar_apply, show y ≠ v + 26 by omega, show y ≠ v + 27 by omega,
      show y ≠ v + 28 by omega, ↓reduceIte]
    rw [w₂ y (by omega), v₃]
  have hDg : ∀ u : Fin n, Incidence.deg (half (vals es)) u ≤ n := fun u => by
    rw [deg_half_eq hes]; exact deg_le X u
  -- the scan of the colours
  rw [wp_seq]
  refine ((selLoop_wp (σ := τ₂') (M := 4 * edgeCount X) (c := c)
    (Dj := colDeg (Incidence.deg (half (vals es))) c) (by rw [w₂' t (by omega), hn₁])
    (by rw [w₂' _ (by omega), h1₁]) hv (by simpa [hτ₂'] using hE₂) (by simpa [hτ₂'] using hD₂)
    (by simpa [hτ₂', b₂ (e + 2) (by omega) (by omega)] using e₃ 2 (by omega)) (by omega)
    (by omega) (by rw [w₂' zv (by omega), hz₁]) hz hzw (by rw [w₂' _ (by omega), hl₁])
    (by simp [hτ₂', hlen]; omega) (by simp [hτ₂']) (by simp [hτ₂'])
    (colDeg_le hDg) hnn (ℓ_mul_lt hW)).frame').mono fun k₄ τ₃ ⟨⟨hk₄, hd₃, hC₃⟩, hf₄⟩ => ?_
  have w₃ : ∀ y, (y < v + 21 ∨ v + 28 < y) → τ₃.var y = σ₁.var y := fun y hy => by
    rw [hf₄.var y (by simp [selLoop, selBody, forLoop, Stmt.Assigns]; omega), w₂' y hy]
  have b₃ : ∀ B, B ≠ e → B ≠ e + 1 → B ≠ e + 2 → τ₃.arr B = σ₃.arr B := fun B h₀ h₁ h₂ => by
    rw [hf₄.arr B (by simp [selLoop, selBody, forLoop, Stmt.Writes]; exact h₂)]
    simpa [hτ₂'] using b₂ B h₀ h₁
  -- the marks
  refine ((markLoop_wp (σ := τ₃) hc (by rw [w₃ t (by omega), hn₁]) (by rw [w₃ _ (by omega), h1₁])
    hv (by rw [b₃ s (by omega) (by omega) (by omega), hs₃]) hC₃
    (by rw [b₃ mk (by omega) (by omega) (by omega), hmk₃, length_tab]) hsm (by omega)
    hw1).frame').mono fun k₅ τ₄ ⟨⟨hk₅, hmk₄⟩, hf₅⟩ => ?_
  have hd₄ : τ₄.var (v + 28) = if (pickScan X es c z).1 then 1 else 0 := by
    rw [hf₅.var _ (by simp [markLoop, markBody, forLoop, Stmt.Assigns]), hd₃]
    rfl
  have h1₄ : τ₄.var (t + 4) = 1 := by
    rw [hf₅.var _ (by simp [markLoop, markBody, forLoop, Stmt.Assigns]; omega),
      w₃ _ (by omega), h1₁]
  rw [wp_alu]
  simp only [AluOp.eval, HState.free_var, hd₄, h1₄, Nat.mul_one]
  refine ⟨by split_ifs <;> omega, by omega, by simp, ?_⟩
  simp only [HState.setVar_arr, HState.free_arr, show mk ≠ e by omega, show mk ≠ e + 1 by omega,
    show mk ≠ e + 2 by omega, ↓reduceIte, hmk₄]
  rfl

open Pick in
/-- The choice of the cells meets its contract, in `49 n + 25` operations. -/
theorem pickCells_spec : PickCellsSpec pickCells := by
  intro w t a v e s zv mk x n z X es c σ hes hc href hR hv hl hs hzv hz hmk hsm hzw hxw hB
    hlive hcap hW
  have hsel := selectCells_eq_pickScan hes hc href z
  refine ((pickCells_core hes hc href hR hv hl hs hzv hz hmk hsm hzw hB hlive hcap
    hW).frame'.used_frame fun B _ => by
      simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop, colDegBody, selLoop,
        selBody, markLoop, markBody, forLoop, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hx, hm⟩, hf⟩, hu⟩ => ⟨hk, ?_, fun A hA => ?_, by rw [hm, List.length_ofFn],
      hf.inp (by simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop, colDegBody,
        selLoop, selBody, markLoop, markBody, forLoop, Stmt.Reads]), ?_⟩
  · rw [hx, hsel]
    split_ifs <;> simp_all
  · rw [hsel] at hA
    split_ifs at hA
    rw [hm, ← Option.some.inj hA]
  · have hBm := hB mk (by simp)
    exact
      { var := fun y hy => hf.var y (by
          simp only [win, not_or] at hy
          simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop, colDegBody, selLoop,
            selBody, markLoop, markBody, forLoop, Stmt.Assigns]
          omega)
        arr := fun B hB' => hf.arr B (by
          simp only [not_or, not_and, not_lt] at hB'
          simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop, colDegBody, selLoop,
            selBody, markLoop, markBody, forLoop, Stmt.Writes]
          omega)
        live := by rw [hf.live]; rfl
        used := hu
        out := hf.out (by simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop,
          colDegBody, selLoop, selBody, markLoop, markBody, forLoop, Stmt.Prints])
        tape := (hf.tape (by simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop,
          colDegBody, selLoop, selBody, markLoop, markBody, forLoop, Stmt.Moves])).1
        head := (hf.tape (by simp [pickCells, degLoop, degBody, cntLoop, cntBody, colDegLoop,
          colDegBody, selLoop, selBody, markLoop, markBody, forLoop, Stmt.Moves])).2 }

end GraphLinear.Dense
