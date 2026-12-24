import GraphLinear.Dense.PickSpec
import GraphLinear.Dense.SizeTest

/-!
# The loops of the choice of the cells

The four loops of `pickCells` other than the counting loop `cntLoop`:

* `degLoop_wp`: the degrees `g (u + 1) - g u` from a table of offsets `g`, in `8 n + 3`
  operations;
* `colDegLoop_wp`: the degree of every colour, from a degree common to the vertices of every
  cell, in `6 n + 3` operations;
* `selLoop_wp`: the scan of the colours `0, …, n - 1` (`Pick.scan`): the flag, the number of
  chosen vertices and the indicator of the chosen colours, in `19 n + 3` operations;
* `markLoop_wp`: the indicator of the vertices of the chosen colours, in `6 n + 3` operations.

The loops count with the variables `v + 21`, `v + 22` and use the scratch variables
`v + 23, …, v + 28`.
-/

namespace GraphLinear.Dense

open Finset Machine Structured Refine Pilot Routines Pick

variable {w : ℕ}

/-! ### The degrees from the offsets -/

/-- One round of the loop of the degrees: `mk[u] := O[u + 1] - O[u]`. -/
def degBody (t v O mk : ℕ) : Stmt :=
  .seq (.load (v + 23) O (v + 21)) <| .seq (.alu .add (v + 24) (v + 21) (t + 4)) <|
    .seq (.load (v + 25) O (v + 24)) <| .seq (.alu .sub (v + 23) (v + 25) (v + 23))
      (.store mk (v + 21) (v + 23))

/-- The loop of the degrees over the vertices `u < n`. -/
def degLoop (t v O mk : ℕ) : Stmt := forLoop (v + 21) t (v + 22) (t + 4) (degBody t v O mk)

/-- **The loop of the degrees.** With a table `g` of `n + 1` offsets in the array `O`, the array
`mk` of `n` cells receives the differences `g (u + 1) - g u`, in `8 n + 3` operations. -/
theorem degLoop_wp {t v O mk n : ℕ} {g : ℕ → ℕ} {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hv : t + 5 ≤ v ∨ v + 200 ≤ t) (hO : σ.arr O = tab (n + 1) g)
    (hmk : (σ.arr mk).length = n) (hOm : O ≠ mk) (hw : n + 1 < 2 ^ w)
    (hg : ∀ j < n, g (j + 1) - g j < 2 ^ w) :
    WP w (degLoop t v O mk) (fun k τ => k ≤ 8 * n + 3 ∧
      τ.arr mk = tab n (fun u => g (u + 1) - g u)) σ := by
  refine forLoop_wp_const n (fun k ρ => ρ.arr O = tab (n + 1) g ∧
      ρ.arr mk = tab n (fun j => if j < k then g (j + 1) - g j else (σ.arr mk)[j]?.getD 0)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [degBody, Stmt.Assigns]) (by simp [degBody, Stmt.Assigns]; omega)
    (by simp [degBody, Stmt.Assigns]; omega) hn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hO, by simpa using eq_tab hmk⟩
    (fun k ρ hk ⟨hO', hm'⟩ hi _ hone => ?_)
    (fun k ρ hk ⟨_, hm'⟩ _ _ _ _ => ⟨by omega, by
      rw [hm']; exact tab_congr fun j hj => by simp [hj]⟩)
  wp_simp [degBody, hi, hO', hm', hone, getD_tab _ (show k < n + 1 by omega),
    getD_tab _ (show k + 1 < n + 1 by omega), show v + 24 ≠ v + 23 by omega,
    show v + 25 ≠ v + 23 by omega, show v + 25 ≠ v + 24 by omega,
    show v + 21 ≠ v + 23 by omega, show v + 21 ≠ v + 24 by omega,
    show v + 21 ≠ v + 25 by omega, show t + 4 ≠ v + 23 by omega,
    show t + 4 ≠ v + 24 by omega]
  simp only [length_tab, hOm, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, hg k hk, hk, le_rfl, trivial, ?_⟩
  rw [set_tab]
  refine tab_congr fun j _ => ?_
  rw [Function.update_apply]
  by_cases h₁ : j = k
  · subst h₁; simp
  · simp only [h₁, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-! ### The degrees of the colours -/

/-- One round of the loop of the degrees of the colours: `D[c u] := mk[u]`. -/
def colDegBody (v s mk D : ℕ) : Stmt :=
  .seq (.load (v + 23) s (v + 21)) <| .seq (.load (v + 24) mk (v + 21))
    (.store D (v + 23) (v + 24))

/-- The loop of the degrees of the colours over the vertices `u < n`. -/
def colDegLoop (t v s mk D : ℕ) : Stmt := forLoop (v + 21) t (v + 22) (t + 4) (colDegBody v s mk D)

/-- **The loop of the degrees of the colours.** With a colouring `c` below `n` in the array `s`,
a degree `dg` common to the vertices of every cell in the array `mk` and `n` zeros in the array
`D`, the array `D` receives the degrees `colDeg dg c` of the colours, in `6 n + 3`
operations. -/
theorem colDegLoop_wp {t v s mk D n : ℕ} {c : Fin n → ℕ} {dg : ℕ → ℕ} {σ : HState}
    (hc : ∀ u, c u < n) (hcom : ∀ u u' : Fin n, c u = c u' → dg u = dg u')
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hv : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hs : σ.arr s = List.ofFn c) (hmk : σ.arr mk = tab n dg) (hD : σ.arr D = List.replicate n 0)
    (hsD : s ≠ D) (hmD : mk ≠ D) (hw : n + 1 < 2 ^ w) :
    WP w (colDegLoop t v s mk D) (fun k τ => k ≤ 6 * n + 3 ∧ τ.arr D = tab n (colDeg dg c)) σ := by
  refine forLoop_wp_const n (fun k ρ => ρ.arr s = List.ofFn c ∧ ρ.arr mk = tab n dg ∧
      ρ.arr D = tab n (fun j => if ∃ u : Fin n, u.val < k ∧ c u = j then colDeg dg c j else 0)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [colDegBody, Stmt.Assigns]) (by simp [colDegBody, Stmt.Assigns]; omega)
    (by simp [colDegBody, Stmt.Assigns]; omega) hn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hs, hmk, by rw [hD, replicate_eq_tab]; exact tab_congr fun j _ => by simp⟩
    (fun k ρ hk ⟨hs', hm', hD'⟩ hi _ _ => ?_)
    (fun k ρ hk ⟨_, _, hD'⟩ _ _ _ _ => ⟨by omega, by
      rw [hD']
      refine tab_congr fun j _ => ?_
      split_ifs with h
      · rfl
      · simp only [colDeg]
        split_ifs with h'
        · exact absurd ⟨h'.choose, h'.choose.isLt, h'.choose_spec⟩ h
        · rfl⟩)
  have hck := hc ⟨k, hk⟩
  wp_simp [colDegBody, hi, hs', hm', hD', getD_ofFn_col c hk, getD_tab _ hk,
    show v + 24 ≠ v + 23 by omega]
  simp only [List.length_ofFn, length_tab, hsD, hmD, ↓reduceIte]
  refine ⟨hk, hk, hck, le_rfl, trivial, trivial, ?_⟩
  rw [set_tab]
  refine tab_congr fun j _ => ?_
  rw [Function.update_apply]
  by_cases h₁ : j = c ⟨k, hk⟩
  · subst h₁
    have he : ∃ u : Fin n, u.val < k + 1 ∧ c u = c ⟨k, hk⟩ := ⟨⟨k, hk⟩, by simp, rfl⟩
    simp only [↓reduceIte, he]
    exact (colDeg_eq hcom ⟨k, hk⟩).symm
  · simp only [h₁, ↓reduceIte]
    have he : (∃ u : Fin n, u.val < k + 1 ∧ c u = j) ↔ ∃ u : Fin n, u.val < k ∧ c u = j := by
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, ?_, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
        · exact hu
        · exact absurd (congrArg c (Fin.ext hu)) h₁
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, by omega, rfl⟩
    simp only [he]

/-! ### The indicator of the chosen vertices -/

/-- One round of the loop of the marks: `mk[u] := Ch[c u]`. -/
def markBody (v s Ch mk : ℕ) : Stmt :=
  .seq (.load (v + 23) s (v + 21)) <| .seq (.load (v + 24) Ch (v + 23))
    (.store mk (v + 21) (v + 24))

/-- The loop of the marks over the vertices `u < n`. -/
def markLoop (t v s Ch mk : ℕ) : Stmt := forLoop (v + 21) t (v + 22) (t + 4) (markBody v s Ch mk)

/-- **The loop of the marks.** With a colouring `c` below `n` in the array `s` and the indicator
of a set `ch` of colours in the array `Ch`, the array `mk` of `n` cells receives the indicator
of the vertices `withColour c ch`, in `6 n + 3` operations. -/
theorem markLoop_wp {t v s Ch mk n : ℕ} {c : Fin n → ℕ} {ch : Finset ℕ} {σ : HState}
    (hc : ∀ u, c u < n) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hv : t + 5 ≤ v ∨ v + 200 ≤ t) (hs : σ.arr s = List.ofFn c)
    (hCh : σ.arr Ch = tab n (fun j => if j ∈ ch then 1 else 0)) (hmk : (σ.arr mk).length = n)
    (hsm : s ≠ mk) (hCm : Ch ≠ mk) (hw : n + 1 < 2 ^ w) :
    WP w (markLoop t v s Ch mk) (fun k τ => k ≤ 6 * n + 3 ∧
      τ.arr mk = List.ofFn fun u : Fin n => if u ∈ withColour c ch then 1 else 0) σ := by
  set F : Fin n → ℕ := fun u => if u ∈ withColour c ch then 1 else 0 with hF
  refine forLoop_wp_const n (fun k ρ => ρ.arr s = List.ofFn c ∧
      ρ.arr Ch = tab n (fun j => if j ∈ ch then 1 else 0) ∧
      ρ.arr mk = tab n (fun j => if j < k then (List.ofFn F)[j]?.getD 0
        else (σ.arr mk)[j]?.getD 0)) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [markBody, Stmt.Assigns]) (by simp [markBody, Stmt.Assigns]; omega)
    (by simp [markBody, Stmt.Assigns]; omega) hn h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨hs, hCh, by simpa using eq_tab hmk⟩
    (fun k ρ hk ⟨hs', hC', hm'⟩ hi _ _ => ?_)
    (fun k ρ hk ⟨_, _, hm'⟩ _ _ _ _ => ⟨by omega, by
      rw [hm']
      exact (tab_congr fun j hj => by simp [hj]).trans
        (eq_tab (List.length_ofFn (f := F))).symm⟩)
  have hck := hc ⟨k, hk⟩
  wp_simp [markBody, hi, hs', hC', hm', getD_ofFn_col c hk, getD_tab _ hk, getD_tab _ hck,
    show v + 24 ≠ v + 23 by omega, show v + 21 ≠ v + 23 by omega]
  simp only [List.length_ofFn, length_tab, hsm, hCm, ↓reduceIte]
  refine ⟨hk, hck, hk, le_rfl, trivial, trivial, ?_⟩
  rw [set_tab]
  refine tab_congr fun j _ => ?_
  rw [Function.update_apply]
  by_cases h₁ : j = k
  · subst h₁
    simp [hF, withColour, hk]
  · simp only [h₁, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-! ### The scan of the colours -/

/-- The test of the colour `j` in the scan: its cell is nonempty, `z |C| ≤ n`, and
`n D_j ≤ M` for the degree `D_j` of the colour. -/
def selTest {n : ℕ} (c : Fin n → ℕ) (z M : ℕ) (Dj : ℕ → ℕ) (j : ℕ) : Prop :=
  0 < #(cell c j) ∧ z * #(cell c j) ≤ n ∧ n * Dj j ≤ M

instance {n : ℕ} (c : Fin n → ℕ) (z M : ℕ) (Dj : ℕ → ℕ) : DecidablePred (selTest c z M Dj) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- One round of the scan at the colour `k` in `v + 21`: with the size `E[k]` of its cell, the
degree `D[k]` of the colour, `M` in `v + 26`, the number of chosen vertices in `v + 27` and the
flag in `v + 28`, a nonempty cell that passes the test is chosen (`Ch[k] := 1`) while the flag
is down, and the flag goes up when `n ≤ ℓ |A|` (`ℓ` in `v + 1`). -/
def selBody (t v E D Ch zv : ℕ) : Stmt :=
  .seq (.load (v + 23) E (v + 21)) <|
  .ite (v + 23)
    (.ite (v + 28) .skip <|
      .seq (.alu .mul (v + 24) zv (v + 23)) <| .seq (.alu .lt (v + 25) t (v + 24)) <|
      .ite (v + 25) .skip <|
      .seq (.load (v + 24) D (v + 21)) <| .seq (.alu .mul (v + 24) t (v + 24)) <|
      .seq (.alu .lt (v + 25) (v + 26) (v + 24)) <|
      .ite (v + 25) .skip <|
      .seq (.alu .add (v + 27) (v + 27) (v + 23)) <| .seq (.store Ch (v + 21) (t + 4)) <|
      .seq (.alu .mul (v + 24) (v + 1) (v + 27)) <| .seq (.alu .lt (v + 25) (v + 24) t) <|
      .ite (v + 25) .skip (.const (v + 28) 1))
    .skip

/-- The scan of the colours `k < n`. -/
def selLoop (t v E D Ch zv : ℕ) : Stmt :=
  forLoop (v + 21) t (v + 22) (t + 4) (selBody t v E D Ch zv)

/-- **The scan of the colours.** With the sizes of the cells of `c` in the array `E`, degrees
`Dj ≤ n` of the colours in the array `D`, `n` zeros in the array `Ch`, the scale `z ≤ n` in
`zv`, `L` in `v + 1`, `M` in `v + 26` and zeros in `v + 27`, `v + 28`, the loop leaves the flag
of `scan c L (selTest c z M Dj) n` in `v + 28` and the indicator of its chosen colours in `Ch`,
in `19 n + 3` operations. -/
theorem selLoop_wp {t v E D Ch zv n z L M : ℕ} {c : Fin n → ℕ} {Dj : ℕ → ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hv : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hE : σ.arr E = tab n (fun j => #(cell c j))) (hD : σ.arr D = tab n Dj)
    (hCh : σ.arr Ch = List.replicate n 0) (hECh : E ≠ Ch) (hDCh : D ≠ Ch)
    (hzv : σ.var zv = z) (hz : z ≤ n) (hzw : zv < v + 20 ∨ v + 50 ≤ zv)
    (hL : σ.var (v + 1) = L) (hM : σ.var (v + 26) = M) (h27 : σ.var (v + 27) = 0)
    (h28 : σ.var (v + 28) = 0) (hDj : ∀ j, Dj j ≤ n)
    (hw : n * n + 1 < 2 ^ w) (hLw : L * n < 2 ^ w) :
    WP w (selLoop t v E D Ch zv) (fun k τ => k ≤ 19 * n + 3 ∧
      τ.var (v + 28) = (if (scan c L (selTest c z M Dj) n).1 then 1 else 0) ∧
      τ.arr Ch = tab n (fun j => if j ∈ (scan c L (selTest c z M Dj) n).2 then 1 else 0)) σ := by
  have hw1 : n + 1 < 2 ^ w := lt_of_le_of_lt (by nlinarith) hw
  refine forLoop_wp_const n (fun k ρ => ρ.arr E = tab n (fun j => #(cell c j)) ∧
      ρ.arr D = tab n Dj ∧ ρ.var zv = z ∧ ρ.var (v + 1) = L ∧ ρ.var (v + 26) = M ∧
      ρ.var (v + 27) = #(withColour c (scan c L (selTest c z M Dj) k).2) ∧
      ρ.var (v + 28) = (if (scan c L (selTest c z M Dj) k).1 then 1 else 0) ∧
      ρ.arr Ch = tab n (fun j => if j ∈ (scan c L (selTest c z M Dj) k).2 then 1 else 0)) 16
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [selBody, Stmt.Assigns]) (by simp [selBody, Stmt.Assigns]; omega)
    (by simp [selBody, Stmt.Assigns]; omega) hn h1 hw1
    (fun k ρ x ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨by simpa using h₁, by simpa using h₂,
      by simp [show zv ≠ v + 21 by omega, h₃], by simp [h₄], by simp [h₅], by simp [h₆],
      by simp [h₇], by simpa using h₈⟩)
    (fun k ρ x ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨by simpa using h₁, by simpa using h₂,
      by simp [show zv ≠ v + 22 by omega, h₃], by simp [h₄], by simp [h₅], by simp [h₆],
      by simp [h₇], by simpa using h₈⟩)
    ⟨hE, hD, hzv, hL, hM, by simp [scan, h27, withColour_empty], by simp [scan, h28],
      by rw [hCh, replicate_eq_tab]; simp [scan]⟩
    (fun k ρ hk ⟨hE', hD', hz', hL', hM', hacc, hdone, hCh'⟩ hi hlim hone => ?_)
    (fun k ρ hk ⟨_, _, _, _, _, _, hdone, hCh'⟩ _ _ _ _ => ⟨by omega, hdone, hCh'⟩)
  have hck : #(cell c k) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hnot : k ∉ (scan c L (selTest c z M Dj) k).2 := fun h =>
    lt_irrefl k (lt_of_mem_scan c L _ k h)
  have hcard := card_withColour_insert c hnot
  have hle := card_withColour_le c (insert k (scan c L (selTest c z M Dj) k).2)
  rw [scan_succ]
  generalize scan c L (selTest c z M Dj) k = s at hacc hdone hCh' hnot hcard hle
  wp_simp [selBody, hi, hE', hD', hz', hL', hM', hacc, hdone, hCh', hlim, hone,
    getD_tab _ hk, show zv ≠ v + 23 by omega, show zv ≠ v + 24 by omega,
    show zv ≠ v + 25 by omega, show zv ≠ v + 27 by omega, show zv ≠ v + 28 by omega,
    show t ≠ v + 19 by omega, show t ≠ v + 20 by omega, show t ≠ v + 21 by omega,
    show t ≠ v + 23 by omega, show t ≠ v + 24 by omega, show t ≠ v + 25 by omega,
    show t ≠ v + 27 by omega, show t ≠ v + 28 by omega, hECh, hDCh, length_tab]
  refine ⟨hk, ?_⟩
  have hDk := hDj k
  have hnD : n * Dj k ≤ n * n := Nat.mul_le_mul_left n hDk
  have hzc : z * #(cell c k) ≤ n * n := Nat.mul_le_mul hz hck
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  by_cases hT : selTest c z M Dj k
  · have h0 : #(cell c k) ≠ 0 := hT.1.ne'
    have hzb : ¬ n < z * #(cell c k) := not_lt.2 hT.2.1
    have hMb : ¬ M < n * Dj k := not_lt.2 hT.2.2
    by_cases hd : s.1 = true
    · have hp : pickStep c L (selTest c z M Dj) s k = s := by simp [pickStep, hT, addStep, hd]
      rw [hp]
      simp [h0, hd]
    · have hp : pickStep c L (selTest c z M Dj) s k =
          (decide (n ≤ L * #(withColour c (insert k s.2))), insert k s.2) := by
        simp [pickStep, hT, addStep, hd]
      rw [hp, hcard]
      have hLa : L * (#(withColour c s.2) + #(cell c k)) < 2 ^ w :=
        lt_of_le_of_lt (Nat.mul_le_mul_left L (by omega)) hLw
      simp only [h0, hd, hzb, hMb, ↓reduceIte, Bool.false_eq_true]
      have hset : (tab n fun j => if j ∈ s.2 then 1 else 0).set k 1 =
          tab n fun j => if j ∈ insert k s.2 then 1 else 0 := by
        rw [set_tab]
        refine tab_congr fun j _ => ?_
        rw [Function.update_apply]
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      refine ⟨by omega, Nat.two_pow_pos w, hk, by omega, Nat.two_pow_pos w, by omega, hk, hLa,
        by split_ifs <;> omega, ?_⟩
      by_cases hl : L * (#(withColour c s.2) + #(cell c k)) < n
      · simp [hl, hset]
      · simp [hl, hset]
        omega
  · have hp : pickStep c L (selTest c z M Dj) s k = s := by simp [pickStep, hT]
    rw [hp]
    by_cases h0 : #(cell c k) = 0
    · simp [h0]
    by_cases hd : s.1 = true
    · simp [h0, hd]
    by_cases hzb : n < z * #(cell c k)
    · simp [h0, hd, hzb]
      exact ⟨by omega, hw0⟩
    have hMb : M < n * Dj k := by
      by_contra h
      exact hT ⟨Nat.pos_of_ne_zero h0, not_lt.1 hzb, not_lt.1 h⟩
    simp [h0, hd, hzb, hMb]
    omega

end GraphLinear.Dense
