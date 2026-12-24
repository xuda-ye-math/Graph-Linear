import GraphLinear.Pilot.Contracts
import GraphLinear.Routines.Keeps

/-!
# The check log on the word RAM

`logCells t a k` allocates the check log (array `a + 10`, `2 n + 1` cells), counts the colours
after rounds one and two into the cells `1 + i` and `n + 1 + i`, clears the discreteness bit
(variable `t + 9`) when some cell after round two has more than one vertex, stores the bit in
the cell `0`, and runs `k` inside the scope of the log.

* `partCount c k i`: the number of vertices `u < k` of colour `i`;
* `countLoop_wp`: a counting loop adds the sizes of the cells of a colouring to a table, in
  `8 n + 3` operations;
* `discLoop_wp`: the discreteness loop leaves `1` in `t + 9` iff every cell of the colouring has
  at most one vertex, in at most `8 n + 3` operations;
* `isDiscrete_iff_cellCount_le`: a colouring below `n` is discrete iff its cells below `n` have at
  most one vertex, hence `discBit_eq_cellCount`;
* `set_tab_log`: the table left by the loops, with the bit in the cell `0`, is the check log;
* `logCells_runs`: the contract `LogCellsSpec`, with the cost `26 n + 17 ≤ 30 (n + 1)`.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Refine Routines

variable {w : ℕ}

/-! ### Partial counts -/

section Counts

variable {n : ℕ}

/-- The number of vertices `u < k` of colour `i`. -/
def partCount (c : Fin n → ℕ) (k i : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n => v.val < k ∧ c v = i).card

theorem partCount_zero (c : Fin n → ℕ) (i : ℕ) : partCount c 0 i = 0 := by
  simp [partCount]

theorem partCount_succ (c : Fin n → ℕ) {k : ℕ} (hk : k < n) (i : ℕ) :
    partCount c (k + 1) i = partCount c k i + if c ⟨k, hk⟩ = i then 1 else 0 := by
  unfold partCount
  have e : (Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ c v = i) =
      (Finset.univ.filter fun v : Fin n => v.val < k ∧ c v = i) ∪
        (Finset.univ.filter fun v : Fin n => v = ⟨k, hk⟩ ∧ c v = i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
    omega
  rw [e, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨⟨k, hk⟩, Finset.ext fun v => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', by rw [h']; exact h⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v - ⟨rfl, h'⟩
      exact h h'
  · rw [Finset.disjoint_filter]
    rintro v - ⟨h₁, -⟩ ⟨rfl, -⟩
    exact lt_irrefl _ h₁

theorem partCount_le (c : Fin n → ℕ) (k i : ℕ) : partCount c k i ≤ n := by
  unfold partCount
  exact (Finset.card_le_univ _).trans (by simp)

theorem partCount_self (c : Fin n → ℕ) (i : ℕ) : partCount c n i = cellCount c i := by
  unfold partCount cellCount
  congr 1
  ext v
  simp

theorem cellCount_le (c : Fin n → ℕ) (i : ℕ) : cellCount c i ≤ n := by
  rw [← partCount_self]
  exact partCount_le c n i

theorem cellCount_eq_zero {c : Fin n → ℕ} {m i : ℕ} (hc : ∀ v, c v < m) (hi : m ≤ i) :
    cellCount c i = 0 := by
  rw [cellCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h
  have := hc v
  omega

/-- A colouring below `n` is discrete iff every colour below `n` has at most one vertex. -/
theorem isDiscrete_iff_cellCount_le {c : Fin n → ℕ} (hc : ∀ v, c v < n) :
    IsDiscrete c ↔ ∀ i < n, cellCount c i ≤ 1 := by
  constructor
  · intro h i _
    rw [cellCount, Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact h (hu.trans hv.symm)
  · intro h u v huv
    have hle := h (c u) (hc u)
    rw [cellCount, Finset.card_le_one] at hle
    exact hle u (by simp) v (by simp [huv])

theorem getD_ofFn_col (c : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    (List.ofFn c)[k]?.getD 0 = c ⟨k, hk⟩ := by
  simp [hk]

end Counts

/-! ### The counting loops -/

/-- **A counting loop.** With a colouring `c` in the array `C` and the offset `o` in the
variable `off`, the loop `countOne t a C off` over the vertices adds to the entry `j` of the log
`a + 10`, a table `tab N f`, the number of vertices of colour `j - o` (for `o ≤ j`), in
`8 n + 3` operations, changing only the variables `t + 11, …, t + 15` and the log. -/
theorem countLoop_wp {t a C off o N n : ℕ} {c : Fin n → ℕ} {f : ℕ → ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hC : σ.arr C = List.ofFn c)
    (hCa : C ≠ a + 10) (ho : σ.var off = o) (hoff : off < t + 11 ∨ t + 15 < off)
    (hL : σ.arr (a + 10) = tab N f) (hcN : ∀ v, c v + o < N) (hNw : N < 2 ^ w)
    (hf : ∀ j < N, f j + n + 1 < 2 ^ w) (hw : n + 1 < 2 ^ w) :
    WP w (forLoop (t + 11) t (t + 12) (t + 4) (countOne t a C off)) (fun k τ =>
      k ≤ 8 * n + 3 ∧
      τ.arr (a + 10) = tab N (fun j => f j + if o ≤ j then cellCount c (j - o) else 0) ∧
      Ext (win t 11 16) (· = a + 10) [] 0 σ τ ∧ τ.inp = σ.inp) σ := by
  have o11 : off ≠ t + 11 := by omega
  have o12 : off ≠ t + 12 := by omega
  have o13 : off ≠ t + 13 := by omega
  have o14 : off ≠ t + 14 := by omega
  have o15 : off ≠ t + 15 := by omega
  have hloop : WP w (forLoop (t + 11) t (t + 12) (t + 4) (countOne t a C off)) (fun k τ =>
      k ≤ 8 * n + 3 ∧
      τ.arr (a + 10) = tab N (fun j => f j + if o ≤ j then cellCount c (j - o) else 0)) σ := by
    refine forLoop_wp_const n (fun k ρ => ρ.arr (a + 10) =
        tab N (fun j => f j + if o ≤ j then partCount c k (j - o) else 0) ∧
        ρ.arr C = List.ofFn c ∧ ρ.var off = o) 5
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [countOne, Stmt.Assigns]) (by simp [countOne, Stmt.Assigns])
      (by simp [countOne, Stmt.Assigns]) hn h1 hw
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simp [o11, h₃]⟩)
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simp [o12, h₃]⟩)
      ⟨by simp [hL, partCount_zero], hC, ho⟩ (fun k ρ hk ⟨hL', hC', ho'⟩ hi hlim hone => ?_)
      (fun c' ρ hc' ⟨hL', _, _⟩ _ _ _ _ => ⟨by omega, by simpa [partCount_self] using hL'⟩)
    have hck := hcN ⟨k, hk⟩
    wp_simp [countOne, hi, hC', ho', hL', hone, o13, o14, o15, getD_ofFn_col c hk, getD_tab _ hck]
    have hp := partCount_le c k (c ⟨k, hk⟩)
    have hfj := hf _ hck
    simp only [List.length_ofFn, length_tab, hCa, ↓reduceIte, Nat.le_add_left, Nat.add_sub_cancel]
    refine ⟨hk, by omega, hck, by omega, hck, le_rfl, ?_, trivial⟩
    rw [set_tab]
    refine tab_congr fun j _ => ?_
    by_cases hj : j = c ⟨k, hk⟩ + o
    · subst hj
      simp only [Function.update_self, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
        partCount_succ c hk]
      omega
    · rw [Function.update_of_ne hj]
      split_ifs with hoj
      · have hne : ¬ c ⟨k, hk⟩ = j - o := by omega
        simp [partCount_succ c hk, hne]
      · rfl
  refine (hloop.frame'.used_frame fun B _ => by simp [forLoop, countOne, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, hL'⟩, hf⟩, hu⟩ => ⟨hk, hL', ?_, hf.inp (by simp [forLoop, countOne,
      Stmt.Reads])⟩
  exact
    { var := fun x hx => hf.var x (by
        simp only [win] at hx; simp [forLoop, countOne, Stmt.Assigns]; omega)
      arr := fun B hB => hf.arr B (by simp [forLoop, countOne, Stmt.Writes]; exact hB)
      live := by rw [hf.live]; rfl
      used := hu
      out := hf.out (by simp [forLoop, countOne, Stmt.Prints])
      tape := (hf.tape (by simp [forLoop, countOne, Stmt.Moves])).1
      head := (hf.tape (by simp [forLoop, countOne, Stmt.Moves])).2 }

/-- **The discreteness loop.** With the sizes of the cells of a colouring `c` in the entries
`n + 1, …, 2 n` of the log `a + 10` and `1` in `t + 9`, the loop `discOne t a` over the vertices
leaves in `t + 9` the bit `1` iff every colour below `n` has at most one vertex, in at most
`8 n + 3` operations, changing only the variables `t + 9`, `t + 11, …, t + 16`. -/
theorem discLoop_wp {t a n : ℕ} {c : Fin n → ℕ} {g : ℕ → ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (h18 : σ.var (t + 18) = n + 1)
    (h9 : σ.var (t + 9) = 1) (hL : σ.arr (a + 10) = tab (2 * n + 1) g)
    (hg : ∀ i < n, g (i + (n + 1)) = cellCount c i) (hw : 2 * n + 2 < 2 ^ w) :
    WP w (forLoop (t + 11) t (t + 12) (t + 4) (discOne t a)) (fun k τ => k ≤ 8 * n + 3 ∧
      τ.var (t + 9) = (if ∀ i < n, cellCount c i ≤ 1 then 1 else 0) ∧
      Ext (fun x => x = t + 9 ∨ win t 11 17 x) (fun _ => False) [] 0 σ τ ∧
      τ.inp = σ.inp) σ := by
  have hloop : WP w (forLoop (t + 11) t (t + 12) (t + 4) (discOne t a)) (fun k τ =>
      k ≤ 8 * n + 3 ∧ τ.var (t + 9) = (if ∀ i < n, cellCount c i ≤ 1 then 1 else 0)) σ := by
    refine forLoop_wp_const n (fun k ρ => ρ.arr (a + 10) = tab (2 * n + 1) g ∧
        ρ.var (t + 18) = n + 1 ∧ ρ.var (t + 9) = if ∀ i < k, cellCount c i ≤ 1 then 1 else 0) 5
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [discOne, Stmt.Assigns]) (by simp [discOne, Stmt.Assigns])
      (by simp [discOne, Stmt.Assigns]) hn h1 (by omega)
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩)
      (fun k ρ v ⟨h₁, h₂, h₃⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩)
      ⟨hL, h18, by simpa using h9⟩ (fun k ρ hk ⟨hL', h18', h9'⟩ hi hlim hone => ?_)
      (fun c' ρ hc' ⟨_, _, h9'⟩ _ _ _ _ => ⟨by omega, h9'⟩)
    have hgk := hg k hk
    wp_simp [discOne, hi, hL', h18', h9', hone,
      getD_tab _ (show k + (n + 1) < 2 * n + 1 by omega), hgk]
    refine ⟨by omega, by simp; omega, by split_ifs <;> omega, ?_⟩
    by_cases hc : 1 < cellCount c k
    · simp only [hc, ↓reduceIte]
      simp only [one_ne_zero, ↓reduceIte, le_refl, true_and]
      have hn' : ¬ ∀ i < k + 1, cellCount c i ≤ 1 := fun h => by have := h k (by omega); omega
      simp only [hn', ↓reduceIte]
    · have he : (∀ i ≤ k, cellCount c i ≤ 1) ↔ ∀ i < k, cellCount c i ≤ 1 :=
        ⟨fun h i hi => h i (by omega), fun h i hi => by
          rcases Nat.lt_or_eq_of_le hi with hi | rfl
          · exact h i hi
          · omega⟩
      simp [hc, he]
  refine (hloop.frame'.used_frame fun B _ => by simp [forLoop, discOne, Stmt.Pushes]).mono
    fun k τ ⟨⟨⟨hk, h9'⟩, hf⟩, hu⟩ => ⟨hk, h9', ?_, hf.inp (by simp [forLoop, discOne,
      Stmt.Reads])⟩
  exact
    { var := fun x hx => hf.var x (by
        simp only [win] at hx; simp [forLoop, discOne, Stmt.Assigns]; omega)
      arr := fun B _ => hf.arr B (by simp [forLoop, discOne, Stmt.Writes])
      live := by rw [hf.live]; rfl
      used := hu
      out := hf.out (by simp [forLoop, discOne, Stmt.Prints])
      tape := (hf.tape (by simp [forLoop, discOne, Stmt.Moves])).1
      head := (hf.tape (by simp [forLoop, discOne, Stmt.Moves])).2 }

/-- The check log after the counting loops and the store of the bit `d` into its cell `0`. -/
theorem set_tab_log {n : ℕ} (d : ℕ) {c₁ c₂ : Fin n → ℕ} (h₁ : ∀ v, c₁ v < n) :
    (tab (2 * n + 1) fun j => (if 1 ≤ j then cellCount c₁ (j - 1) else 0) +
        if n + 1 ≤ j then cellCount c₂ (j - (n + 1)) else 0).set 0 d =
      d :: (tab n (cellCount c₁) ++ tab n (cellCount c₂)) := by
  rw [set_tab]
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
  rcases j with _ | j
  · simp [tab]
  · simp only [length_tab] at hj₁
    simp only [tab, List.getElem_map, List.getElem_range, List.getElem_cons_succ,
      List.getElem_append, List.length_map, List.length_range]
    rw [Function.update_of_ne (Nat.succ_ne_zero j)]
    by_cases hjn : j < n
    · simp [hjn, show ¬ n + 1 ≤ j + 1 by omega]
    · simp [hjn, cellCount_eq_zero h₁ (show n ≤ j by omega)]

/-- The discreteness bit by the sizes of the cells after round two. -/
theorem discBit_eq_cellCount {n : ℕ} (X : Graph n) :
    discBit X = if ∀ i < n, cellCount (mrounds X 2) i ≤ 1 then 1 else 0 := by
  have h := isDiscrete_iff_cellCount_le (mrounds_lt X 2)
  split_ifs with h'
  · exact discBit_of_isDiscrete (h.2 h')
  · exact discBit_of_not_isDiscrete fun hd => h' (h.1 hd)

/-- **The check log** (`LogCellsSpec`). -/
theorem logCells_runs (w t a n : ℕ) (X : Graph n) :
    Runs w (logCells t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 4) = 1 ∧ σ.arr (a + 8) = List.ofFn (mrounds X 1) ∧
        σ.arr (a + 9) = List.ofFn (mrounds X 2) ∧ a + 10 ∉ σ.live ∧
        σ.used + 2 * n + 1 < 2 ^ w ∧ 4 * (n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => τ.arr (a + 10) = cellLog X ∧ τ.var (t + 9) = discBit X ∧ τ.inp = σ.inp ∧
        Ext (fun x => x = t + 9 ∨ win t 10 20 x) (· = a + 10) [a + 10] (2 * n + 1) σ τ)
      (fun _ => 30 * (n + 1)) := by
  rintro k Q σ hQ ⟨hn, h1, h8, h9, hl, hcap, hw⟩ - hk
  have hk' := hk not_false
  rw [logCells]
  wp_simp [hn, h1]
  refine ⟨by omega, by omega, by omega, by omega, hl, by omega, ?_⟩
  set σ₁ := (((((σ.setVar (t + 10) (n + n)).setVar (t + 10) (n + n + 1)).setVar (t + 18)
    (n + 1)).setVar (t + 17) 0).setVar (t + 9) 1).alloc (a + 10) (n + n + 1) with hσ₁
  have e₀ : Ext (fun x => x = t + 9 ∨ win t 10 20 x) (· = a + 10) [a + 10] (2 * n + 1) σ σ₁ :=
    { var := fun x hx => by
        simp only [win] at hx
        simp [hσ₁, show x ≠ t + 10 by omega, show x ≠ t + 18 by omega,
          show x ≠ t + 17 by omega, show x ≠ t + 9 by omega]
      arr := fun B hB => by simp [hσ₁, show B ≠ a + 10 from hB]
      live := by simp [hσ₁]
      used := by
        rw [hσ₁, HState.used_alloc _ (by simpa using hl)]
        simp only [HState.used_setVar]
        ring
      out := by simp [hσ₁]
      tape := by simp [hσ₁]
      head := by simp [hσ₁] }
  have v₁ : ∀ x, ¬ (x = t + 9 ∨ win t 10 20 x) → σ₁.var x = σ.var x := e₀.var
  have hn₁ : σ₁.var t = n := by rw [v₁ t (by simp [win])]; exact hn
  have h1₁ : σ₁.var (t + 4) = 1 := by rw [v₁ _ (by simp [win])]; exact h1
  have h18₁ : σ₁.var (t + 18) = n + 1 := by simp [hσ₁]
  have h9₁ : σ₁.var (t + 9) = 1 := by simp [hσ₁]
  have h17₁ : σ₁.var (t + 17) = 0 := by simp [hσ₁]
  have h8₁ : σ₁.arr (a + 8) = List.ofFn (mrounds X 1) := by
    rw [e₀.arr _ (by simp)]; exact h8
  have h9a₁ : σ₁.arr (a + 9) = List.ofFn (mrounds X 2) := by
    rw [e₀.arr _ (by simp)]; exact h9
  have hL₁ : σ₁.arr (a + 10) = tab (2 * n + 1) fun _ => 0 := by
    simp [hσ₁, replicate_eq_tab, show n + n + 1 = 2 * n + 1 by ring]
  -- the cells after round one
  refine (countLoop_wp (o := 1) (c := mrounds X 1) hn₁ h1₁ h8₁ (by omega) h1₁ (by omega) hL₁
    (fun v => by have := mrounds_lt X 1 v; omega) (by omega) (fun j _ => by omega)
    (by omega)).mono fun c₁ τ₁ ⟨hc₁, hL₂, e₁, i₁⟩ => ?_
  have hn₂ : τ₁.var t = n := by rw [e₁.var _ (by simp [win])]; exact hn₁
  have h1₂ : τ₁.var (t + 4) = 1 := by rw [e₁.var _ (by simp [win])]; exact h1₁
  have h18₂ : τ₁.var (t + 18) = n + 1 := by rw [e₁.var _ (by simp [win])]; exact h18₁
  have h9a₂ : τ₁.arr (a + 9) = List.ofFn (mrounds X 2) := by
    rw [e₁.arr _ (by simp)]; exact h9a₁
  have hL₂' : τ₁.arr (a + 10) = tab (2 * n + 1) fun j =>
      if 1 ≤ j then cellCount (mrounds X 1) (j - 1) else 0 := by
    rw [hL₂]; exact tab_congr fun j _ => Nat.zero_add _
  -- the cells after round two
  refine (countLoop_wp (o := n + 1) (c := mrounds X 2) hn₂ h1₂ h9a₂ (by omega) h18₂ (by omega)
    hL₂' (fun v => by have := mrounds_lt X 2 v; omega) (by omega)
    (fun j _ => by have := cellCount_le (mrounds X 1) (j - 1); split_ifs <;> omega)
    (by omega)).mono fun c₂ τ₂ ⟨hc₂, hL₃, e₂, i₂⟩ => ?_
  have hn₃ : τ₂.var t = n := by rw [e₂.var _ (by simp [win])]; exact hn₂
  have h1₃ : τ₂.var (t + 4) = 1 := by rw [e₂.var _ (by simp [win])]; exact h1₂
  have h18₃ : τ₂.var (t + 18) = n + 1 := by rw [e₂.var _ (by simp [win])]; exact h18₂
  have h9₃ : τ₂.var (t + 9) = 1 := by
    rw [e₂.var _ (by simp [win]), e₁.var _ (by simp [win])]; exact h9₁
  -- the discreteness bit
  refine (discLoop_wp (c := mrounds X 2) hn₃ h1₃ h18₃ h9₃ hL₃ (fun i hi => ?_)
    (by omega)).mono fun c₃ τ₃ ⟨hc₃, hd₃, e₃, i₃⟩ => ?_
  · simp only [show 1 ≤ i + (n + 1) by omega, show n + 1 ≤ i + (n + 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel, cellCount_eq_zero (mrounds_lt X 1) (show n ≤ i + (n + 1) - 1 by omega),
      Nat.zero_add]
  have h17₃ : τ₃.var (t + 17) = 0 := by
    rw [e₃.var _ (by simp [win]), e₂.var _ (by simp [win]), e₁.var _ (by simp [win])]
    exact h17₁
  have hL₄ : τ₃.arr (a + 10) = τ₂.arr (a + 10) := e₃.arr _ id
  rw [h17₃, hL₄, hL₃, length_tab, hd₃]
  refine ⟨by omega, ?_⟩
  set τ := τ₃.setArr (a + 10) ((tab (2 * n + 1) fun j =>
    (if 1 ≤ j then cellCount (mrounds X 1) (j - 1) else 0) +
      if n + 1 ≤ j then cellCount (mrounds X 2) (j - (n + 1)) else 0).set 0
    (if ∀ i < n, cellCount (mrounds X 2) i ≤ 1 then 1 else 0)) with hτ
  have hlog : τ.arr (a + 10) = cellLog X := by
    simp only [hτ, HState.setArr_arr, ↓reduceIte]
    rw [set_tab_log _ (mrounds_lt X 1), cellLog, discBit_eq_cellCount]
  have e : Ext (fun x => x = t + 9 ∨ win t 10 20 x) (· = a + 10) [a + 10] (2 * n + 1) σ τ :=
    { var := fun x hx => by
        simp only [win] at hx
        rw [hτ, HState.setArr_var, e₃.var _ (by simp only [win]; omega),
          e₂.var _ (by simp only [win]; omega), e₁.var _ (by simp only [win]; omega)]
        exact e₀.var x (by simp only [win]; omega)
      arr := fun B hB => by
        simp only [hτ, HState.setArr_arr, show B ≠ a + 10 from hB, ↓reduceIte]
        rw [e₃.arr B not_false, e₂.arr B hB, e₁.arr B hB, e₀.arr B hB]
      live := by
        simp only [hτ, HState.setArr_live, e₃.live, e₂.live, e₁.live, e₀.live, List.nil_append]
      used := by
        rw [hτ, HState.used_setArr _ (by rw [List.length_set, hL₄, hL₃]), e₃.used, e₂.used,
          e₁.used, e₀.used, Nat.add_zero, Nat.add_zero, Nat.add_zero]
      out := by rw [hτ, HState.setArr_out, e₃.out, e₂.out, e₁.out, e₀.out]
      tape := by rw [hτ, HState.setArr_tape, e₃.tape, e₂.tape, e₁.tape, e₀.tape]
      head := by rw [hτ, HState.setArr_head, e₃.head, e₂.head, e₁.head, e₀.head] }
  refine (hk' τ ⟨hlog, ?_, ?_, e⟩).mono fun c τ' h => hQ _ _ _ (by beta_reduce; omega) h
  · rw [hτ, HState.setArr_var, hd₃, discBit_eq_cellCount]
  · rw [hτ, HState.setArr_inp, i₃, i₂, i₁]
    simp [hσ₁]

theorem logCells_spec : LogCellsSpec := logCells_runs

end GraphLinear.Pilot
