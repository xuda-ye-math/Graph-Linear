import GraphLinear.NamingMachine.CellScan

/-!
# The scans of the prefix on the word RAM

The two scans of the current cells made by `Prefix(Q, h, r)` (Algorithm batches, `prefixL`):

* `supLoop_wp`: the supply, the number of vertices in the eligible cells (`2^r |C| ≤ N`), in
  `11 nq + 3` operations;
* `cutLoop_wp`: the number `cutL N (2^h) r ls 0` of cells scanned by the prefix, with the size and
  the number of the eligible cells among them, in `17 nq + 3` operations. The scan stops at the
  first eligible cell before which the eligible cells already hold `N / 2^h` vertices; the stop
  flag `v + 56` makes the remaining rounds empty.

The scans keep `N` in `v + 20`, `2^r` in `v + 38` and `2^h` in `v + 46`.
-/

namespace GraphLinear.NamingMachine

open Structured Routines CellScan

variable {n : ℕ} {w : ℕ}

/-- One round of the scan of the supply: the size of the cell into `v + 53`, added to the
supply in `v + 47` when `2^r |C| ≤ N`. -/
def supBody (v d : ℕ) : Stmt :=
  .seq (cellSize v d) <| .seq (.alu .mul (v + 54) (v + 38) (v + 53)) <|
    .seq (.alu .lt (v + 55) (v + 20) (v + 54))
      (.ite (v + 55) .skip (.alu .add (v + 47) (v + 47) (v + 53)))

/-- The scan of the supply over the current cells. -/
def supLoop (v d : ℕ) : Stmt := forLoop (v + 48) (v + 25) (v + 49) (v + 57) (supBody v d)

/-- One round of the scan of the cut: nothing once the stop flag `v + 56` is set; otherwise the
size of the cell; a cell that is not eligible is passed; before an eligible cell the scan stops
if `N ≤ 2^h acc` for the size `acc` (in `v + 36`) of the eligible cells passed, and otherwise
the cell is added (`v + 36`, the number of eligible cells in `v + 37`). The number of cells
passed is in `v + 35`. -/
def cutBody (v d : ℕ) : Stmt :=
  .ite (v + 56) .skip <|
    .seq (cellSize v d) <| .seq (.alu .mul (v + 54) (v + 38) (v + 53)) <|
    .seq (.alu .lt (v + 55) (v + 20) (v + 54)) <|
    .ite (v + 55) (.alu .add (v + 35) (v + 35) (v + 57)) <|
      .seq (.alu .mul (v + 54) (v + 46) (v + 36)) <| .seq (.alu .lt (v + 55) (v + 54) (v + 20)) <|
      .ite (v + 55)
        (.seq (.alu .add (v + 36) (v + 36) (v + 53)) <|
          .seq (.alu .add (v + 37) (v + 37) (v + 57)) (.alu .add (v + 35) (v + 35) (v + 57)))
        (.const (v + 56) 1)

/-- The scan of the cut over the current cells. -/
def cutLoop (v d : ℕ) : Stmt := forLoop (v + 48) (v + 25) (v + 49) (v + 57) (cutBody v d)

/-- **The scan of the supply.** With the offsets of the cells `ls` at the start of `QO`, `N`,
`2^r ≤ n` and `0` in `v + 20`, `v + 38`, `v + 47`, the scan leaves the supply
`|⋃ eligibleL N r ls|` in `v + 47`, in `11 |ls| + 3` operations. -/
theorem supLoop_wp {v d N r : ℕ} {ls : CellsL n} {σ : HState}
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hnq : σ.var (v + 25) = ls.length) (h1 : σ.var (v + 57) = 1) (hN : σ.var (v + 20) = N)
    (hpr : σ.var (v + 38) = 2 ^ r) (h0 : σ.var (v + 47) = 0) (hw : ls.length + 1 < 2 ^ w)
    (hfl : ls.flatten.length ≤ n) (hrn : 2 ^ r ≤ n) (hnn : n * n + n < 2 ^ w) :
    WP w (supLoop v d) (fun c τ => c ≤ 11 * ls.length + 3 ∧
      τ.var (v + 47) = (eligibleL N r ls).flatten.length) σ := by
  refine forLoop_wp_const ls.length (fun k ρ => ρ.arr (d + 26) = σ.arr (d + 26) ∧
      ρ.var (v + 20) = N ∧ ρ.var (v + 38) = 2 ^ r ∧
      ρ.var (v + 47) = (eligibleL N r (ls.take k)).flatten.length) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [supBody, cellSize, Stmt.Assigns]) (by simp [supBody, cellSize, Stmt.Assigns])
    (by simp [supBody, cellSize, Stmt.Assigns]) hnq h1 hw
    (fun k ρ x ⟨h₁, h₂, h₃, h₄⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃,
      by simpa using h₄⟩)
    (fun k ρ x ⟨h₁, h₂, h₃, h₄⟩ => ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃,
      by simpa using h₄⟩)
    ⟨rfl, hN, hpr, by simp [h0, eligibleL]⟩ (fun k ρ hk ⟨ha, hN', hpr', hs⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, _, hs⟩ _ _ _ _ => ⟨by omega, by rw [hs, List.take_of_length_le le_rfl]⟩)
  have hq' : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls) := by
    rw [ha]; exact hqo
  have hC := length_le_flatten hk
  have hE := length_eligibleL_le N r (k + 1) ls
  rw [eligibleL_take_succ N r hk] at hE
  have hm : 2 ^ r * ls[k].length ≤ n * n := Nat.mul_le_mul hrn (by omega)
  rw [supBody, wp_seq]
  refine cellSize_wp hq' hk hi hone hw (by omega) ?_
  wp_simp [hN', hpr', hs]
  rw [eligibleL_take_succ N r hk]
  by_cases hb : 2 ^ r * ls[k].length ≤ N
  · rw [ite_eq_right (by omega : ¬ N < 2 ^ r * ls[k].length), ite_eq_left rfl]
    simp only [hb, ↓reduceIte, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append] at hE ⊢
    exact ⟨by omega, by omega, by omega, le_rfl, ha, by simp⟩
  · rw [ite_eq_left (by omega : N < 2 ^ r * ls[k].length), ite_eq_right one_ne_zero]
    simp only [hb, ↓reduceIte, List.append_nil]
    exact ⟨by omega, by omega, by omega, ha, by simp⟩

/-- **The scan of the cut.** With the offsets of the cells `ls` at the start of `QO`, `N`,
`2^r ≤ n`, `2^h ≤ n` in `v + 20`, `v + 38`, `v + 46` and `0` in `v + 35, …, v + 37` and in the
stop flag `v + 56`, the scan leaves the number `cutL N (2^h) r ls 0` of cells scanned by the
prefix in `v + 35`, and the size and the number of the eligible cells among them in `v + 36`,
`v + 37`, in `17 |ls| + 3` operations. -/
theorem cutLoop_wp {v d N h r : ℕ} {ls : CellsL n} {σ : HState}
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hnq : σ.var (v + 25) = ls.length) (h1 : σ.var (v + 57) = 1) (hN : σ.var (v + 20) = N)
    (hpr : σ.var (v + 38) = 2 ^ r) (hph : σ.var (v + 46) = 2 ^ h) (h35 : σ.var (v + 35) = 0)
    (h36 : σ.var (v + 36) = 0) (h37 : σ.var (v + 37) = 0) (h56 : σ.var (v + 56) = 0)
    (hw : ls.length + 1 < 2 ^ w) (hfl : ls.flatten.length ≤ n) (hrn : 2 ^ r ≤ n)
    (hhn : 2 ^ h ≤ n) (hnn : n * n + n < 2 ^ w) :
    WP w (cutLoop v d) (fun c τ => c ≤ 17 * ls.length + 3 ∧
      τ.var (v + 35) = cutL N (2 ^ h) r ls 0 ∧
      τ.var (v + 36) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).flatten.length ∧
      τ.var (v + 37) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).length) σ := by
  refine forLoop_wp_const ls.length (fun k ρ => ρ.arr (d + 26) = σ.arr (d + 26) ∧
      ρ.var (v + 20) = N ∧ ρ.var (v + 38) = 2 ^ r ∧ ρ.var (v + 46) = 2 ^ h ∧
      ((ρ.var (v + 56) = 0 ∧ ρ.var (v + 35) = k ∧
        cutL N (2 ^ h) r ls 0 =
          k + cutL N (2 ^ h) r (ls.drop k) (eligibleL N r (ls.take k)).flatten.length ∧
        ρ.var (v + 36) = (eligibleL N r (ls.take k)).flatten.length ∧
        ρ.var (v + 37) = (eligibleL N r (ls.take k)).length) ∨
      (ρ.var (v + 56) = 1 ∧ ρ.var (v + 35) = cutL N (2 ^ h) r ls 0 ∧
        ρ.var (v + 36) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).flatten.length ∧
        ρ.var (v + 37) = (eligibleL N r (ls.take (cutL N (2 ^ h) r ls 0))).length))) 14
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [cutBody, cellSize, Stmt.Assigns]) (by simp [cutBody, cellSize, Stmt.Assigns])
    (by simp [cutBody, cellSize, Stmt.Assigns]) hnq h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, hN, hpr, hph, Or.inl ⟨h56, h35, by simp [eligibleL], by simp [h36, eligibleL],
      by simp [h37, eligibleL]⟩⟩
    (fun k ρ hk ⟨ha, hN', hpr', hph', hP⟩ hi _ hone => ?_)
    (fun c ρ hc ⟨_, _, _, _, hP⟩ _ _ _ _ => ?_)
  · have hq' : (ρ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls) := by
      rw [ha]; exact hqo
    have hC := length_le_flatten hk
    have hE := length_eligibleL_le N r (k + 1) ls
    rw [eligibleL_take_succ N r hk] at hE
    have hct : (eligibleL N r (ls.take k)).length ≤ k :=
      List.filter_sublist.length_le.trans (by simp)
    rcases hP with ⟨h56', h35', hcut, h36', h37'⟩ | ⟨h56', h35', h36', h37'⟩
    · rw [cutBody, wp_ite, ite_eq_left h56', wp_seq]
      refine cellSize_wp hq' hk hi hone hw (by omega) ?_
      wp_simp [hN', hpr', hph', h35', h36', h37', hone, h56']
      have hcd := cutL_drop N (2 ^ h) r hk (eligibleL N r (ls.take k)).flatten.length
      have hm : 2 ^ r * ls[k].length ≤ n * n := Nat.mul_le_mul hrn (by omega)
      by_cases hb : 2 ^ r * ls[k].length ≤ N
      · have hs1 : (eligibleL N r (ls.take (k + 1))).flatten.length =
            (eligibleL N r (ls.take k)).flatten.length + ls[k].length := by
          rw [eligibleL_take_succ N r hk]; simp [hb]
        have hc1 : (eligibleL N r (ls.take (k + 1))).length =
            (eligibleL N r (ls.take k)).length + 1 := by
          rw [eligibleL_take_succ N r hk]; simp [hb]
        simp only [hb, ↓reduceIte, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.length_append] at hE
        have hA : 2 ^ h * (eligibleL N r (ls.take k)).flatten.length ≤ n * n :=
          Nat.mul_le_mul hhn (by omega)
        rw [ite_eq_right (by omega : ¬ N < 2 ^ r * ls[k].length), ite_eq_left rfl]
        by_cases hs : N ≤ 2 ^ h * (eligibleL N r (ls.take k)).flatten.length
        · rw [ite_eq_right (by omega :
            ¬ 2 ^ h * (eligibleL N r (ls.take k)).flatten.length < N), ite_eq_left rfl]
          have e : cutL N (2 ^ h) r ls 0 = k := by
            rw [hcut, hcd, ite_eq_left hb, ite_eq_left hs, Nat.add_zero]
          rw [e]
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ha,
            Or.inr (by simp)⟩
        · rw [ite_eq_left (by omega :
            2 ^ h * (eligibleL N r (ls.take k)).flatten.length < N), ite_eq_right one_ne_zero]
          have e : cutL N (2 ^ h) r ls 0 = k + 1 + cutL N (2 ^ h) r (ls.drop (k + 1))
              (eligibleL N r (ls.take (k + 1))).flatten.length := by
            rw [hcut, hcd, ite_eq_left hb, ite_eq_right hs, hs1]; omega
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            ha, Or.inl ⟨e, hs1.symm, hc1.symm⟩⟩
      · have hs1 : (eligibleL N r (ls.take (k + 1))).flatten.length =
            (eligibleL N r (ls.take k)).flatten.length := by
          rw [eligibleL_take_succ N r hk]; simp [hb]
        have hc1 : (eligibleL N r (ls.take (k + 1))).length =
            (eligibleL N r (ls.take k)).length := by
          rw [eligibleL_take_succ N r hk]; simp [hb]
        rw [ite_eq_left (by omega : N < 2 ^ r * ls[k].length), ite_eq_right one_ne_zero]
        have e : cutL N (2 ^ h) r ls 0 = k + 1 + cutL N (2 ^ h) r (ls.drop (k + 1))
            (eligibleL N r (ls.take (k + 1))).flatten.length := by
          rw [hcut, hcd, ite_eq_right hb, hs1]; omega
        exact ⟨by omega, by omega, by omega, by omega, ha, Or.inl ⟨e, hs1.symm, hc1.symm⟩⟩
    · rw [cutBody, wp_ite, ite_eq_right (by rw [h56']; exact one_ne_zero), wp_skip]
      exact ⟨by omega, ha, hN', hpr', hph', Or.inr ⟨h56', h35', h36', h37'⟩⟩
  · rcases hP with ⟨_, h35', hcut, h36', h37'⟩ | ⟨_, h35', h36', h37'⟩
    · have e : cutL N (2 ^ h) r ls 0 = ls.length := by rw [hcut, List.drop_length]; rfl
      exact ⟨by omega, by rw [h35', e], by rw [h36', e], by rw [h37', e]⟩
    · exact ⟨by omega, h35', h36', h37'⟩

end GraphLinear.NamingMachine
