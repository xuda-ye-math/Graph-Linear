import GraphLinear.PhasesMachine.PieceRows

/-!
# The rows of a compressed matrix on the word RAM: the pass over the rows

`compRows v OFF ADJ REN NOFF NADJ` runs over the rows `x < u` of a compact matrix `M` in the
rows form `OFF`, `ADJ`; for a point of the selected set `K` (`REN[x] ≠ 0`, the table
`renN K`) it appends its restricted row (`crowInner`) to `NADJ` and writes the end of the new
row into `NOFF[REN[x]]`. The result is the rows form of `compressMat M K` in the zeroed array
`NOFF` and the array `NADJ`, with its number of ones in `v + 1203`, in at most
`13 u + 10 h + 3` operations (`compRows_wp`). Variables `v + 1260, …, v + 1272` and `v + 1203`.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- One point of the pass (the point in `v + 1260`). -/
def crowBody (v OFF ADJ REN NOFF NADJ : ℕ) : Stmt :=
  .seq (.load (v + 1262) REN (v + 1260)) <|
  .ite (v + 1262) (.seq (.load (v + 1263) OFF (v + 1260)) <|
      .seq (.alu .add (v + 1264) (v + 1260) (v + 204)) <|
      .seq (.load (v + 1265) OFF (v + 1264)) <|
      .seq (.alu .sub (v + 1266) (v + 1265) (v + 1263)) <|
      .seq (crowInner v ADJ REN NADJ) (.store NOFF (v + 1262) (v + 1203))) .skip

/-- The pass over the rows `x < u` (`u` in `v + 1000`). -/
def compRows (v OFF ADJ REN NOFF NADJ : ℕ) : Stmt :=
  forLoop (v + 1260) (v + 1000) (v + 1261) (v + 204) (crowBody v OFF ADJ REN NOFF NADJ)

namespace PieceRowsPass

theorem offs_le (ls : List (List ℕ)) (i : ℕ) : offs ls i ≤ ls.flatten.length := by
  rw [offs, List.length_flatten]
  exact List.Sublist.sum_le_sum (List.take_sublist _ _) fun _ _ => Nat.zero_le _

theorem tab_offs_succ (l : List (List ℕ)) (L : List ℕ) :
    tab (l.length + 2) (offs (l ++ [L])) =
      tab (l.length + 1) (offs l) ++ [(l ++ [L]).flatten.length] := by
  rw [tab_succ, tab_congr fun i hi => PieceRows.offs_append l [L] (by omega)]
  congr 2
  rw [← offs_length]
  simp

theorem assigns_crowBody {v OFF ADJ REN NOFF NADJ x : ℕ}
    (h : (crowBody v OFF ADJ REN NOFF NADJ).Assigns x) :
    x = v + 1203 ∨ v + 1262 ≤ x ∧ x ≤ v + 1272 := by
  simp [crowBody, crowInner, forLoop, Stmt.Assigns] at h
  omega

end PieceRowsPass

open PieceRows PieceRowsPass in
/-- **The restricted rows.** From the rows form of `M` and the table `renN K` in `REN`, the pass
writes the rows form of `compressMat M K` into the zeroed array `NOFF` (`#K + 1` cells) and the
array `NADJ` (at least `h` cells) and its number of ones into `v + 1203`, in at most
`13 u + 10 h + 3` operations. -/
theorem compRows_wp {w v OFF ADJ REN NOFF NADJ u : ℕ} {M : Mat u} {K : Finset (Fin u)}
    {σ : HState} (hu : σ.var (v + 1000) = u) (h1 : σ.var (v + 204) = 1)
    (h0 : σ.var (v + 1203) = 0) (hrows : RowsAt M OFF ADJ σ) (hren : σ.arr REN = tab u (renN K))
    (hnoff : σ.arr NOFF = List.replicate (#K + 1) 0)
    (hnadj : onesOn M univ ≤ (σ.arr NADJ).length) (hNN : NOFF ≠ NADJ)
    (hO : NOFF ≠ OFF ∧ NOFF ≠ ADJ ∧ NOFF ≠ REN) (hA : NADJ ≠ OFF ∧ NADJ ≠ ADJ ∧ NADJ ≠ REN)
    (hw : u + onesOn M univ + 1 < 2 ^ w) :
    WP w (compRows v OFF ADJ REN NOFF NADJ) (fun k τ =>
      k ≤ 13 * u + 10 * onesOn M univ + 3 ∧ RowsAt (compressMat M K rfl) NOFF NADJ τ ∧
      τ.var (v + 1203) = onesOn (compressMat M K rfl) univ ∧
      Fr (fun x => x = v + 1203 ∨ v + 1260 ≤ x ∧ x < v + 1273)
        (fun A => A = NOFF ∨ A = NADJ) σ τ) σ := by
  have hfl : (rowsOf M).flatten.length = onesOn M univ := length_flatten_rowsOf M
  have nB : ∀ A, A ≠ NOFF → A ≠ NADJ → ¬ (A = NOFF ∨ A = NADJ) := fun A h h' e => by tauto
  refine forLoop_wp (u) (fun k ρ =>
      ρ.var (v + 1203) = (newRows M K k).flatten.length ∧
      (newRows M K k).flatten <+: ρ.arr NADJ ∧
      (newRows M K k).flatten.length ≤ offs (rowsOf M) k ∧
      tab ((newRows M K k).length + 1) (offs (newRows M K k)) <+: ρ.arr NOFF ∧
      Fr (fun x => x = v + 1203 ∨ v + 1260 ≤ x ∧ x < v + 1273)
        (fun A => A = NOFF ∨ A = NADJ) σ ρ) (fun k => 10 * (rowN M k).length + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by have := assigns_crowBody h; omega) (fun h => by have := assigns_crowBody h; omega)
    (fun h => by have := assigns_crowBody h; omega) hu h1 (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b, b', c, f⟩
    exact ⟨by simpa using a, b, b', c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · rintro k ρ x ⟨a, b, b', c, f⟩
    exact ⟨by simpa using a, b, b', c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · refine ⟨by simp [h0, newRows], by simp [newRows], by simp [newRows], ?_, Fr.refl σ⟩
    rw [hnoff]
    simp only [newRows, List.range_zero, List.filter_nil, List.map_nil, List.length_nil,
      Nat.zero_add]
    exact ⟨List.replicate #K 0, by simp [tab, offs, List.replicate_succ]⟩
  · rintro k ρ hk ⟨hv', hW', hb, hN', hf⟩ hi hlim hone
    have aO : ρ.arr OFF = σ.arr OFF := hf.arr _ (nB _ (Ne.symm hO.1) (Ne.symm hA.1))
    have aA : ρ.arr ADJ = σ.arr ADJ := hf.arr _ (nB _ (Ne.symm hO.2.1) (Ne.symm hA.2.1))
    have aR : ρ.arr REN = σ.arr REN := hf.arr _ (nB _ (Ne.symm hO.2.2) (Ne.symm hA.2.2))
    have lN : (ρ.arr NOFF).length = #K + 1 := by rw [hf.len, hnoff]; simp
    have lA : onesOn M univ ≤ (ρ.arr NADJ).length := by rw [hf.len]; exact hnadj
    have hrows' : RowsAt M OFF ADJ ρ := hrows.of_eq aO aA
    obtain ⟨l1, g0, g1, gadj⟩ := rows_read hrows' hk
    have hRl : (ρ.arr REN).length = u := by rw [aR, hren]; simp
    have gR : (ρ.arr REN)[k]?.getD 0 = renN K k := by rw [aR, hren]; exact getD_ren K hk
    have hoffu : offs (rowsOf M) (k + 1) ≤ onesOn M univ := hfl ▸ offs_le _ _
    have hoffs := offs_succ (ls := rowsOf M) (i := k) (by simpa using hk)
    rw [len_rowsOf] at hoffs
    unfold crowBody
    wp_simp [hi, gR, g0, g1, hone]
    by_cases hm : k ∈ K.image Fin.val
    · have hr : renN K k = rankIn K k + 1 := by simp [renN, hm]
      have hrk := PieceSel.rankIn_lt_card K hm
      simp only [hr, Nat.add_one_ne_zero, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      have hf₁ : Fr (fun x => x = v + 1203 ∨ v + 1260 ≤ x ∧ x < v + 1273)
          (fun A => A = NOFF ∨ A = NADJ) σ
          (((((ρ.setVar (v + 1262) (rankIn K k + 1)).setVar (v + 1263) (offs (rowsOf M) k)).setVar
            (v + 1264) (k + 1)).setVar (v + 1265) (offs (rowsOf M) k + (rowN M k).length)).setVar
            (v + 1266) (offs (rowsOf M) k + (rowN M k).length - offs (rowsOf M) k)) :=
        PieceSel.fr_step hf (fun x hx => by
          simp only [HState.setVar_apply]
          split_ifs <;> first | rfl | omega) (fun A _ => rfl) (fun A => rfl) (by simp) (by simp)
          (by simp) (by simp) (by simp)
      refine (crowInner_wp (K := K) (L := rowN M k) (W := (newRows M K k).flatten)
        (s := offs (rowsOf M) k) (by simp) (by simp) (by simp [hone]) (by simp [hv'])
        (by simpa using hW') hb (fun j hj => by simpa using gadj j hj)
        (fun y hy => lt_of_mem_rowN hy) (by simp [aR, hren]) (by simp; omega) (by omega)
        (by omega) hA.2.1 hA.2.2).mono fun c τ ⟨hc, tv, tW, tb, tf⟩ => ?_
      have t62 : τ.var (v + 1262) = rankIn K k + 1 := by rw [tf.var _ (by omega)]; simp
      have tN : τ.arr NOFF = ρ.arr NOFF := by rw [tf.arr _ hNN]; simp
      have e : newRows M K (k + 1) = newRows M K k ++ [cRow K (rowN M k)] := by
        rw [newRows_succ]; simp only [hm, ↓reduceIte]
      have hl := length_newRows M K k
      rw [e, t62, tN]
      simp only [List.flatten_append, List.flatten_singleton, List.length_append,
        List.length_singleton, Ne.symm hNN, ↓reduceIte]
      refine ⟨by omega, by omega, by simpa using tv, tW, by rw [hoffs]; simpa using tb, ?_, ?_⟩
      · rw [show (newRows M K k).length + 1 + 1 = (newRows M K k).length + 2 by omega,
          tab_offs_succ, List.flatten_append, List.flatten_singleton, tv]
        exact SymPass.prefix_set hN' (by simp [hl]) (by omega)
      · exact (hf₁.trans (tf.mono (fun x h => by omega) fun A h => Or.inr h)).trans
          (SymPass.fr_setArr (Or.inl rfl) _ (by simp [tN]))
    · have hr : renN K k = 0 := by simp [renN, hm]
      simp only [hr, ↓reduceIte]
      have e : newRows M K (k + 1) = newRows M K k := by
        rw [newRows_succ]; simp only [hm, ↓reduceIte, List.append_nil]
      rw [e]
      exact ⟨by omega, by omega, hv', hW', by omega, hN',
        hf.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · rintro c ρ hc ⟨hv', hW', -, hN', hf⟩ - - - -
    rw [newRows_eq M K rfl] at hv' hW' hN'
    refine ⟨?_, ⟨by simpa using hN', hW'⟩, by rw [hv', length_flatten_rowsOf], hf⟩
    have e : ∑ k ∈ Finset.range u, (10 * (rowN M k).length + 10 + 3) =
        10 * onesOn M univ + 13 * u := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_length_rowN]
      simp [Nat.mul_comm]
      omega
    omega

end GraphLinear.PhasesMachine
