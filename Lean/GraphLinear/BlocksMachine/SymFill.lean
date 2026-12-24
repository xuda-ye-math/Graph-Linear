import GraphLinear.BlocksMachine.Code

/-!
# The output passes of the symmetrization

After the radix sort, the rows form is written by two passes: `symOffs v C OFF'` writes the
offsets `0, C[0], …, C[u - 1]` (the ends of the row blocks of the sort) into `OFF'`, in
`6 u + 4` operations (`symOffs_wp`), and `symAdj v OUT COL ADJ'` writes the columns
`COL[OUT[j]]`, `j < n`, in the sorted order `OUT` into `ADJ'`, in `6 n + 3` operations
(`symAdj_wp`).
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-- `OFF'[0] := 0` and `OFF'[x + 1] := C[x]` for `x < u` (`u` in `v`, zero in `v + 47`, one in
`v + 41`; variables `v + 40, …, v + 44`). -/
def symOffs (v C OFF' : ℕ) : Stmt :=
  .seq (.store OFF' (v + 47) (v + 47)) <|
    forLoop (v + 40) v (v + 42) (v + 41) <|
      .seq (.load (v + 43) C (v + 40)) <| .seq (.alu .add (v + 44) (v + 40) (v + 41))
        (.store OFF' (v + 44) (v + 43))

/-- `ADJ'[j] := COL[OUT[j]]` for `j < n` (`n` in `v + 50`, one in `v + 41`; variables
`v + 40, …, v + 44`). -/
def symAdj (v OUT COL ADJ' : ℕ) : Stmt :=
  forLoop (v + 40) (v + 50) (v + 42) (v + 41) <|
    .seq (.load (v + 43) OUT (v + 40)) <| .seq (.load (v + 44) COL (v + 43))
      (.store ADJ' (v + 40) (v + 44))

open Code in
/-- **The offsets pass**: from the table `C = tab u g`, the prefix `0, g 0, …, g (u - 1)` of
`OFF'`, in at most `6 u + 4` operations. -/
theorem symOffs_wp {w v C OFF' u : ℕ} {g : ℕ → ℕ} {σ : HState} (hu : σ.var v = u)
    (h1 : σ.var (v + 41) = 1) (h0 : σ.var (v + 47) = 0) (hC : σ.arr C = tab u g)
    (hO : u + 1 ≤ (σ.arr OFF').length) (hCO : C ≠ OFF') (hw : u + 1 < 2 ^ w) :
    WP w (symOffs v C OFF') (fun k τ => k ≤ 6 * u + 4 ∧ (0 :: tab u g) <+: τ.arr OFF' ∧
      Fr (win v 40 200) (· = OFF') σ τ) σ := by
  unfold symOffs
  rw [wp_seq, wp_store]
  refine ⟨by rw [h0]; omega, ?_⟩
  have f1 : Fr (win v 40 200) (· = OFF') σ
      (σ.setArr OFF' ((σ.arr OFF').set (σ.var (v + 47)) (σ.var (v + 47)))) :=
    fr_set (W := win v 40 200) (B := (· = OFF')) (Fr.refl σ) rfl _ _
  refine forLoop_wp_const u (fun k ρ => (ρ.arr OFF').take (k + 1) =
      (0 :: tab u g).take (k + 1) ∧ Fr (win v 40 200) (· = OFF') σ ρ) 3 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [Stmt.Assigns]) (by simp [hu]) (by simp [h1]) hw ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b⟩
    exact ⟨a, b.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨a, b⟩
    exact ⟨a, b.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · refine ⟨?_, f1⟩
    obtain ⟨a, l, hl⟩ : ∃ a l, σ.arr OFF' = a :: l := by
      cases h : σ.arr OFF' with
      | nil => rw [h] at hO; simp at hO
      | cons a l => exact ⟨a, l, rfl⟩
    simp [hl, h0]
  · rintro k ρ hk ⟨h1', h2⟩ hi hlim hone
    have hCρ : ρ.arr C = σ.arr C := h2.arr C hCO
    have hl : (ρ.arr OFF').length = (σ.arr OFF').length := h2.len OFF'
    wp_simp [hi, hone, hCρ, hC, getD_tab _ hk]
    refine ⟨by simp; omega, by omega, by rw [hl]; omega, by omega, ?_⟩
    refine ⟨take_succ_set (by rw [hl]; omega) (by simp [getElem?_tab _ hk]) h1', ?_⟩
    exact fr_set ((h2.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
      (Fr.setVar _ (by simp only [win]; omega) _)) rfl _ _
  · rintro c ρ hc ⟨h1', h2⟩ - - - -
    refine ⟨by omega, ?_, h2⟩
    rw [List.prefix_iff_eq_take]
    have e : (0 :: tab u g).length = u + 1 := by simp
    rw [e, h1', List.take_of_length_le (by rw [e])]

open Code in
/-- **The entries pass**: from the order `o` (`n` indices of `COL`) in `OUT`, the prefix
`COL[o[0]], …, COL[o[n - 1]]` of `ADJ'`, in at most `6 n + 3` operations; the count stays in
`v + 50` and the constant one in `v + 41`. -/
theorem symAdj_wp {w v OUT COL ADJ' n : ℕ} {o L : List ℕ} {σ : HState}
    (hn : σ.var (v + 50) = n) (h1 : σ.var (v + 41) = 1) (hO : σ.arr OUT = o)
    (hon : o.length = n) (hL : σ.arr COL = L) (hoL : ∀ i ∈ o, i < L.length)
    (hA : n ≤ (σ.arr ADJ').length) (hOA : OUT ≠ ADJ') (hCA : COL ≠ ADJ')
    (hw : n + 1 < 2 ^ w) :
    WP w (symAdj v OUT COL ADJ') (fun k τ => k ≤ 6 * n + 3 ∧ τ.var (v + 50) = n ∧
      τ.var (v + 41) = 1 ∧ o.map (fun i => L[i]?.getD 0) <+: τ.arr ADJ' ∧
      Fr (win v 40 200) (· = ADJ') σ τ) σ := by
  unfold symAdj
  refine forLoop_wp_const n (fun k ρ => (ρ.arr ADJ').take k =
      (o.map fun i => L[i]?.getD 0).take k ∧ Fr (win v 40 200) (· = ADJ') σ ρ) 3 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    (by simp [Stmt.Assigns]) hn h1 hw ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b⟩
    exact ⟨a, b.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro k ρ x ⟨a, b⟩
    exact ⟨a, b.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp, Fr.refl σ⟩
  · rintro k ρ hk ⟨h1', h2⟩ hi hlim hone
    have hOρ : ρ.arr OUT = σ.arr OUT := h2.arr OUT hOA
    have hCρ : ρ.arr COL = σ.arr COL := h2.arr COL hCA
    have hl : (ρ.arr ADJ').length = (σ.arr ADJ').length := h2.len ADJ'
    have hk' : k < o.length := by omega
    have hok : o[k]?.getD 0 = o[k] := by simp [List.getElem?_eq_getElem hk']
    have hlt := hoL o[k] (List.getElem_mem hk')
    wp_simp [hi, hOρ, hCρ, hO, hL, hok]
    refine ⟨by omega, hlt, by rw [hl]; omega, le_rfl, ?_⟩
    refine ⟨take_succ_set (by rw [hl]; omega) (by simp [hk']) h1', ?_⟩
    exact fr_set ((h2.trans (Fr.setVar _ (by simp only [win]; omega) _)).trans
      (Fr.setVar _ (by simp only [win]; omega) _)) rfl _ _
  · rintro c ρ hc ⟨h1', h2⟩ - - hlim hone
    refine ⟨by omega, hlim, hone, ?_, h2⟩
    rw [List.prefix_iff_eq_take]
    have e : (o.map fun i => L[i]?.getD 0).length = n := by simp [hon]
    rw [e, h1', List.take_of_length_le (by rw [e])]

end GraphLinear.BlocksMachine
