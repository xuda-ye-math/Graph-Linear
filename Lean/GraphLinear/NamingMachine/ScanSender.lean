import GraphLinear.NamingMachine.ScanEntry

/-!
# The scan of the rows of the batch on the word RAM: one sender

Algorithm batches, `Send(S)`: the sender `x` at the position `s + k` of `QV` (the cell starts
at `s`): its row `off[x], …, off[x + 1] - 1` is scanned entry by entry and emits the incidences
`rowE R inU x i |R x|` (`sender_wp`); at most `17 deg x + 9` operations.
-/

namespace GraphLinear.NamingMachine.ScanPairs

open Finset Structured Routines GraphLinear.Refine PassBasics ScanLists
open scoped Classical

variable {w n : ℕ}

/-- **One sender**: its row, entry by entry. -/
theorem sender_wp {t a v d D s k i x : ℕ} {es : List (Fin n × Fin n)} {Y : Finset (Fin n)}
    {σ ρ : HState} {E : List (ℕ × ℕ)} (ht : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hda : a + 4 ≤ d ∨ d + 100 ≤ a) (hrows : Pilot.HasRows t a n (Incidence.vals es) σ)
    (hum : σ.arr (d + 23) = List.ofFn fun z : Fin n => if z ∈ Y then 1 else 0)
    (hl24 : (σ.arr (d + 24)).length = n) (hl30 : (σ.arr (d + 30)).length = D)
    (hl31 : (σ.arr (d + 31)).length = D) (hl32 : (σ.arr (d + 32)).length = D)
    (hw : D + 1 < 2 ^ w) (hwe : 2 * es.length + n + 1 < 2 ^ w)
    (hS : SAt v d n σ E ρ) (h47 : ρ.var (v + 47) = s) (h51 : ρ.var (v + 51) = k)
    (h46 : ρ.var (v + 46) = i) (hone : ρ.var (t + 4) = 1)
    (hqvl : s + k < (σ.arr (d + 25)).length) (hqv : (σ.arr (d + 25))[s + k]?.getD 0 = x)
    (hx : x < n) (hsk : s + k < 2 ^ w) (hED : E.length + (rowsOf es x).length ≤ D) :
    WP w (spSender t a v d) (fun c ρ' => c ≤ 17 * (rowsOf es x).length + 9 ∧
      SAt v d n σ (E ++ rowE (rowsOf es) (inSet Y) x i (rowsOf es x).length) ρ' ∧
      ρ'.var (v + 47) = s ∧ ρ'.var (v + 46) = i) ρ := by
  set H := Incidence.half (Incidence.vals es) with hH
  have hoff : ρ.arr (a + 3) = tab (n + 1) (Incidence.off H) := by
    rw [hS.arr _ (by omega) (by omega) (by omega) (by omega)]
    exact hrows.offs
  have h25 : ρ.arr (d + 25) = σ.arr (d + 25) := hS.arr _ (by omega) (by omega) (by omega)
    (by omega)
  have g0 : (tab (n + 1) (Incidence.off H))[x]?.getD 0 = Incidence.off H x :=
    getD_tab _ (by omega)
  have g1 : (tab (n + 1) (Incidence.off H))[x + 1]?.getD 0 = Incidence.off H (x + 1) :=
    getD_tab _ (by omega)
  have hle : Incidence.off H (x + 1) ≤ 2 * es.length := off_succ_le hx
  have hos := Incidence.off_succ H x
  have hdeg : Incidence.off H (x + 1) - Incidence.off H x = (rowsOf es x).length := by
    rw [hos]; simp; rfl
  wp_simp [spSender, h47, h51, h25, hqvl, hqv, hoff, g0, g1, hone, hdeg,
    show t ≠ v + 49 by omega, show t ≠ v + 50 by omega]
  have hRl : (rowsOf es x).length ≤ D := by omega
  have hS₀ := (((((hS.setVar (x := v + 53) (by omega) (by omega) (s + k)).setVar (x := v + 53)
    (by omega) (by omega) x).setVar (x := v + 54) (by omega) (by omega)
    (Incidence.off H x)).setVar (x := v + 55) (by omega) (by omega) (x + 1)).setVar
    (x := v + 55) (by omega) (by omega) (Incidence.off H (x + 1))).setVar (x := v + 55)
    (by omega) (by omega) (rowsOf es x).length
  refine ⟨by omega, by simp; omega, by omega, by simp; omega, by omega, ?_⟩
  refine forLoop_wp_const (rowsOf es x).length (fun r ρ' =>
      SAt v d n σ (E ++ rowE (rowsOf es) (inSet Y) x i r) ρ' ∧
      ρ'.var (v + 54) = Incidence.off H x ∧ ρ'.var (v + 46) = i ∧ ρ'.var (v + 47) = s) 14
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [spEntry, spUsed, spNew, Stmt.Assigns])
    (by simp [spEntry, spUsed, spNew, Stmt.Assigns])
    (by simp [spEntry, spUsed, spNew, Stmt.Assigns]; omega)
    (by simp) (by simp [show t ≠ v + 49 by omega, show t ≠ v + 50 by omega,
      show t ≠ v + 51 by omega, hone]) (by omega)
    (fun r ρ' y ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2],
      by simp [h3], by simp [h4]⟩)
    (fun r ρ' y ⟨h1, h2, h3, h4⟩ => ⟨h1.setVar (by omega) (by omega) y, by simp [h2],
      by simp [h3], by simp [h4]⟩)
    ⟨by simpa [rowE_zero] using hS₀, by simp, by simp [h46], by simp [h47]⟩
    (fun r ρ' hr ⟨h1, h2, h3, h4⟩ hrv _ hone' => ?_)
    (fun c ρ' hc ⟨h1, _, h3, h4⟩ _ _ _ _ => ⟨by omega, h1, h4, h3⟩)
  have hrl := length_rowE_le (R := rowsOf es) (inU := inSet Y) x i r
  refine (entry_wp ht hda hrows hum hl24 hl30 hl31 hl32 hw (by omega) h1 hx hr h2 hrv h3 hone'
    (by rw [List.length_append]; omega)).mono fun c ρ'' ⟨hc, hS', hK⟩ => ⟨hc, ?_,
      by rw [hK _ (by omega) (by omega) (by omega) (by omega), h2],
      by rw [hK _ (by omega) (by omega) (by omega) (by omega), h3],
      by rw [hK _ (by omega) (by omega) (by omega) (by omega), h4]⟩
  rwa [rowE_succ x i hr, ← List.append_assoc]

end GraphLinear.NamingMachine.ScanPairs
