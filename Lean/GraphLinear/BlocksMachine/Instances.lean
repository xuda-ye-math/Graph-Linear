import GraphLinear.BlocksMachine.RoundRun
import GraphLinear.BlocksMachine.BlockStage
import GraphLinear.BlocksMachine.SymStage
import GraphLinear.BlocksMachine.ThinStage
import GraphLinear.BlocksMachine.CutStage

/-!
# The machine of the operations on blocks

The concrete routines `procs` (one counting round on rows `roundStage`, one block change
`blockStage`, the symmetrization `symStage`, the row indices `rowIdx`, the copy of a prefix
`copyPre`) meet the contracts (`procs_contracts`). Hence `k` counting rounds in a loop
(refinement lem::monotone), `Thin` (refinement def::thin) and `Cut` (refinement def::cut) run on
the word RAM with these routines, unconditionally: `rounds_wp`, `thin_wp`, `cut_wp`.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured

/-- The routines of the operations on blocks on the word RAM. -/
def procs : Procs := ⟨roundStage, blockStage, symStage, rowIdx, copyPre⟩

/-- The routines `procs` meet their contracts. -/
theorem procs_contracts : Contracts procs :=
  ⟨roundStage_spec, blockStage_spec, symStage_spec, rowIdx_spec, copyPre_spec⟩

/-- **`k` counting rounds in a loop** (refinement lem::monotone, `k` times) with the routines
`procs`: the colours `d` in the scratch array `e` become `roundsOn A univ d k`, in at most
`k (606 (u + h + 1) + 9) + 3` operations. -/
theorem rounds_wp {w v e OFF ADJ lim u k : ℕ} {A : Mat u} {d : Fin u → ℕ} {ρ : HState}
    (hu : ρ.var v = u) (hh : ρ.var (v + 1) = onesOn A univ)
    (hrows : RowsAt A OFF ADJ ρ) (hcur : ColAt d e ρ) (hd : ∀ x, d x < u)
    (hlim : ρ.var lim = k) (hone : ρ.var (v + 13) = 1)
    (hlv : lim ≠ v + 10 ∧ lim ≠ v + 12 ∧ ¬ win v 40 200 lim)
    (hl0 : u ≤ (ρ.arr e).length) (hl1 : u ≤ (ρ.arr (e + 1)).length)
    (ho : OFF < e ∨ e + 80 ≤ OFF) (ha : ADJ < e ∨ e + 80 ≤ ADJ)
    (hdead : Dead (e + 16) 64 ρ) (hcap : ρ.used + 64 * (u + onesOn A univ + 1) < 2 ^ w)
    (hk : k + 1 < 2 ^ w) :
    WP w (roundsLoop procs v e OFF ADJ lim) (fun c τ =>
      c ≤ k * (606 * (u + onesOn A univ + 1) + 9) + 3 ∧ ColAt (roundsOn A univ d k) e τ ∧
      Fr (fun x => x = v + 10 ∨ x = v + 12 ∨ win v 40 200 x)
        (fun B => B = e ∨ B = e + 1 ∨ e + 16 ≤ B ∧ B < e + 80) ρ τ) ρ :=
  roundsLoop_wp procs_contracts hu hh hrows hcur hd hlim hone hlv hl0 hl1 ho ha hdead hcap hk

/-- **Thin on the machine** (refinement def::thin) with the routines `procs`: the rows of
`thin J univ c`, their number of ones and the colours `roundsOn J univ c 2`, in at most
`2200 (u + h + 1)` operations. -/
theorem thin_wp {w v e OFF ADJ COL OFF2 ADJ2 COL2 u : ℕ} {J : Mat u} {c : Fin u → ℕ}
    {σ : HState} (hJ : IsSymmOn J univ) (hp : StagePre v e OFF ADJ COL OFF2 ADJ2 COL2 J c σ)
    (hcap : σ.used + 80 * (u + onesOn J univ + 1) < 2 ^ w) :
    WP w (thinStage procs v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      k ≤ thinCost u (onesOn J univ) ∧ RowsAt (thin J univ c) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (thin J univ c) univ ∧ ColAt (roundsOn J univ c 2) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ :=
  thinStage_wp procs_contracts hJ hp hcap

/-- **Cut on the machine** (refinement def::cut) with the routines `procs`: the rows of
`cut A univ c t`, their number of ones and the colours `roundsOn A univ c (5 t + 1)`, in at
most `(3200 t + 2200) (u + h + 1)` operations. -/
theorem cut_wp {w v e OFF ADJ COL OFF2 ADJ2 COL2 u t : ℕ} {A : Mat u} {c : Fin u → ℕ}
    {σ : HState} (hp : StagePre v e OFF ADJ COL OFF2 ADJ2 COL2 A c σ) (ht : σ.var (v + 2) = t)
    (ht1 : 1 ≤ t) (htw : 5 * t + 2 < 2 ^ w)
    (hcap : σ.used + 80 * (u + onesOn A univ + 1) < 2 ^ w) :
    WP w (cutStage procs v e OFF ADJ COL OFF2 ADJ2 COL2) (fun k τ =>
      k ≤ cutCost t u (onesOn A univ) ∧ RowsAt (cut A univ c t) OFF2 ADJ2 τ ∧
      τ.var (v + 3) = onesOn (cut A univ c t) univ ∧
      ColAt (roundsOn A univ c (5 * t + 1)) COL2 τ ∧
      Fr (win v 3 200) (fun B => B = OFF2 ∨ B = ADJ2 ∨ B = COL2 ∨ e ≤ B ∧ B < e + 80) σ τ) σ :=
  cutStage_wp procs_contracts hp ht ht1 htw hcap

end GraphLinear.BlocksMachine
