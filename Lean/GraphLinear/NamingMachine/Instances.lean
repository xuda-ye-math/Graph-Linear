import GraphLinear.NamingMachine.Main
import GraphLinear.NamingMachine.SidesPass
import GraphLinear.NamingMachine.LogPow
import GraphLinear.NamingMachine.ClearSide
import GraphLinear.NamingMachine.RecordPass
import GraphLinear.NamingMachine.SidePrep
import GraphLinear.NamingMachine.SchedGenRun
import GraphLinear.NamingMachine.PrefixStep
import GraphLinear.NamingMachine.NamesPass
import GraphLinear.NamingMachine.Retire
import GraphLinear.NamingMachine.ScanPairs
import GraphLinear.NamingMachine.BuildFam
import GraphLinear.NamingMachine.WriteCells
import GraphLinear.NamingMachine.WordsClasses
import GraphLinear.NamingMachine.SendRun

/-!
# The written routines of the naming by sides on the word RAM

anchors def::sides: the routines of the naming (`procsImpl`) meet their contracts
(`contractsImpl`), the written send meets its contract (`sendImpl_spec`), and the naming by
sides on the machine holds unconditionally: in general (`namingImpl_wp`), in recording mode
(`namingImplG_wp`) and in comparison mode (`namingImplH_wp`).
-/

namespace GraphLinear.NamingMachine

open Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sidesData sidesWork)

/-- The written routines of the naming by sides. -/
noncomputable def procsImpl : Procs where
  sidesPass := sidesPassImpl
  sidePrep := sidePrepImpl
  logPass := logPassImpl
  powTab := powTabImpl
  schedGen := schedGenImpl
  prefixStep := prefixStepImpl
  retire := retireImpl
  scanPairs := scanPairsImpl
  buildFam := buildFamImpl
  writeCells := writeCellsImpl
  namesPass := namesPassImpl
  clearSide := clearSideImpl
  recordPass := recordPassImpl

/-- The written routines meet their contracts. -/
theorem contractsImpl : Contracts procsImpl :=
  ⟨sidesPassImpl_spec, sidePrepImpl_spec, logPassImpl_spec, powTabImpl_spec, schedGenImpl_spec,
    prefixStepImpl_spec, retireImpl_spec, scanPairsImpl_spec, buildFamImpl_spec,
    writeCellsImpl_spec, namesPassImpl_spec, clearSideImpl_spec, recordPassImpl_spec⟩

/-- The written send meets its contract. -/
theorem sendImpl_spec : SendSpec procsImpl.send := send_spec procsImpl contractsImpl sendLinks

/-- **The naming by sides on the machine**: inside the block of the dense branch, the flag says
whether `sides X` returns an input; then the block holds it in the form of `Dense.Named`; the
compared data are in the log; `ok` compares them with `R`; the cost is at most
`5000 (sidesWork X + 1)`. -/
theorem namingImpl_wp {w M t a v d vref dref n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {R : Option (ℕ × ℕ)} {σ : HState}
    (hes : IsEdgeList X es) (hW : Dense.Words w n)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ) (hM : RefMode v d vref dref X R σ) :
    WP w (procsImpl.naming t a v d vref dref) (fun c τ => c ≤ 5000 * (sidesWork X + 1) ∧
      NOut v d X R τ ∧ Dense.Fr 4 True v d σ τ) σ :=
  naming_wp procsImpl contractsImpl sendImpl_spec hes hW hE hM

/-- **Recording mode** (the first graph): `ok = 1`, in at most `65000 (n + m + 1)` operations. -/
theorem namingImplG_wp {w M t a v d n : ℕ} {G : Graph n}
    {es : List (Fin n × Fin n)} {σ : HState} (hes : IsEdgeList G es) (hW : Dense.Words w n)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ) :
    WP w (procsImpl.naming t a v d v d) (fun c τ => c ≤ 65000 * (n + edgeCount G + 1) ∧
      NOut v d G (sidesData G) τ ∧ τ.var (v + 5) = 1 ∧ Dense.Fr 4 True v d σ τ) σ :=
  namingG_wp procsImpl contractsImpl sendImpl_spec hes hW hE

/-- **Comparison mode** (the second graph `H` against the record of `G`): `ok = 0` refutes
isomorphism, and the cost is charged to `G`. -/
theorem namingImplH_wp {w M t a v d vG dG n : ℕ} {G H : Graph n}
    {es : List (Fin n × Fin n)} {σ : HState} (hes : IsEdgeList H es) (hW : Dense.Words w n)
    (hm : es.length = edgeCount G) (hsv : vG + 200 ≤ v ∨ v + 200 ≤ vG)
    (hsd : dG + 100 ≤ d ∨ d + 100 ≤ dG)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ)
    (hG : RecIn vG dG (sidesData G) σ) :
    WP w (procsImpl.naming t a v d vG dG) (fun c τ => c ≤ 65000 * (n + edgeCount G + 1) ∧
      NOut v d H (sidesData G) τ ∧ (τ.var (v + 5) = 0 → ¬ Nonempty (G ≃g H)) ∧
      Dense.Fr 4 True v d σ τ) σ :=
  namingH_wp procsImpl contractsImpl sendImpl_spec hes hW hm hsv hsd hE hG

end GraphLinear.NamingMachine
