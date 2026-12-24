import GraphLinear.Pilot.PhaseH
import GraphLinear.Probability.Bounds

/-!
# The pilot theorem

`pilotProg fmt W R` is the pilot program: the canonical part on the first graph followed by the
comparison on the second (`phaseG`, `phaseH`), for the tape program `W` of the Wiebking
hypothesis and the routines `R`.

* `pilotProg_wp`: on words of `wordSize κ n` bits for `κ ≥ 16` and `κ ≥ κW`, on every
  presentation of every pair of graphs, the output is the one required for the canonical form
  `canonPilot F` and the cost is at most `Bpilot`;
* `pilot` (Theorem 1 at a fixed edge probability, by two rounds of refinement with the exact
  fallback): for every grammar and every `A`, `j ≥ 1` with the Wiebking hypothesis, and routines
  `R` satisfying their contracts (`Contracts R`), there are a word constant `κ` and one machine
  program `P`, chosen before `n` and `p`, such that `P` is exact, `T(G) ≤ exp (c b ^ j)` for
  every graph, and for every fixed `0 < p < 1` there is `C` with
  `E_{G(n, p)} [sup_H T(G, H)] ≤ C n²` for all `n ≥ 1`.
-/

namespace GraphLinear.Pilot

open Machine Input External Structured Routines.Tape MeasureTheory
open scoped ENNReal

variable {A j κW : ℕ} {W : Program} {F : ∀ u, Graph u → Graph u}

/-- **The pilot program.** -/
def pilotProg (fmt : Format) (W : Program) (R : Procs) : Stmt :=
  phaseG fmt W R (phaseH fmt W R)

theorem costG_add_costH_le (A j R n : ℕ) (G : Graph n) :
    costG A j R n G + costH A j R n G ≤ Bpilot A j R n G := by
  unfold costG costH Bpilot
  omega

/-- The word condition of the pilot on `wordSize κ n` for `κ ≥ 16`. -/
theorem word_bound {κ : ℕ} (hκ : 16 ≤ κ) (n : ℕ) : 4096 * (n + n * n + 1) < 2 ^ wordSize κ n :=
  linear_lt_two_pow_wordSize (by omega)
    (calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (κ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl

/-- **The whole program in the structured layer**: on every presentation of every pair, the
output is the required one for the canonical form `canonPilot F` and the cost is at most
`Bpilot`. -/
theorem pilotProg_wp {R : Procs} (hR : Contracts R) (hW : WiebkingSpec A j W κW F)
    (fmt : Format) {κ : ℕ} (hκ : 16 ≤ κ) (hκW : κW ≤ κ) {n : ℕ} {G H : Graph n}
    {x y : List ℕ} (hx : Presents fmt n G x) (hy : Presents fmt n H y) :
    WP (wordSize κ n) (pilotProg fmt W R)
      (fun c σ' => c ≤ Bpilot A j (Program.regBound W) n G ∧
        OutputSpec (canonPilot F n G) G H σ'.out) (HState.start (x ++ y)) := by
  have hw := word_bound hκ n
  have hκW' : κW * Scales.b n ≤ wordSize κ n := Nat.mul_le_mul_right _ hκW
  refine phaseG_runs hR hW fmt hx y hw hκW' (phaseH fmt W R)
    (fun c o => c ≤ Bpilot A j (Program.regBound W) n G ∧
      OutputSpec (canonPilot F n G) G H o) _
    (fun c c' o hc h => ⟨hc.trans h.1, h.2⟩) rfl (fun h => h.elim)
    fun _ τ ⟨hinp, πG, hτ⟩ => ?_
  refine (phaseH_wp hR hW fmt hy hτ hinp hw hκW').mono fun c τ' ⟨hc, d, hd, hout⟩ => ?_
  refine ⟨le_trans (Nat.add_le_add_left hc _) (costG_add_costH_le A j _ n G), ?_⟩
  rw [hout, hτ.out]
  exact outputSpec_of_decision hτ.numbers hd

/-- **The pilot theorem** (Theorem 1 at a fixed edge probability, by two rounds of refinement
with the exact fallback), for routines that satisfy their contracts. For every grammar and every
`A`, `j ≥ 1` with Wiebking's hypothesis there are a word constant `κ` and one machine program
`P`, chosen before `n` and `p`, such that `P` is exact, `T(G) ≤ exp (c b ^ j)` for every graph,
and for every fixed `0 < p < 1` there is `C` with `E_{G(n, p)} [sup_H T(G, H)] ≤ C n²` for all
`n ≥ 1`. -/
theorem pilot (R : Procs) (hR : Contracts R) (fmt : Format) (A j : ℕ) (hj : 1 ≤ j)
    (hW : WiebkingHyp A j) :
    ∃ (κ : ℕ) (P : Program), Exact fmt κ P ∧ Bounds.WorstCaseBound fmt κ P j ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        ∫⁻ G, (TimeSup fmt κ P G : ℝ≥0∞) ∂(Random.gnp n p) ≤
          ENNReal.ofReal (C * (n : ℝ) ^ 2) := by
  obtain ⟨W, κW, F, hS⟩ := wiebkingHyp_iff.1 hW
  set Rg := Program.regBound W
  obtain ⟨hex, htime⟩ := exact_and_timeSup_of_wp (fmt := fmt) (κ := max 16 κW)
    (s := pilotProg fmt W R) (canonPilot F) (isCanonForm_canonPilot hS.isCanonForm)
    (Bpilot A j Rg) (Bpilot_iso A j Rg) fun n G H x y hx hy =>
      pilotProg_wp hR hS fmt (le_max_left _ _) (le_max_right _ _) hx hy
  refine ⟨max 16 κW, compile (pilotProg fmt W R), hex, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_worst_le A j Rg hj
    refine ⟨c, fun n G => ?_⟩
    calc (TimeSup fmt (max 16 κW) (compile (pilotProg fmt W R)) G : ℝ≥0∞)
        ≤ ((7 * Bpilot A j Rg n G : ℕ) : ℝ≥0∞) := ENat.toENNReal_le_natCast.2 (htime n G)
      _ = ENNReal.ofReal ((7 * Bpilot A j Rg n G : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (Real.exp (c * (Scales.b n : ℝ) ^ j)) :=
          ENNReal.ofReal_le_ofReal (hc n G)
  · intro p hp0 hp1
    obtain ⟨C, hC⟩ := exists_expect_Bpilot_le A j Rg hp0 hp1
    refine ⟨C, fun n hn => ?_⟩
    calc ∫⁻ G, (TimeSup fmt (max 16 κW) (compile (pilotProg fmt W R)) G : ℝ≥0∞)
          ∂(Random.gnp n p)
        ≤ ∫⁻ G, ENNReal.ofReal ((7 * Bpilot A j Rg n G : ℕ) : ℝ) ∂(Random.gnp n p) := by
          refine lintegral_mono fun G => ?_
          rw [ENNReal.ofReal_natCast]
          exact ENat.toENNReal_le_natCast.2 (htime n G)
      _ = ENNReal.ofReal (Random.expect n p fun G => ((7 * Bpilot A j Rg n G : ℕ) : ℝ)) :=
          Random.lintegral_ofReal_gnp fun G => Nat.cast_nonneg _
      _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (hC n hn)

end GraphLinear.Pilot
