import GraphLinear.KernelMachine.CycData
import GraphLinear.Routines.Radix

/-!
# The count of the block of the pure cycles

`cycCountPhase t a` builds the children lists of the decoration forest (the two-key radix sort
of the vertices by parents `a + 1002` and level ranks `a + 1021`, in the scratch arrays
`a + 1100, …, a + 1104`) and writes the traversals at the vertices of kind `4` into a scratch
array; the position after them, `#(cycPart G)`, is left in the variable `t + 2931`
(`cycCountPhase_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines Decomp Kernel

/-- **The count of the block of the pure cycles.** -/
def cycCountPhase (t a : ℕ) : Stmt :=
  radix2Prog (t + 2910) t (t + 2902) t (a + 1002) (a + 1021) (a + 1100) (a + 1101) (a + 1102)
    (a + 1103) (a + 1104) <|
    .scope (a + 1105) t <| .scope (a + 1106) t <|
      countProg (t + 2920) t (t + 2930) (t + 4) (t + 2901) (a + 1003) (a + 1104) (a + 1103)
        (a + 1105) (a + 1106)

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {w : ℕ}

/-- A traversal at a vertex of kind `4` is a part of the count. -/
theorem travOf_le_count {v : ℕ} (hv : v < n) (h4 : ext0 (kind G) v = 4) :
    (travOf G v).length ≤ (countPref (ext0 (kind G)) (travOf G) n).length := by
  rw [countPref, List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨List.mem_range.2 hv,
    by simpa using h4⟩, rfl⟩)

set_option maxHeartbeats 2000000 in
/-- **The contract of the count.** -/
theorem cycCountPhase_wp {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) {t a : ℕ} {σ : HState}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 2901) = 0)
    (hK : σ.var (t + 2902) = n + 1) (a02 : σ.arr (a + 1002) = tab n (ext0 (dpar G)))
    (a21 : σ.arr (a + 1021) = tab n (ext0 (decoForest G).levelRank))
    (a03 : σ.arr (a + 1003) = tab n (ext0 (kind G)))
    (hl : ∀ i, 1100 ≤ i → i ≤ 1106 → a + i ∉ σ.live)
    (hcap : σ.used + 10 * n + 10 < 2 ^ w) (hw : 8 * n + 10 < 2 ^ w) :
    WP w (cycCountPhase t a) (fun c τ => c ≤ 100 * n + 100 ∧ τ.var (t + 2931) = #(cycPart G))
      σ := by
  have hcnt := length_cycCount G hR
  have hle : #(cycPart G) ≤ n := by simpa using card_le_univ (cycPart G)
  unfold cycCountPhase
  refine radix2Prog_wp (m := n) (N := n) (K₁ := n + 1) (K₂ := n) (k₁ := ext0 (dpar G))
    (k₂ := ext0 (decoForest G).levelRank)
    (fun i hi => ⟨hi, ext0_dpar_lt G i, ext0_levelRank_lt G hi⟩) (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by omega)
    (by
      intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact hl _ (by omega) (by omega))
    hn hK hn a02 a21 fun τ hτ => ?_
  have hlv : τ.live = (a + 1103) :: (a + 1104) :: (a + 1101) :: (a + 1102) :: (a + 1100) ::
      σ.live := hτ.live
  have hv : ∀ x, ¬ (t + 2910 ≤ x ∧ x ≤ t + 2910 + 5) → τ.var x = σ.var x :=
    fun x hx => hτ.keeps.var x hx
  have hτn : τ.var t = n := by rw [hv t (by omega), hn]
  have hτ1 : τ.var (t + 4) = 1 := by rw [hv _ (by omega), h1]
  have hτ0 : τ.var (t + 2901) = 0 := by rw [hv _ (by omega), h0]
  have h03 : τ.arr (a + 1003) = tab n (ext0 (kind G)) := by
    rw [hτ.keeps.arr _ (by omega), a03]
  have h05 : a + 1105 ∉ τ.live := by
    rw [hlv]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, hl _ (by omega) (by omega)⟩
  have h06 : a + 1106 ∉ τ.live := by
    rw [hlv]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, hl _ (by omega) (by omega)⟩
  rw [wp_scope, wp_scope]
  refine ⟨h05, by rw [hτ.used, hτn]; omega, by simp [h06],
    by simp [hτ.used, hτn, HState.used_alloc _ h05]; omega, ?_⟩
  set ρ := (τ.alloc (a + 1105) (τ.var t)).alloc (a + 1106)
    ((τ.alloc (a + 1105) (τ.var t)).var t) with hρ
  have hcp : (countPref (ext0 (kind G)) (travOf G) n).length = #(cycPart G) := hcnt
  have hρO : (ρ.arr (a + 1106)).length = n := by simp [hρ, hτn]
  have hρS : (ρ.arr (a + 1105)).length = n := by simp [hρ, hτn]
  refine (countProg_wp (n := n) (kd := ext0 (kind G)) (K := kids G) (Tr := travOf G)
    (D := (· < n)) (σ := ρ) (by simp) (by simp [hρ, h03]) (childTab_kids G)
    (by simp [hρ, hτ.out₂]) (by simp [hρ, hτ.ends₂]) (fun v hv => travOf_eq G hv)
    (fun v hv _ => hv) (by rw [hρO, hcp]; exact hle)
    (fun v hv h4 => by rw [hρS]; exact (travOf_le_count hv h4).trans (hcp ▸ hle))
    (by
      rw [hρO, hρS]
      simp only [length_csort fun x _ => ext0_dpar_lt G x,
        length_sortIdx fun i hi => ext0_levelRank_lt G hi, length_tab]
      omega)
    (by simp [hρ]) (by omega) (by simp [hρ, hτn]) (by simp [hρ, hτ1]) (by simp [hρ, hτ0])
    (by omega) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)).mono ?_
  rintro c τ2 ⟨hc, hI⟩
  refine ⟨?_, ?_⟩
  · rw [countPref] at hc
    simp only [hτn, HState.alloc_var] at hc ⊢
    omega
  · simp only [HState.free_var]
    rw [hI.pos, countPref, hcnt]

end GraphLinear.KernelMachine
