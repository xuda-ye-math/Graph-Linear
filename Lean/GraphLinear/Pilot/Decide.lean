import GraphLinear.Pilot.Contracts
import GraphLinear.Routines.TapeSpec

/-!
# The decision of the pilot

`decide aG tH aH` compares the canonical edge words of `G` (array `aG + 11`) and `H` (array
`aH + 11`) position by position (`cmpLoop_wp`); if they are equal it writes `1`, inverts the
numbering `Π_H` into the scoped array `aH + 12` (`invertPi_wp`) and writes the images of
`σ = π_G π_H⁻¹` (`writeWitness_wp`); otherwise it writes `0`. `decide_wp` is the contract
`DecideSpec`: at most `20 (n + 2 m + 1)` operations.
-/

namespace GraphLinear.Pilot

open Machine Input Structured Routines.Tape

variable {w : ℕ}

/-! ### Permutations as tables -/

/-- `π⁻¹ (π k) = k` on the table of a permutation. -/
theorem permTab_symm_permTab {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    permTab π.symm (permTab π k) = k := by
  simp [permTab, hk]

/-- `π⁻¹ x = k` iff `x = π k`, for `k, x < n`. -/
theorem permTab_symm_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {k x : ℕ} (hk : k < n)
    (hx : x < n) : permTab π.symm x = k ↔ x = permTab π k := by
  have h := Equiv.symm_apply_eq π (x := (⟨x, hx⟩ : Fin n)) (y := ⟨k, hk⟩)
  simpa [permTab, hk, hx, Fin.ext_iff] using h

/-- The images of the witness `σ = π_G π_H⁻¹`: `σ k = π_H⁻¹ (π_G k)`. -/
theorem permTab_witness {n : ℕ} (πG πH : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    permTab (Compare.witness πG πH) k = permTab πH.symm (permTab πG k) := by
  simp [permTab, hk, Compare.witness_apply]

/-- The partial inverse of `π` after the first `k` rounds of `invertPi`: the cell `x` holds
`π⁻¹ x` when `π⁻¹ x < k` and `0` otherwise. -/
def invTab {n : ℕ} (π : Equiv.Perm (Fin n)) (k x : ℕ) : ℕ :=
  if permTab π.symm x < k then permTab π.symm x else 0

/-- Round `k` of `invertPi` stores `k` at `π k`. -/
theorem invTab_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    tab n (Function.update (invTab π k) (permTab π k) k) = tab n (invTab π (k + 1)) := by
  refine tab_congr fun x hx => ?_
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    simp [invTab, permTab_symm_permTab π hk]
  · have hne : permTab π.symm x ≠ k := fun h' => h ((permTab_symm_eq_iff π hk hx).1 h')
    simp only [invTab]
    split_ifs <;> omega

/-- After `n` rounds the partial inverse is the table of `π⁻¹`. -/
theorem invTab_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    tab n (invTab π n) = tab n (permTab π.symm) :=
  tab_congr fun x hx => by simp [invTab, permTab_lt π.symm hx]

/-! ### The comparison -/

/-- **The comparison loop.** With the flag `tH + 43` set, the loop over the `N` positions of the
canonical edge words clears the flag exactly when the words differ, in at most `8 N + 3`
operations. -/
theorem cmpLoop_wp {aG tH aH N : ℕ} {σ : HState} (hN : σ.var (tH + 1) = N)
    (h1 : σ.var (tH + 4) = 1) (hf : σ.var (tH + 43) = 1) (hG : (σ.arr (aG + 11)).length = N)
    (hH : (σ.arr (aH + 11)).length = N) (hw : N + 1 < 2 ^ w) :
    WP w (forLoop (tH + 40) (tH + 1) (tH + 41) (tH + 4) (cmpL aG tH aH))
      (fun c τ => c ≤ 8 * N + 3 ∧ (τ.var (tH + 43) ≠ 0 ↔ σ.arr (aG + 11) = σ.arr (aH + 11)) ∧
        τ.var tH = σ.var tH ∧ τ.var (tH + 4) = 1 ∧ τ.arr = σ.arr ∧ τ.out = σ.out ∧
        τ.live = σ.live) σ := by
  refine forLoop_wp_const N (fun k ρ => (ρ.var (tH + 43) ≠ 0 ↔
      ∀ j < k, (σ.arr (aG + 11))[j]?.getD 0 = (σ.arr (aH + 11))[j]?.getD 0) ∧
      ρ.var tH = σ.var tH ∧ ρ.arr = σ.arr ∧ ρ.out = σ.out ∧ ρ.live = σ.live) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [cmpL, Stmt.Assigns]) (by simp [cmpL, Stmt.Assigns]) (by simp [cmpL, Stmt.Assigns])
    hN h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ?_ ?_ ?_
  · simp [hf]
  · intro k ρ hk ⟨hfl, h0, ha, ho, hl⟩ hi _ _
    wp_simp [cmpL, hi, ha]
    refine ⟨by omega, by omega, by split_ifs <;> omega, ?_⟩
    by_cases heq : (σ.arr (aG + 11))[k]?.getD 0 = (σ.arr (aH + 11))[k]?.getD 0
    · simp only [heq, ↓reduceIte, one_ne_zero]
      refine ⟨by omega, hfl.trans ?_, h0, ho, hl⟩
      constructor
      · intro h j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [h j hj, heq]
      · exact fun h j hj => h j (by omega)
    · simp only [heq, ↓reduceIte]
      refine ⟨le_rfl, ?_, h0, ho, hl⟩
      simp only [not_true_eq_false, false_iff, not_forall]
      exact ⟨k, by omega, heq⟩
  · intro c ρ hc ⟨hfl, h0, ha, ho, hl⟩ _ _ _ hone
    refine ⟨by omega, ?_, h0, hone, ha, ho, hl⟩
    rw [hfl]
    constructor
    · intro h
      refine List.ext_getElem (hG.trans hH.symm) fun j h₁ h₂ => ?_
      have := h j (by omega)
      rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at this
    · rintro h j _
      rw [h]

/-! ### The witness -/

/-- **The inversion of `Π_H`.** With `Π_H = permWords π` in `aH + 4` and `n` zeros in the array
`aH + 12`, `invertPi` stores `INV[Π_H[v]] := v` for `v < n`, which leaves the table of `π⁻¹` in
`aH + 12`, in at most `5 n + 3` operations. -/
theorem invertPi_wp {tH aH n : ℕ} (π : Equiv.Perm (Fin n)) {σ : HState} (h0 : σ.var tH = n)
    (h1 : σ.var (tH + 4) = 1) (hP : σ.arr (aH + 4) = permWords π)
    (hI : σ.arr (aH + 12) = List.replicate n 0) (hw : n + 1 < 2 ^ w) :
    WP w (invertPi tH aH) (fun c τ => c ≤ 5 * n + 3 ∧
      τ.arr = Function.update σ.arr (aH + 12) (tab n (permTab π.symm)) ∧ τ.out = σ.out ∧
      τ.live = σ.live ∧ τ.var tH = n ∧ τ.var (tH + 4) = 1) σ := by
  rw [invertPi]
  refine forLoop_wp_const n (fun k ρ => ρ.arr = Function.update σ.arr (aH + 12)
      (tab n (invTab π k)) ∧ ρ.out = σ.out ∧ ρ.live = σ.live) 2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) ?_ ?_ ?_
  · refine ⟨(Function.update_eq_self_iff.2 ?_).symm, rfl, rfl⟩
    rw [hI, replicate_eq_tab]
    exact tab_congr fun x _ => by simp [invTab]
  · intro k ρ hk ⟨ha, ho, hl⟩ hi _ _
    wp_simp [hi, ha, Function.update_apply, hP, permWords_eq_tab, getD_tab _ hk]
    refine ⟨by simp [hk], by simp [permTab_lt π hk], le_rfl, ?_, ho, hl⟩
    simp only [HState.setArr, HState.setVar_arr, ha, Function.update_idem, set_tab,
      invTab_succ π hk]
  · intro c ρ hc ⟨ha, ho, hl⟩ _ _ hlim hone
    exact ⟨by omega, by rw [ha, invTab_self], ho, hl, hlim, hone⟩

/-- **The images of the witness.** With `Π_G = permWords πG` in `aG + 4` and the table of
`πH⁻¹` in `aH + 12`, `writeWitness` writes the images of `σ = π_G π_H⁻¹`, in at most `6 n + 3`
operations. -/
theorem writeWitness_wp {aG tH aH n : ℕ} (πG πH : Equiv.Perm (Fin n)) {σ : HState}
    (h0 : σ.var tH = n) (h1 : σ.var (tH + 4) = 1) (hG : σ.arr (aG + 4) = permWords πG)
    (hI : σ.arr (aH + 12) = tab n (permTab πH.symm)) (hw : n + 1 < 2 ^ w) :
    WP w (writeWitness aG tH aH) (fun c τ => c ≤ 6 * n + 3 ∧
      τ.out = σ.out ++ permWords (Compare.witness πG πH)) σ := by
  rw [writeWitness]
  refine forLoop_wp_const n (fun k ρ => ρ.out = σ.out ++
      (permWords (Compare.witness πG πH)).take k ∧ ρ.arr = σ.arr) 3
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    h0 h1 hw (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) (by simp) ?_ ?_
  · intro k ρ hk ⟨ho, ha⟩ hi _ _
    wp_simp [hi, ha, hG, hI, permWords_eq_tab, getD_tab _ hk]
    refine ⟨by simp [hk], by simp [permTab_lt πG hk], le_rfl, ?_⟩
    rw [getD_tab _ (permTab_lt πG hk), ho, permWords_eq_tab, List.take_add_one,
      getElem?_tab _ hk, permTab_witness πG πH hk]
    simp
  · intro c ρ hc ⟨ho, _⟩ _ _ _ _
    refine ⟨by omega, ?_⟩
    rw [ho]
    congr 1
    exact List.take_of_length_le (by simp [permWords])

/-! ### The decision -/

/-- **The decision** (`DecideSpec`). With the numberings `Π_G = permWords πG` in `aG + 4` and
`Π_H = permWords πH` in `aH + 4` and the canonical edge words of equal lengths `2 m` in `aG + 11`
and `aH + 11`, `decide aG tH aH` writes `1` and the images of `σ = π_G π_H⁻¹` if the canonical
edge words are equal, and `0` otherwise, in at most `20 (n + 2 m + 1)` operations. -/
theorem decide_wp (w aG tH aH n : ℕ) (πG πH : Equiv.Perm (Fin n)) (σ : HState) :
    aG + 13 ≤ aH →
    σ.var tH = n → σ.var (tH + 1) = (σ.arr (aG + 11)).length → σ.var (tH + 4) = 1 →
    (σ.arr (aH + 11)).length = (σ.arr (aG + 11)).length →
    σ.arr (aG + 4) = permWords πG → σ.arr (aH + 4) = permWords πH → aH + 12 ∉ σ.live →
    σ.used + n < 2 ^ w → 4 * (n + σ.var (tH + 1) + 1) < 2 ^ w →
    WP w (decide aG tH aH) (fun c τ => c ≤ 20 * (n + σ.var (tH + 1) + 1) ∧
      τ.out = σ.out ++ (if σ.arr (aG + 11) = σ.arr (aH + 11) then
        1 :: permWords (Compare.witness πG πH) else [0])) σ := by
  intro hA h0 hN h1 hlen hG hH hlive hcap hw
  rw [decide, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (cmpLoop_wp (σ := σ.setVar (tH + 43) 1) (N := σ.var (tH + 1)) (by simp) (by simp [h1])
    (by simp) (by simp [hN]) (by simp [hlen, hN]) (by omega)).mono
    fun c₁ ρ ⟨hc₁, hfl, hρ0, hρ1, hρa, hρo, hρl⟩ => ?_
  simp only [HState.setVar_arr, HState.setVar_out, HState.setVar_live, HState.setVar_apply]
    at hfl hρ0 hρa hρo hρl
  have hρ0' : ρ.var tH = n := by simpa [h0] using hρ0
  rw [wp_ite]
  by_cases heq : σ.arr (aG + 11) = σ.arr (aH + 11)
  · have hz : ρ.var (tH + 43) ≠ 0 := hfl.2 heq
    simp only [heq, hz, ↓reduceIte]
    have hu : ρ.used = σ.used := by simp only [HState.used, hρa, hρl]
    rw [wp_seq, wp_write, wp_scope]
    refine ⟨by simpa [hρl] using hlive, by simp [hu, hρ0']; omega, ?_⟩
    rw [wp_seq]
    have h4 : aG + 4 ≠ aH + 12 := by omega
    have h8 : aG ≠ aH + 8 := by omega
    refine (invertPi_wp πH (by simp [hρ0']) (by simp [hρ1]) (by simp [hρa, hH])
      (by simp [hρ0']) (by omega)).mono fun c₂ ρ₂ ⟨hc₂, ha₂, ho₂, hl₂, h0₂, h1₂⟩ => ?_
    refine (writeWitness_wp πG πH h0₂ h1₂
      (by rw [ha₂, Function.update_of_ne h4]; simp [h8, hρa, hG])
      (by rw [ha₂, Function.update_self]) (by omega)).mono fun c₃ ρ₃ ⟨hc₃, ho₃⟩ => ?_
    refine ⟨?_, ?_⟩
    · simp only [HState.setOut_var, hρ0']
      omega
    · simp [ho₃, ho₂, hρo, hρ1]
  · have hz : ρ.var (tH + 43) = 0 := by
      by_contra h
      exact heq (hfl.1 h)
    simp only [heq, hz, ↓reduceIte]
    rw [wp_reject]
    refine ⟨by omega, ?_⟩
    simp [hρo]

/-- The contract of the decision holds. -/
theorem decideSpec : DecideSpec := decide_wp

end GraphLinear.Pilot
