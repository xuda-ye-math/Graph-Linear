import GraphLinear.Dense.CompFam

/-!
# The pass over the marks of the preparation

The first pass of the preparation of the phases (`components def::phases`, the input): for the
vertices `x < n` in increasing order, a vertex of nonzero mark (a remaining vertex) is pushed
onto the list `K` (`d + 321`, the most recent live array), receives its index `u` in `INV`
(`d + 320`), and is written with its colour from `d + 10` at the position `u` of `ORIG`
(`d + 101`) and `COL` (`d + 102`); a vertex of mark `0` (a name) gets `1` in `NM` (`d + 304`).
`restPass_wp`: at most `11 n + 4` operations; `K` is `marked mk n`, `u` its length (in
`v + 1206`).
-/

namespace GraphLinear.PhasesMachine

open Finset Structured Routines Dense.Comp

variable {w : ℕ}

/-- One vertex `x` (in `v + 1220`) of the pass over the marks. -/
def restBody (v d : ℕ) : Stmt :=
  .seq (.load (v + 1222) (d + 4) (v + 1220)) <|
  .ite (v + 1222)
    (.seq (.push (d + 321) (v + 1220)) <| .seq (.store (d + 320) (v + 1220) (v + 1206)) <|
      .seq (.store (d + 101) (v + 1206) (v + 1220)) <|
      .seq (.load (v + 1223) (d + 10) (v + 1220)) <|
      .seq (.store (d + 102) (v + 1206) (v + 1223)) (.alu .add (v + 1206) (v + 1206) (v + 1201)))
    (.store (d + 304) (v + 1220) (v + 1201))

/-- The pass over the marks of the `n` vertices (`n` in the variable `t`, the constant `1` in
`v + 1201`). -/
def restPass (t v d : ℕ) : Stmt :=
  .seq (.const (v + 1206) 0) (forLoop (v + 1220) t (v + 1221) (v + 1201) (restBody v d))

namespace PrepPass

theorem take_succ_set {A : List ℕ} {j x : ℕ} (hj : j < A.length) :
    (A.set j x).take (j + 1) = A.take j ++ [x] := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.length_take, List.length_set] at h₁
  rw [List.getElem_take, List.getElem_set]
  by_cases hi : i < j
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    simp [show j ≠ i by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [show j = i by omega]

theorem lt_of_mem_marked {mk : ℕ → ℕ} {k x : ℕ} (h : x ∈ marked mk k) : x < k := by
  simp only [marked, List.mem_filter, List.mem_range] at h
  exact h.1

theorem marked_ne {mk : ℕ → ℕ} {k i : ℕ} (hi : i < (marked mk k).length) :
    (marked mk k)[i] ≠ k :=
  (lt_of_mem_marked (List.getElem_mem hi)).ne

theorem length_marked_lt {mk : ℕ → ℕ} {k n : ℕ} (hk : k < n) : (marked mk k).length < n :=
  (length_marked_le mk k).trans_lt hk

end PrepPass

open PrepPass

/-- **The pass over the marks.** -/
theorem restPass_wp {t v d n : ℕ} {mk : ℕ → ℕ} {L : List ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 6000 ≤ t) (hn : σ.var t = n) (h1 : σ.var (v + 1201) = 1)
    (hmk : ∀ z, (σ.arr (d + 4))[z]?.getD 0 = mk z) (h4 : (σ.arr (d + 4)).length = n)
    (h10 : ∀ x < n, mk x ≠ 0 → x < (σ.arr (d + 10)).length)
    (h101 : (σ.arr (d + 101)).length = n) (h102 : (σ.arr (d + 102)).length = n)
    (h304 : σ.arr (d + 304) = List.replicate n 0) (h320 : (σ.arr (d + 320)).length = n)
    (h321 : σ.arr (d + 321) = []) (hL : σ.live = (d + 321) :: L) (hnL : d + 321 ∉ L)
    (hcap : σ.used + n + 1 < 2 ^ w) :
    WP w (restPass t v d) (fun c τ => c ≤ 11 * n + 4 ∧
      τ.arr (d + 321) = marked mk n ∧ τ.var (v + 1206) = (marked mk n).length ∧
      (τ.arr (d + 320)).length = n ∧
      (∀ i (hi : i < (marked mk n).length), (τ.arr (d + 320))[(marked mk n)[i]]?.getD 0 = i) ∧
      τ.arr (d + 304) = tab n (fun z => if mk z = 0 then 1 else 0) ∧
      (τ.arr (d + 101)).length = n ∧ (τ.arr (d + 101)).take (marked mk n).length = marked mk n ∧
      (τ.arr (d + 102)).length = n ∧ (τ.arr (d + 102)).take (marked mk n).length =
        (marked mk n).map (fun x => (σ.arr (d + 10))[x]?.getD 0) ∧
      Keeps (fun x => x = v + 1206 ∨ win v 1220 1224 x)
        (fun B => B = d + 101 ∨ B = d + 102 ∨ B = d + 304 ∨ B = d + 320 ∨ B = d + 321) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used + (marked mk n).length) σ := by
  set f10 : ℕ → ℕ := fun x => (σ.arr (d + 10))[x]?.getD 0 with hf10
  refine ((?_ : WP w (restPass t v d) (fun c τ => c ≤ 11 * n + 4 ∧
      τ.arr (d + 321) = marked mk n ∧ τ.var (v + 1206) = (marked mk n).length ∧
      (τ.arr (d + 320)).length = n ∧
      (∀ i (hi : i < (marked mk n).length), (τ.arr (d + 320))[(marked mk n)[i]]?.getD 0 = i) ∧
      τ.arr (d + 304) = tab n (fun z => if mk z = 0 then 1 else 0) ∧
      (τ.arr (d + 101)).length = n ∧ (τ.arr (d + 101)).take (marked mk n).length = marked mk n ∧
      (τ.arr (d + 102)).length = n ∧
      (τ.arr (d + 102)).take (marked mk n).length = (marked mk n).map f10 ∧
      τ.live = σ.live ∧ τ.used = σ.used + (marked mk n).length) σ).frame').mono
    fun c τ ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩, hf⟩ =>
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hf.keeps (fun x h => by
        simp only [restPass, restBody, forLoop, Stmt.Assigns, or_false, false_or] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [restPass, restBody, forLoop, Stmt.Writes, or_false, false_or] at h ⊢
        omega)
      (by simp [restPass, restBody, forLoop, Stmt.Reads])
      (by simp [restPass, restBody, forLoop, Stmt.Prints])
      (by simp [restPass, restBody, forLoop, Stmt.Moves]), e11, e12⟩
  rw [restPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const n (fun k ρ => ρ.arr (d + 4) = σ.arr (d + 4) ∧
      ρ.arr (d + 10) = σ.arr (d + 10) ∧ ρ.arr (d + 321) = marked mk k ∧
      ρ.var (v + 1206) = (marked mk k).length ∧ (ρ.arr (d + 320)).length = n ∧
      (∀ i (hi : i < (marked mk k).length), (ρ.arr (d + 320))[(marked mk k)[i]]?.getD 0 = i) ∧
      ρ.arr (d + 304) = tab n (fun z => if z < k ∧ mk z = 0 then 1 else 0) ∧
      (ρ.arr (d + 101)).length = n ∧ (ρ.arr (d + 101)).take (marked mk k).length = marked mk k ∧
      (ρ.arr (d + 102)).length = n ∧
      (ρ.arr (d + 102)).take (marked mk k).length = (marked mk k).map f10 ∧
      ρ.live = σ.live ∧ ρ.used = σ.used + (marked mk k).length) 8
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [restBody, Stmt.Assigns]) (by simp [restBody, Stmt.Assigns]; omega)
    (by simp [restBody, Stmt.Assigns]) (by simp [hn]; omega) (by simp [h1]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_
    (fun k ρ hk hI hi _ hone => ?_) (fun c ρ hc hI _ _ _ _ => ?_)
  · refine ⟨by simp, by simp, by simp [h321, marked], by simp [marked], by simp [h320],
      fun i hi => by simp [marked] at hi, ?_, by simp [h101], by simp [marked],
      by simp [h102], by simp [marked], by simp, by simp [marked]⟩
    simp only [HState.setVar_arr, h304, replicate_eq_tab]
    exact tab_congr fun i _ => by simp
  · obtain ⟨a4, a10, a321, vu, l320, a320, a304, l101, a101, l102, a102, hlv, hu⟩ := hI
    have hmkk : (ρ.arr (d + 4))[k]?.getD 0 = mk k := by rw [a4, hmk]
    have hk4 : k < (ρ.arr (d + 4)).length := by rw [a4, h4]; exact hk
    have hKlt := length_marked_lt (mk := mk) hk
    by_cases hm : mk k = 0
    · have hK1 : marked mk (k + 1) = marked mk k := by rw [marked_succ]; simp [hm]
      wp_simp [restBody, hi, hmkk, hm, hone, a304, hK1]
      refine ⟨hk4, by simp [hk], by omega, a4, a10, a321, vu, l320, a320, ?_, l101, a101, l102,
        a102, hlv, ?_⟩
      · rw [set_tab]
        refine tab_congr fun z hz => ?_
        rw [Function.update_apply]
        split_ifs with h₁ h₂ h₂ <;>
          first | rfl | (exfalso; omega) | exact absurd ⟨by omega, h₁ ▸ hm⟩ h₂
      · rw [HState.used_setArr _ (by simp [a304]), ← hu]
        rfl
    · have hK1 : marked mk (k + 1) = marked mk k ++ [k] := by rw [marked_succ]; simp [hm]
      have hk10 : k < (ρ.arr (d + 10)).length := by rw [a10]; exact h10 k hk hm
      have hused : ∀ l, (ρ.setArr (d + 321) l).used =
          ρ.used - (ρ.arr (d + 321)).length + l.length :=
        fun l => HState.used_setArr_top ρ (by rw [hlv, hL]; rfl) (by rw [hlv, hL]; exact hnL) l
      have hle : (ρ.arr (d + 321)).length ≤ ρ.used := by
        rw [HState.used, hlv, hL, usedOf_cons]; omega
      wp_simp [restBody, hi, hmkk, hm, hone, hlv, hL, hused, vu, a321, hK1]
      have hKk := length_marked_le mk k
      refine ⟨hk4, by omega, by omega, by omega, hk10, by omega, by omega, le_rfl, a4, a10,
        by simp [l320], fun i hi' => ?_, ?_, by simp [l101], ?_, by simp [l102], ?_, ?_⟩
      · by_cases hik : i < (marked mk k).length
        · rw [List.getElem_append_left hik, List.getElem?_set_ne (marked_ne hik).symm,
            a320 i hik]
        · have e : i = (marked mk k).length := by omega
          subst e
          rw [List.getElem_append_right (le_refl _)]
          simp [List.getElem?_set_self (show k < (ρ.arr (d + 320)).length by omega)]
      · rw [a304]
        exact tab_congr fun z hz => by
          by_cases hzk : z = k
          · subst hzk; simp [hm]
          · simp only [show z < k + 1 ↔ z < k by omega]
      · rw [take_succ_set (by omega), a101]
      · rw [take_succ_set (by omega), a102, List.map_append, hf10, a10]
        rfl
      · rw [HState.used_setArr _ (by simp), HState.used_setVar, HState.used_setArr _ (by simp),
          HState.used_setArr _ (by simp),
          HState.used_setArr_top _ (by simp [hlv, hL]) (by simp [hlv, hL, hnL])]
        simp only [HState.used_setVar, HState.setVar_arr, a321, hu, List.length_append,
          List.length_singleton]
        omega
  · obtain ⟨-, -, a321, vu, l320, a320, a304, l101, a101, l102, a102, hlv, hu⟩ := hI
    refine ⟨by omega, a321, vu, l320, a320, ?_, l101, a101, l102, a102, hlv, hu⟩
    rw [a304]
    exact tab_congr fun i hi => by simp [hi]

end GraphLinear.PhasesMachine
