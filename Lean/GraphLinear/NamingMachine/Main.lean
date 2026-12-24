import GraphLinear.NamingMachine.Body

/-!
# The naming by sides on the word RAM

anchors def::sides: inside the block of the dense branch, the flag says whether `Name(X)`
returns an input; then the block holds it in the form of `Dense.Named`, the compared data are in
the log and `ok` compares them with the reference (`naming_wp`); the cost is at most
`5000 (sidesWork X + 1) ≤ 65000 (n + m + 1)` (`namingCost_le`). The two modes: the first graph
records (`namingG_wp`, `ok = 1`); the second graph compares with the record of the first one,
`ok = 0` refutes isomorphism, and every operation is charged to the first graph
(`namingH_wp`).
-/

namespace GraphLinear.NamingMachine

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open Naming (sideOf sideSet sideNames sides sidesData sidesWork sideWork batchesWork sendWork
  sent schedule prefixCells etaInv r₀ h₀ ParamOK stepCost roundCost large_N
  batches_eq_of_large sum_roundCost_le length_last_le sidesData_isSome)

open scoped Classical

variable {n : ℕ}

variable (P : Procs)

/-- **The naming by sides on the machine** (proved from the contracts): inside the block of
the dense branch, the flag says whether `sides X` returns an input; then the block holds it in
the form of `Dense.Named`; the compared data are in the log; `ok` compares them with `R`; the
cost is at most `5000 (sidesWork X + 1)`; the frame is that of a stage of the block. -/
theorem naming_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w M t a v d vref dref n : ℕ} {X : Graph n}
    {es : List (Fin n × Fin n)} {R : Option (ℕ × ℕ)} {σ : HState}
    (hes : IsEdgeList X es) (hW : Dense.Words w n)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ) (hM : RefMode v d vref dref X R σ) :
    WP w (P.naming t a v d vref dref) (fun c τ => c ≤ 5000 * (sidesWork X + 1) ∧
      NOut v d X R τ ∧ Dense.Fr 4 True v d σ τ) σ := by
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hn : σ.var t = n := hE.rows.var_n
  have hcap := hE.cap
  have hlenv : (Incidence.vals es).length = es.length := by simp [Incidence.vals]
  have hsw0 : n ≤ sidesWork X := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hb := Scales.one_le_b n
  have hnot : ∀ j, 20 ≤ j → j < 100 → d + j ∉ σ.live := hE.scratch
  set σ₁ := σ.alloc (d + 20) (σ.var t) with hσ₁
  set σ₂ := σ₁.alloc (d + 21) (σ₁.var t) with hσ₂
  set σ₃ := σ₂.alloc (d + 22) (σ₂.var t) with hσ₃
  set σ₄ := σ₃.alloc (d + 23) (σ₃.var t) with hσ₄
  set σ₅ := σ₄.alloc (d + 24) (σ₄.var t) with hσ₅
  have hv : σ₅.var = σ.var := rfl
  have ha : ∀ B, σ₅.arr B =
      if d + 20 ≤ B ∧ B ≤ d + 24 then List.replicate n 0 else σ.arr B := fun B => by
    simp only [hσ₅, hσ₄, hσ₃, hσ₂, hσ₁, HState.alloc_arr, HState.alloc_var, hn]
    split_ifs <;> first | rfl | omega
  have hao : ∀ B, B < d + 20 ∨ d + 24 < B → σ₅.arr B = σ.arr B := fun B hB => by
    rw [ha]; simp only [show ¬ (d + 20 ≤ B ∧ B ≤ d + 24) by omega, ↓reduceIte]
  have hai : ∀ B, d + 20 ≤ B → B ≤ d + 24 → σ₅.arr B = List.replicate n 0 := fun B h1 h2 => by
    rw [ha]; simp only [h1, h2, and_self, ↓reduceIte]
  have hl4 : d + 24 ∉ σ₄.live := by
    simp only [hσ₄, hσ₃, hσ₂, hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, hnot 24 (by omega) (by omega)⟩
  have hl3 : d + 23 ∉ σ₃.live := by
    simp only [hσ₃, hσ₂, hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hnot 23 (by omega) (by omega)⟩
  have hl2 : d + 22 ∉ σ₂.live := by
    simp only [hσ₂, hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, by omega, hnot 22 (by omega) (by omega)⟩
  have hl1 : d + 21 ∉ σ₁.live := by
    simp only [hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hnot 21 (by omega) (by omega)⟩
  have hl0 : d + 20 ∉ σ.live := hnot 20 le_rfl (by omega)
  have hu1 : σ₁.used = σ.used + n := by rw [hσ₁, HState.used_alloc _ hl0, hn]
  have hu2 : σ₂.used = σ.used + 2 * n := by
    rw [hσ₂, HState.used_alloc _ hl1, hu1]; simp [hσ₁, hn]; ring
  have hu3 : σ₃.used = σ.used + 3 * n := by
    rw [hσ₃, HState.used_alloc _ hl2, hu2]; simp [hσ₂, hσ₁, hn]; ring
  have hu4 : σ₄.used = σ.used + 4 * n := by
    rw [hσ₄, HState.used_alloc _ hl3, hu3]; simp [hσ₃, hσ₂, hσ₁, hn]; ring
  have hu5 : σ₅.used = σ.used + 5 * n := by
    rw [hσ₅, HState.used_alloc _ hl4, hu4]; simp [hσ₄, hσ₃, hσ₂, hσ₁, hn]; ring
  have hlive5 : σ₅.live = (d + 24) :: (d + 23) :: (d + 22) :: (d + 21) :: (d + 20) :: σ.live :=
    rfl
  have hM₅ : RefMode v d vref dref X R σ₅ := by
    rcases hM with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, ⟨by rw [hv]; exact h3.flag, fun p hp => ?_⟩⟩
      rw [hao _ (by omega)]
      exact h3.data p hp
  have hrows₅ : HasRows t a n (Incidence.vals es) σ₅ :=
    hE.rows.congr (by rw [hv]) (by rw [hv]) (by rw [hv]) (by rw [hao _ (by omega)])
      (by rw [hao _ (by omega)]) (by rw [hao _ (by omega)])
  have body := namingBody_wp P hC hSend (vref := vref) (dref := dref) (R := R) hes hW hrows₅
    ⟨hs1, hs2⟩
    (by rw [hao _ (by omega)]; exact hE.len 0 (by omega) (by omega) (by omega))
    (by rw [hao _ (by omega)]; exact hE.len 3 (by omega) (by omega) (by omega))
    (by rw [hao _ (by omega)]; exact hE.len 4 (by omega) (by omega) (by omega))
    (by rw [hao _ (by omega)]; exact hE.lenLog)
    (fun j h1 h2 => by rw [hai _ (by omega) (by omega)])
    (fun j h1 h2 => ⟨by rw [hlive5]; simp; exact ⟨by omega, by omega, by omega, by omega,
      by omega, hnot j (by omega) h2⟩, by rw [hao _ (by omega)]; exact hE.dead j (by omega) h2⟩)
    (by rw [hu5]; rw [hlenv] at hcap; nlinarith) hM₅
  have hP : ∀ A, A ≠ d → A ≠ d + 3 → A ≠ d + 4 → A ≠ d + 7 → ∀ ρ, NOut v d X R ρ →
      NOut v d X R (ρ.free A) := fun A h1 h2 h3 h4 ρ h => h.free ⟨h1, h2, h3, h4⟩
  have l5 := wp_scope_post (A := d + 24) (e := t) (s := P.namingBody t a v d vref dref) hl4
    (by simp [hσ₄, hσ₃, hσ₂, hσ₁, hE.dead 24 (by omega) (by omega)])
    (by rw [hu4]; simp [hσ₄, hσ₃, hσ₂, hσ₁, hn]; rw [hlenv] at hcap; nlinarith)
    (hP _ (by omega) (by omega) (by omega) (by omega)) body
  have l4 := wp_scope_post (A := d + 23) (e := t) hl3
    (by simp [hσ₃, hσ₂, hσ₁, hE.dead 23 (by omega) (by omega)])
    (by rw [hu3]; simp [hσ₃, hσ₂, hσ₁, hn]; rw [hlenv] at hcap; nlinarith)
    (hP _ (by omega) (by omega) (by omega) (by omega)) l5
  have l3 := wp_scope_post (A := d + 22) (e := t) hl2
    (by simp [hσ₂, hσ₁, hE.dead 22 (by omega) (by omega)])
    (by rw [hu2]; simp [hσ₂, hσ₁, hn]; rw [hlenv] at hcap; nlinarith)
    (hP _ (by omega) (by omega) (by omega) (by omega)) l4
  have l2 := wp_scope_post (A := d + 21) (e := t) hl1
    (by simp [hσ₁, hE.dead 21 (by omega) (by omega)])
    (by rw [hu1]; simp [hσ₁, hn]; rw [hlenv] at hcap; nlinarith)
    (hP _ (by omega) (by omega) (by omega) (by omega)) l3
  have l1 := wp_scope_post (A := d + 20) (e := t) hl0 (hE.dead 20 le_rfl (by omega))
    (by rw [hn]; rw [hlenv] at hcap; nlinarith)
    (hP _ (by omega) (by omega) (by omega) (by omega)) l2
  refine l1.mono fun c τ ⟨hc, hNO, hF⟩ => ⟨?_, hNO, ?_⟩
  · simp only [hσ₄, hσ₃, hσ₂, hσ₁, HState.alloc_var, hn] at hc
    omega
  · exact ⟨hF.ext.mono (fun x hx => by simp only [win]; omega)
      (fun B hB => ⟨by omega, by omega, Or.inl trivial⟩), hF.inp, hF.len⟩

/-- The data of a run are the compared data of a later run. -/
theorem NOut.recIn {v d : ℕ} {X : Graph n} {R : Option (ℕ × ℕ)} {σ : HState}
    (h : NOut v d X R σ) : RecIn v d (sidesData X) σ :=
  ⟨by rw [h.flag, sidesData_isSome], fun p hp => (h.data p hp).2⟩

/-- The cost of the naming is linear on every graph: `5000 (sidesWork X + 1) ≤
65000 (n + m + 1)` (`Naming.sidesWork_le`). -/
theorem namingCost_le (X : Graph n) :
    5000 * (sidesWork X + 1) ≤ 65000 * (n + edgeCount X + 1) := by
  have := Naming.sidesWork_le X
  omega

/-- **Recording mode** (the first graph): the run compares with its own data, so `ok = 1`. -/
theorem namingG_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w M t a v d n : ℕ} {G : Graph n}
    {es : List (Fin n × Fin n)} {σ : HState} (hes : IsEdgeList G es) (hW : Dense.Words w n)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ) :
    WP w (P.naming t a v d v d) (fun c τ => c ≤ 65000 * (n + edgeCount G + 1) ∧
      NOut v d G (sidesData G) τ ∧ τ.var (v + 5) = 1 ∧ Dense.Fr 4 True v d σ τ) σ :=
  (naming_wp P hC hSend hes hW hE (Or.inl ⟨rfl, rfl, rfl⟩)).mono fun _ τ ⟨hc, hN, hF⟩ =>
    ⟨hc.trans (namingCost_le G), hN, by rw [hN.ok]; simp, hF⟩

/-- **Comparison mode** (the second graph `H`, compared with the record of `G` in the block
`vG`, `dG`): `ok = 1` exactly when the compared data agree; `ok = 0` refutes isomorphism; every
operation is charged to `G` (equal edge counts from the parser cutoff, `hm`). -/
theorem namingH_wp (hC : Contracts P) (hSend : SendSpec P.send)
    {w M t a v d vG dG n : ℕ} {G H : Graph n}
    {es : List (Fin n × Fin n)} {σ : HState} (hes : IsEdgeList H es) (hW : Dense.Words w n)
    (hm : es.length = edgeCount G) (hsv : vG + 200 ≤ v ∨ v + 200 ≤ vG)
    (hsd : dG + 100 ≤ d ∨ d + 100 ≤ dG)
    (hE : Dense.Env w M t a v d n (Incidence.vals es) σ)
    (hG : RecIn vG dG (sidesData G) σ) :
    WP w (P.naming t a v d vG dG) (fun c τ => c ≤ 65000 * (n + edgeCount G + 1) ∧
      NOut v d H (sidesData G) τ ∧ (τ.var (v + 5) = 0 → ¬ Nonempty (G ≃g H)) ∧
      Dense.Fr 4 True v d σ τ) σ :=
  (naming_wp P hC hSend hes hW hE (Or.inr ⟨hsv, hsd, hG⟩)).mono fun _ τ ⟨hc, hN, hF⟩ => by
    refine ⟨hc.trans ?_, hN, fun h0 => ?_, hF⟩
    · have := namingCost_le H
      rw [← hes.length_eq, hm] at this
      exact this
    · rw [hN.ok] at h0
      have hne : sidesData H ≠ sidesData G := fun e => by simp [e] at h0
      exact Naming.not_iso_of_sidesData_ne (Ne.symm hne)

end GraphLinear.NamingMachine
