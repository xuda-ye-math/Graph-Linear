import GraphLinear.KernelMachine.CycDfs
import GraphLinear.Structured.ForLoop

/-!
# The traversals at the vertices of a kind

`countProg V NV T one z0 KD CH EN STK OUT` writes into `OUT`, for the vertices `v < n` (`n` in
`NV`) in increasing order with `KD[v] = 4`, the traversals `Tr v` (`dfsProg` along the children
lists `CH`, `EN`), one after the other from the position `0`; the position after the last one is
left in `T + 1` (`countProg_wp`). With the traversals of the decorated trees this counts the
vertices of the pure cycles and of their trees.
-/

namespace GraphLinear.KernelMachine

open Finset Structured Routines

/-- One step at the vertex in `V`. -/
def countBody (V T one z0 KD CH EN STK OUT : ℕ) : Stmt :=
  .seq (.load (V + 2) KD V) <| .seq (.const (V + 3) 4) <|
  .seq (.alu .eq (V + 2) (V + 2) (V + 3)) <|
    .ite (V + 2) (.seq (.alu .add T V z0) (dfsProg T one CH EN STK OUT)) .skip

/-- **The traversals at the vertices of kind `4`** (variables `V, …, V + 3` and `T, …, T + 8`). -/
def countProg (V NV T one z0 KD CH EN STK OUT : ℕ) : Stmt :=
  .seq (.const (T + 1) 0) (forLoop V NV (V + 1) one (countBody V T one z0 KD CH EN STK OUT))

/-- The traversals at the vertices below `k` of kind `4`. -/
def countPref (kd : ℕ → ℕ) (Tr : ℕ → List ℕ) (k : ℕ) : List ℕ :=
  ((List.range k).filter fun v => kd v = 4).flatMap Tr

theorem countPref_succ (kd : ℕ → ℕ) (Tr : ℕ → List ℕ) (k : ℕ) :
    countPref kd Tr (k + 1) = countPref kd Tr k ++ if kd k = 4 then Tr k else [] := by
  rw [countPref, countPref, List.range_succ, List.filter_append, List.flatMap_append]
  by_cases h : kd k = 4 <;> simp [h]

variable {w : ℕ}

/-- A statement that does not push onto a live array keeps its length. -/
theorem CycCount.length_keep {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (h : WP w s Q σ)
    {A : ℕ}
    (hA : A ∈ σ.live) (hs : ¬ s.Pushes A) :
    WP w s (fun c σ' => Q c σ' ∧ (σ'.arr A).length = (σ.arr A).length) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, he.length_frame hA hs⟩

/-- The state after the vertices below `k`. -/
structure CountAt (V T STK OUT : ℕ) (kd : ℕ → ℕ) (Tr : ℕ → List ℕ) (σ : HState) (k : ℕ)
    (ρ : HState) : Prop where
  pos : ρ.var (T + 1) = (countPref kd Tr k).length
  out : (ρ.arr OUT).take (countPref kd Tr k).length = countPref kd Tr k
  outl : (ρ.arr OUT).length = (σ.arr OUT).length
  stkl : (ρ.arr STK).length = (σ.arr STK).length
  keeps : Keeps (fun x => V ≤ x ∧ x ≤ V + 3 ∨ T ≤ x ∧ x ≤ T + 8) (fun B => B = STK ∨ B = OUT) σ ρ
  live : ρ.live = σ.live
  used : ρ.used = σ.used

theorem CountAt.setVar {V T STK OUT : ℕ} {kd : ℕ → ℕ} {Tr : ℕ → List ℕ} {σ ρ : HState}
    {k x : ℕ} (h : CountAt V T STK OUT kd Tr σ k ρ) (hx : V ≤ x ∧ x ≤ V + 3) (hT : x ≠ T + 1)
    (v : ℕ) : CountAt V T STK OUT kd Tr σ k (ρ.setVar x v) :=
  ⟨by simp [Ne.symm hT, h.pos], by simpa using h.out, by simpa using h.outl,
    by simpa using h.stkl, h.keeps.setVar (Or.inl hx) v, by simpa using h.live,
    by simpa using h.used⟩

theorem length_countPref_mono (kd : ℕ → ℕ) (Tr : ℕ → List ℕ) {k m : ℕ} (h : k ≤ m) :
    (countPref kd Tr k).length ≤ (countPref kd Tr m).length := by
  induction m with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rfl
    · rw [countPref_succ, List.length_append]
      have := ih (by omega)
      omega

section Body

variable {V NV T one z0 KD CH EN STK OUT n : ℕ} {kd : ℕ → ℕ} {K Tr : ℕ → List ℕ}
  {D : ℕ → Prop} {L E : List ℕ} {σ : HState}

set_option maxHeartbeats 1000000 in
/-- One step of the traversals at the vertices of kind `4`. -/
theorem countBody_wp (hd : [KD, CH, EN, STK, OUT].Nodup) (hKD : σ.arr KD = tab n kd)
    (hK : ChildTab K L E D) (hCH : σ.arr CH = L) (hEN : σ.arr EN = E)
    (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr) (hD : ∀ v < n, kd v = 4 → D v)
    (hOUT : (countPref kd Tr n).length ≤ (σ.arr OUT).length)
    (hSTK : ∀ v < n, kd v = 4 → (Tr v).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w)
    (hSl : STK ∈ σ.live) (hwn : n + 4 < 2 ^ w) (h1 : σ.var one = 1) (h0 : σ.var z0 = 0)
    (hTV : V + 3 < T)
    (hvars : ∀ x ∈ [one, z0], (x < V ∨ V + 3 < x) ∧ (x < T ∨ T + 8 < x))
    {k : ℕ} {ρ : HState} (hk : k < n) (hI : CountAt V T STK OUT kd Tr σ k ρ)
    (hV : ρ.var V = k) :
    WP w (countBody V T one z0 KD CH EN STK OUT) (fun c ρ' =>
      c ≤ 5 + (if kd k = 4 then 16 * (Tr k).length + 6 else 0) ∧
      CountAt V T STK OUT kd Tr σ (k + 1) ρ') ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hKC, hKE, hKS, hKO⟩, ⟨hCE, hCS, hCO⟩, ⟨hES, hEO⟩, hSO, -⟩ := hd
  have hKD' : ρ.arr KD = tab n kd := by
    rw [hI.keeps.arr KD (by rintro (h | h) <;> contradiction), hKD]
  have d : V ≠ V + 2 ∧ V ≠ V + 3 ∧ V + 2 ≠ V + 3 ∧ T ≠ V + 2 ∧ T ≠ V + 3 ∧ T ≠ V ∧
      T + 1 ≠ V + 2 ∧ T + 1 ≠ V + 3 := by omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
  have z2 : (z0 = V + 2) = False := eq_false (by omega)
  have z3 : (z0 = V + 3) = False := eq_false (by omega)
  have h0' : ρ.var z0 = 0 := by rw [hI.keeps.var z0 (by omega), h0]
  wp_simp [countBody, hV, hKD', getD_tab kd hk, d1, d2, d3, z2, z3, h0']
  refine ⟨by simpa using hk, by omega, by split_ifs <;> omega, ?_⟩
  have hI' := ((hI.setVar (x := V + 2) ⟨by omega, by omega⟩ (by omega) (kd k)).setVar
    (x := V + 3) ⟨by omega, by omega⟩ (by omega) 4).setVar (x := V + 2) ⟨by omega, by omega⟩
    (by omega) (if kd k = 4 then 1 else 0)
  by_cases h4 : kd k = 4
  · simp only [h4, ↓reduceIte, one_ne_zero]
    refine ⟨by omega, ?_⟩
    simp only [h4, ↓reduceIte] at hI'
    have hn1 : one ≠ T + 1 := by omega
    set ρ2 := (((ρ.setVar (V + 2) 4).setVar (V + 3) 4).setVar (V + 2) 1).setVar T k with hρ2
    have a2 : ∀ X, X ≠ STK → X ≠ OUT → ρ2.arr X = σ.arr X := fun X a b => by
      rw [hρ2]; simp only [HState.setVar_arr]
      exact hI.keeps.arr X (by rintro (h | h) <;> contradiction)
    have hOl : (ρ2.arr OUT).length = (σ.arr OUT).length := by simp [hρ2, hI.outl]
    have hSl2 : (ρ2.arr STK).length = (σ.arr STK).length := by simp [hρ2, hI.stkl]
    have hmono := length_countPref_mono kd Tr (show k + 1 ≤ n by omega)
    rw [countPref_succ, ite_eq_left h4, List.length_append] at hmono
    have e1 : ρ2.var one = 1 := by
      rw [hρ2]; simp only [HState.setVar_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hI.keeps.var one (by omega), h1]
    refine (CycCount.length_keep (dfsProg_wp (T := T) (one := one) (CH := CH) (EN := EN)
      (STK := STK)
      (OUT := OUT)
      (σ := ρ2) (K := K) (Tr := Tr) (D := D) (L := L) (E := E)
      (A := countPref kd Tr k) (r := k) hK hTr (hD k hk h4) (Ne.symm hCS)
      (Ne.symm hES) (Ne.symm hCO) (Ne.symm hEO) hSO (by omega) e1
      (by rw [a2 CH hCS hCO, hCH]) (by rw [a2 EN hES hEO, hEN])
      (by simp [hρ2]) (by simp [hρ2, hI.pos, show T ≠ V + 1 by omega, show T ≠ V + 2 by omega])
      (by simpa [hρ2] using hI.out) (by rw [hOl]; omega) (by rw [hSl2]; exact hSTK k hk h4)
      (by rw [hOl, hSl2]; omega)) (A := STK) (by simpa [hρ2, hI.live] using hSl)
      (by simp [dfsProg, popRound, pushRound, Stmt.Pushes])).mono ?_
    rintro c τ ⟨⟨hc, hp, hA, hl, hK', hlv, hu⟩, hSl'⟩
    have e : countPref kd Tr (k + 1) = countPref kd Tr k ++ Tr k := by
      rw [countPref_succ, ite_eq_left h4]
    refine ⟨by omega, ⟨by rw [e, List.length_append, hp], by rw [e, List.length_append]; exact hA,
      by rw [hl, hOl], by rw [hSl', hSl2], ?_, by rw [hlv]; simp [hρ2, hI.live],
      by rw [hu]; simp [hρ2, hI.used]⟩⟩
    have K1 : Keeps (fun x => V ≤ x ∧ x ≤ V + 3 ∨ T ≤ x ∧ x ≤ T + 8)
        (fun B => B = STK ∨ B = OUT) σ ρ2 := by
      rw [hρ2]
      exact (((hI.keeps.setVar (Or.inl ⟨by omega, by omega⟩) _).setVar
        (Or.inl ⟨by omega, by omega⟩) _).setVar (Or.inl ⟨by omega, by omega⟩) _).setVar
        (Or.inr ⟨le_rfl, by omega⟩) _
    exact K1.trans (hK'.mono (fun x hx => Or.inr ⟨by omega, hx.2⟩) fun B hB => hB)
  · simp only [h4, ↓reduceIte] at hI' ⊢
    refine ⟨by omega, ?_⟩
    have e : countPref kd Tr (k + 1) = countPref kd Tr k := by
      rw [countPref_succ]; simp [h4]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hI'
    exact ⟨by rw [e]; exact p1, by rw [e]; exact p2, p3, p4, p5, p6, p7⟩

theorem sum_countPref (kd : ℕ → ℕ) (Tr : ℕ → List ℕ) : ∀ m,
    ∑ k ∈ range m, (if kd k = 4 then (Tr k).length else 0) = (countPref kd Tr m).length
  | 0 => by simp [countPref]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_countPref kd Tr m, countPref_succ, List.length_append]
    split_ifs <;> simp

set_option maxHeartbeats 1000000 in
/-- **The contract of the traversals at the vertices of kind `4`.** -/
theorem countProg_wp (hd : [KD, CH, EN, STK, OUT].Nodup) (hKD : σ.arr KD = tab n kd)
    (hK : ChildTab K L E D) (hCH : σ.arr CH = L) (hEN : σ.arr EN = E)
    (hTr : ∀ v, D v → Tr v = v :: (K v).flatMap Tr) (hD : ∀ v < n, kd v = 4 → D v)
    (hOUT : (countPref kd Tr n).length ≤ (σ.arr OUT).length)
    (hSTK : ∀ v < n, kd v = 4 → (Tr v).length ≤ (σ.arr STK).length)
    (hw : L.length + E.length + (σ.arr OUT).length + (σ.arr STK).length + 1 < 2 ^ w)
    (hSl : STK ∈ σ.live) (hwn : n + 4 < 2 ^ w) (hNV : σ.var NV = n) (h1 : σ.var one = 1)
    (h0 : σ.var z0 = 0) (hTV : V + 3 < T)
    (hvars : ∀ x ∈ [NV, one, z0], (x < V ∨ V + 3 < x) ∧ (x < T ∨ T + 8 < x)) :
    WP w (countProg V NV T one z0 KD CH EN STK OUT) (fun c τ =>
      c ≤ 14 * n + 16 * (countPref kd Tr n).length + 5 ∧
      CountAt V T STK OUT kd Tr σ n τ) σ := by
  have hv := hvars
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  have hv2 : ∀ x ∈ [one, z0], (x < V ∨ V + 3 < x) ∧ (x < T ∨ T + 8 < x) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hA : ∀ x, (countBody V T one z0 KD CH EN STK OUT).Assigns x →
      V + 2 ≤ x ∧ x ≤ V + 3 ∨ T ≤ x ∧ x ≤ T + 8 := by
    intro x hx
    simp only [countBody, dfsProg, popRound, pushRound, Stmt.Assigns, or_false, false_or] at hx
    omega
  have eNV : (σ.setVar (T + 1) 0).var NV = n := by
    simp only [HState.setVar_apply]; split_ifs <;> omega
  have e1 : (σ.setVar (T + 1) 0).var one = 1 := by
    simp only [HState.setVar_apply]; split_ifs <;> omega
  rw [countProg, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp n (fun k ρ => CountAt V T STK OUT kd Tr σ k ρ)
    (fun k => 5 + (if kd k = 4 then 16 * (Tr k).length + 6 else 0)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun h => by have := hA V h; omega)
    (fun h => by have := hA NV h; omega) (fun h => by have := hA one h; omega) eNV e1 (by omega)
    (fun k ρ v h => h.setVar ⟨le_rfl, by omega⟩ (by omega) v)
    (fun k ρ v h => h.setVar ⟨by omega, by omega⟩ (by omega) v)
    ⟨by simp [countPref], by simp [countPref], by simp, by simp,
      (Keeps.refl σ).setVar (Or.inr ⟨by omega, by omega⟩) 0, by simp, by simp⟩
    (fun k ρ hk hI hi _ _ => countBody_wp hd hKD hK hCH hEN hTr hD hOUT hSTK hw hSl hwn h1 h0
      hTV hv2 hk hI hi) ?_
  rintro c ρ hc hI - - - -
  refine ⟨?_, hI⟩
  have hs := sum_countPref kd Tr n
  have hle : ∑ k ∈ range n, (5 + (if kd k = 4 then 16 * (Tr k).length + 6 else 0) + 3) ≤
      ∑ k ∈ range n, (14 + 16 * (if kd k = 4 then (Tr k).length else 0)) :=
    Finset.sum_le_sum fun k _ => by split_ifs <;> omega
  have hR : ∑ k ∈ range n, (14 + 16 * (if kd k = 4 then (Tr k).length else 0)) =
      14 * n + 16 * (countPref kd Tr n).length := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp [Nat.mul_comm]
  omega

end Body

end GraphLinear.KernelMachine
