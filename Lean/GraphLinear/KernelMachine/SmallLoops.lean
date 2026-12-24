import GraphLinear.KernelMachine.Scatter

/-!
# The small relation on the machine: the loops over the arcs

Three counting loops of the stage `small`, stated for arrays given as tables and for a window
of variables `b, …, b + 19`: the counter `b`, the flag `b + 1`, the constant one in `b + 2`, the
number of rounds in `b + 3`, a number `U` in `b + 4`, temporaries from `b + 5` on.

* `pairLoop_wp`: for every arc `j` whose two ends are flagged, the entry
  `P[tail] * U + P[head]` of the pair table receives the record rank of `j`;
* `iotaLoop_wp`: `K[i] := i` for `i < N`;
* `arcKeyLoop_wp`: the keys of the events `U + j` of the arcs: for an arc from a flagged vertex
  to an unflagged one, the index `P[tail]` of its tail and one more than the position `NP[head]`
  of its head; the first key `U` for the other arcs.
-/

namespace GraphLinear.KernelMachine.Scatter

open Finset Machine Structured Routines

variable {w : ℕ}

/-- The window of variables `b, …, b + 19` of the loops. -/
def W20 (b z : ℕ) : Prop := b ≤ z ∧ z < b + 20

/-- The body of the pair loop. -/
def pairBody (b TL HD FL P RR D : ℕ) : Stmt :=
  .seq (.load (b + 5) TL b) <| .seq (.load (b + 6) HD b) <| .seq (.load (b + 7) FL (b + 5)) <|
    .seq (.load (b + 8) FL (b + 6)) <| .seq (.alu .mul (b + 9) (b + 7) (b + 8)) <| .ite (b + 9)
      (.seq (.load (b + 10) P (b + 5)) <| .seq (.load (b + 11) P (b + 6)) <|
        .seq (.alu .mul (b + 10) (b + 10) (b + 4)) <| .seq (.alu .add (b + 10) (b + 10) (b + 11)) <|
          .seq (.load (b + 12) RR b) (.store D (b + 10) (b + 12))) .skip

/-- **The pair loop**, in `15 N + 3` operations. -/
theorem pairLoop_wp {b TL HD FL P RR D N B U n : ℕ} {tl hd f pp rr g g' : ℕ → ℕ} {σ : HState}
    (hTD : TL ≠ D) (hHD : HD ≠ D) (hFD : FL ≠ D) (hPD : P ≠ D) (hRD : RR ≠ D)
    (h1 : σ.var (b + 2) = 1) (hN : σ.var (b + 3) = N) (hu : σ.var (b + 4) = U)
    (hTL : σ.arr TL = tab N tl) (hHDv : σ.arr HD = tab N hd) (hFL : σ.arr FL = tab n f)
    (hP : σ.arr P = tab n pp) (hRR : σ.arr RR = tab N rr) (hDv : σ.arr D = tab B g)
    (hth : ∀ j < N, tl j < n ∧ hd j < n) (hf : ∀ v < n, f v ≤ 1)
    (hidx : ∀ j < N, f (tl j) * f (hd j) ≠ 0 → pp (tl j) * U + pp (hd j) < B)
    (hg' : ∀ j < N, f (tl j) * f (hd j) ≠ 0 → g' (pp (tl j) * U + pp (hd j)) = rr j)
    (hB : B < 2 ^ w) (hw : N + 1 < 2 ^ w) :
    WP w (forLoop b (b + 3) (b + 1) (b + 2) (pairBody b TL HD FL P RR D))
      (fun c τ => c ≤ 15 * N + 3 ∧ τ.arr D = tab B (fun k =>
        if k ∈ ((range N).filter fun j => f (tl j) * f (hd j) ≠ 0).image
          (fun j => pp (tl j) * U + pp (hd j)) then g' k else g k) ∧
      Keeps (W20 b) (· = D) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hloop : WP w (forLoop b (b + 3) (b + 1) (b + 2) (pairBody b TL HD FL P RR D))
      (fun c τ => c ≤ 15 * N + 3 ∧ τ.arr D = tab B (fun k =>
        if k ∈ ((range N).filter fun j => f (tl j) * f (hd j) ≠ 0).image
          (fun j => pp (tl j) * U + pp (hd j)) then g' k else g k)) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr D = tab B (fun m =>
        if m ∈ ((range k).filter fun j => f (tl j) * f (hd j) ≠ 0).image
          (fun j => pp (tl j) * U + pp (hd j)) then g' m else g m) ∧
        ρ.arr TL = tab N tl ∧ ρ.arr HD = tab N hd ∧ ρ.arr FL = tab n f ∧ ρ.arr P = tab n pp ∧
        ρ.arr RR = tab N rr ∧ ρ.var (b + 4) = U) 12 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp [pairBody, Stmt.Assigns]) (by simp [pairBody, Stmt.Assigns])
      (by simp [pairBody, Stmt.Assigns]) hN h1 hw
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨by simpa using hDv, hTL, hHDv, hFL, hP, hRR, hu⟩
      (fun k ρ hk ⟨hD', hT', hH', hF', hP', hR', hu'⟩ hi _ _ => ?_)
      (fun c ρ hc ⟨hD', _⟩ _ _ _ _ => ⟨by omega, hD'⟩)
    obtain ⟨htk, hhk⟩ := hth k hk
    have hfx := hf _ htk
    have hfy := hf _ hhk
    wp_simp [pairBody, hi, hT', hH', hF', hP', hR', hD', hu', getD_tab _ hk, getD_tab _ htk,
      getD_tab _ hhk, length_tab, hTD, hHD, hFD, hPD, hRD]
    refine ⟨hk, hk, htk, hhk, by nlinarith, ?_⟩
    have hmem : ∀ m, m ∈ ((range (k + 1)).filter fun j => f (tl j) * f (hd j) ≠ 0).image
        (fun j => pp (tl j) * U + pp (hd j)) ↔
        m ∈ ((range k).filter fun j => f (tl j) * f (hd j) ≠ 0).image
          (fun j => pp (tl j) * U + pp (hd j)) ∨
        (f (tl k) * f (hd k) ≠ 0 ∧ m = pp (tl k) * U + pp (hd k)) := fun m => by
      simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨j, ⟨hj, hc⟩, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Or.inl ⟨j, ⟨hj, hc⟩, rfl⟩
        · exact Or.inr ⟨hc, rfl⟩
      · rintro (⟨j, ⟨hj, hc⟩, rfl⟩ | ⟨hc, rfl⟩)
        · exact ⟨j, ⟨by omega, hc⟩, rfl⟩
        · exact ⟨k, ⟨by omega, hc⟩, rfl⟩
    split_ifs with hc
    · refine ⟨by norm_num, tab_congr fun m _ => ?_⟩
      have h' : m ∈ ((range (k + 1)).filter fun j => f (tl j) * f (hd j) ≠ 0).image
          (fun j => pp (tl j) * U + pp (hd j)) ↔
          m ∈ ((range k).filter fun j => f (tl j) * f (hd j) ≠ 0).image
            (fun j => pp (tl j) * U + pp (hd j)) := by
        rw [hmem]
        simp [hc]
      simp only [ne_eq] at h'
      simp only [h']
    · have hik := hidx k hk hc
      refine ⟨htk, hhk, by omega, by omega, hk, hik, by norm_num, ?_⟩
      rw [set_tab]
      refine tab_congr fun m _ => ?_
      by_cases hm : m = pp (tl k) * U + pp (hd k)
      · have h' : m ∈ ((range (k + 1)).filter fun j => f (tl j) * f (hd j) ≠ 0).image
            (fun j => pp (tl j) * U + pp (hd j)) := (hmem m).2 (Or.inr ⟨hc, hm⟩)
        simp only [ne_eq] at h'
        rw [hm, Function.update_self]
        rw [hm] at h'
        simp only [h', ↓reduceIte, hg' k hk hc]
      · rw [Function.update_of_ne hm]
        have h' : m ∈ ((range (k + 1)).filter fun j => f (tl j) * f (hd j) ≠ 0).image
            (fun j => pp (tl j) * U + pp (hd j)) ↔
            m ∈ ((range k).filter fun j => f (tl j) * f (hd j) ≠ 0).image
              (fun j => pp (tl j) * U + pp (hd j)) := by
          rw [hmem]
          simp [hm]
        simp only [ne_eq] at h'
        simp only [h']
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, pairBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hD'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hD', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop, pairBody,
    Stmt.Reads]) (by simp [forLoop, pairBody, Stmt.Prints]) (by simp [forLoop, pairBody,
    Stmt.Moves]), hf.live, hu⟩
  · simp [forLoop, pairBody, Stmt.Assigns] at hy
    simp only [W20]
    omega
  · simpa [forLoop, pairBody, Stmt.Writes] using hB

/-- The body of the loop `K[i] := i`. -/
def iotaBody (b K : ℕ) : Stmt := .store K b b

/-- **The loop `K[i] := i`**, in `4 N + 3` operations. -/
theorem iotaLoop_wp {b K N M : ℕ} {g : ℕ → ℕ} {σ : HState}
    (h1 : σ.var (b + 2) = 1) (hN : σ.var (b + 3) = N) (hK : σ.arr K = tab M g) (hNM : N ≤ M)
    (hw : N + 1 < 2 ^ w) :
    WP w (forLoop b (b + 3) (b + 1) (b + 2) (iotaBody b K))
      (fun c τ => c ≤ 4 * N + 3 ∧ τ.arr K = tab M (fun e => if e < N then e else g e) ∧
      Keeps (W20 b) (· = K) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hloop : WP w (forLoop b (b + 3) (b + 1) (b + 2) (iotaBody b K))
      (fun c τ => c ≤ 4 * N + 3 ∧ τ.arr K = tab M (fun e => if e < N then e else g e)) σ := by
    refine forLoop_wp_const N (fun k ρ => ρ.arr K = tab M (fun e => if e < k then e else g e))
      1 (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [iotaBody, Stmt.Assigns])
      (by simp [iotaBody, Stmt.Assigns]) (by simp [iotaBody, Stmt.Assigns]) hN h1 hw
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h) (by simpa using hK)
      (fun k ρ hk hK' hi _ _ => ?_) (fun c ρ hc hK' _ _ _ _ => ⟨by omega, hK'⟩)
    wp_simp [iotaBody, hi, hK', length_tab]
    refine ⟨by omega, le_rfl, ?_⟩
    rw [set_tab]
    refine tab_congr fun e _ => ?_
    by_cases he : e = k
    · subst he
      simp
    · rw [Function.update_of_ne he]
      have : e < k + 1 ↔ e < k := by omega
      simp only [this]
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, iotaBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hK'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hK', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop, iotaBody,
    Stmt.Reads]) (by simp [forLoop, iotaBody, Stmt.Prints]) (by simp [forLoop, iotaBody,
    Stmt.Moves]), hf.live, hu⟩
  · simp [forLoop, iotaBody, Stmt.Assigns] at hy
    simp only [W20]
    omega
  · simpa [forLoop, iotaBody, Stmt.Writes] using hB

/-- The body of the loop of the keys of the arcs. -/
def arcKeyBody (b TL HD FL P NP K1 K2 : ℕ) : Stmt :=
  .seq (.load (b + 5) TL b) <| .seq (.load (b + 6) HD b) <| .seq (.load (b + 7) FL (b + 5)) <|
    .seq (.load (b + 8) FL (b + 6)) <| .seq (.alu .add (b + 9) b (b + 4)) <|
    .seq (.alu .lt (b + 10) (b + 8) (b + 7)) <| .ite (b + 10)
      (.seq (.load (b + 11) P (b + 5)) <| .seq (.store K1 (b + 9) (b + 11)) <|
        .seq (.load (b + 12) NP (b + 6)) <| .seq (.alu .add (b + 12) (b + 12) (b + 2)) <|
          .store K2 (b + 9) (b + 12))
      (.store K1 (b + 9) (b + 4))

/-- **The loop of the keys of the arcs**, in `15 N + 3` operations. -/
theorem arcKeyLoop_wp {b TL HD FL P NP K1 K2 N M U n : ℕ} {tl hd f pp np f1 f2 : ℕ → ℕ}
    {σ : HState} (hK : K1 ≠ K2) (hT1 : TL ≠ K1) (hH1 : HD ≠ K1) (hF1 : FL ≠ K1) (hP1 : P ≠ K1)
    (hN1 : NP ≠ K1) (hT2 : TL ≠ K2) (hH2 : HD ≠ K2) (hF2 : FL ≠ K2) (hP2 : P ≠ K2)
    (hN2 : NP ≠ K2)
    (h1 : σ.var (b + 2) = 1) (hN : σ.var (b + 3) = N) (hu : σ.var (b + 4) = U)
    (hTL : σ.arr TL = tab N tl) (hHDv : σ.arr HD = tab N hd) (hFL : σ.arr FL = tab n f)
    (hP : σ.arr P = tab n pp) (hNP : σ.arr NP = tab n np) (hK1 : σ.arr K1 = tab M f1)
    (hK2 : σ.arr K2 = tab M f2) (hth : ∀ j < N, tl j < n ∧ hd j < n) (hM : U + N ≤ M)
    (hnp : ∀ v < n, np v + 1 < 2 ^ w) (hw : U + N + 1 < 2 ^ w) :
    WP w (forLoop b (b + 3) (b + 1) (b + 2) (arcKeyBody b TL HD FL P NP K1 K2))
      (fun c τ => c ≤ 15 * N + 3 ∧
        τ.arr K1 = tab M (fun e => if U ≤ e ∧ e < U + N then
          (if f (hd (e - U)) < f (tl (e - U)) then pp (tl (e - U)) else U) else f1 e) ∧
        τ.arr K2 = tab M (fun e => if U ≤ e ∧ e < U + N ∧ f (hd (e - U)) < f (tl (e - U)) then
          np (hd (e - U)) + 1 else f2 e) ∧
      Keeps (W20 b) (fun B => B = K1 ∨ B = K2) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have hloop : WP w (forLoop b (b + 3) (b + 1) (b + 2) (arcKeyBody b TL HD FL P NP K1 K2))
      (fun c τ => c ≤ 15 * N + 3 ∧
        τ.arr K1 = tab M (fun e => if U ≤ e ∧ e < U + N then
          (if f (hd (e - U)) < f (tl (e - U)) then pp (tl (e - U)) else U) else f1 e) ∧
        τ.arr K2 = tab M (fun e => if U ≤ e ∧ e < U + N ∧ f (hd (e - U)) < f (tl (e - U)) then
          np (hd (e - U)) + 1 else f2 e)) σ := by
    have i1 : σ.arr K1 = tab M (fun e => if U ≤ e ∧ e < U + 0 then
        (if f (hd (e - U)) < f (tl (e - U)) then pp (tl (e - U)) else U) else f1 e) := by
      rw [hK1]
      refine tab_congr fun e _ => ?_
      split_ifs <;> omega
    have i2 : σ.arr K2 = tab M (fun e => if U ≤ e ∧ e < U + 0 ∧ f (hd (e - U)) < f (tl (e - U))
        then np (hd (e - U)) + 1 else f2 e) := by
      rw [hK2]
      refine tab_congr fun e _ => ?_
      split_ifs <;> omega
    refine forLoop_wp_const N (fun k ρ =>
        ρ.arr K1 = tab M (fun e => if U ≤ e ∧ e < U + k then
          (if f (hd (e - U)) < f (tl (e - U)) then pp (tl (e - U)) else U) else f1 e) ∧
        ρ.arr K2 = tab M (fun e => if U ≤ e ∧ e < U + k ∧ f (hd (e - U)) < f (tl (e - U)) then
          np (hd (e - U)) + 1 else f2 e) ∧
        ρ.arr TL = tab N tl ∧ ρ.arr HD = tab N hd ∧ ρ.arr FL = tab n f ∧ ρ.arr P = tab n pp ∧
        ρ.arr NP = tab n np ∧ ρ.var (b + 4) = U) 12 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp [arcKeyBody, Stmt.Assigns]) (by simp [arcKeyBody, Stmt.Assigns])
      (by simp [arcKeyBody, Stmt.Assigns]) hN h1 (by omega)
      (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
      ⟨i1, i2, hTL, hHDv, hFL, hP, hNP, hu⟩
      (fun k ρ hk ⟨hK1', hK2', hT', hH', hF', hP', hN', hu'⟩ hi _ hone => ?_)
      (fun c ρ hc ⟨hK1', hK2', _⟩ _ _ _ _ => ⟨by omega, hK1', hK2'⟩)
    obtain ⟨htk, hhk⟩ := hth k hk
    have hnk := hnp _ hhk
    have hlt : k + U < M := by omega
    have hs : ∀ e, U ≤ e ∧ e < U + (k + 1) ↔ (U ≤ e ∧ e < U + k) ∨ e = k + U := fun e => by
      omega
    have h1 : U ≤ k + U ∧ k + U < U + (k + 1) := by omega
    by_cases hc : f (hd k) < f (tl k)
    · wp_simp [arcKeyBody, hi, hT', hH', hF', hP', hN', hK1', hK2', hu', hone, getD_tab _ hk,
        getD_tab _ htk, getD_tab _ hhk, length_tab, hK, Ne.symm hK, hT1, hH1, hF1, hP1, hN1, hT2,
        hH2, hF2, hP2, hN2, hc]
      refine ⟨hk, hk, htk, hhk, by omega, by omega, htk, hlt, hhk, hnk, hlt, le_rfl, ?_, ?_⟩
      · rw [set_tab]
        refine tab_congr fun e _ => ?_
        by_cases he : e = k + U
        · rw [he, Function.update_self]
          simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel, hc]
        · rw [Function.update_of_ne he]
          simp only [hs, he, or_false]
      · rw [set_tab]
        refine tab_congr fun e _ => ?_
        by_cases he : e = k + U
        · rw [he, Function.update_self]
          have h2 : U ≤ k + U ∧ k + U < U + (k + 1) ∧
              f (hd (k + U - U)) < f (tl (k + U - U)) := by
            rw [Nat.add_sub_cancel]
            exact ⟨h1.1, h1.2, hc⟩
          simp only [h2, Nat.add_sub_cancel, hc, true_and, ↓reduceIte]
        · rw [Function.update_of_ne he]
          have : U ≤ e ∧ e < U + (k + 1) ∧ f (hd (e - U)) < f (tl (e - U)) ↔
              U ≤ e ∧ e < U + k ∧ f (hd (e - U)) < f (tl (e - U)) := by omega
          simp only [this]
    · wp_simp [arcKeyBody, hi, hT', hH', hF', hP', hN', hK1', hK2', hu', hone, getD_tab _ hk,
        getD_tab _ htk, getD_tab _ hhk, length_tab, hK, Ne.symm hK, hT1, hH1, hF1, hP1, hN1, hT2,
        hH2, hF2, hP2, hN2, hc]
      refine ⟨hk, hk, htk, hhk, by omega, hlt, by norm_num, ?_, ?_⟩
      · rw [set_tab]
        refine tab_congr fun e _ => ?_
        by_cases he : e = k + U
        · rw [he, Function.update_self]
          simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel, hc]
        · rw [Function.update_of_ne he]
          simp only [hs, he, or_false]
      · refine tab_congr fun e _ => ?_
        by_cases he : e = k + U
        · rw [he]
          simp only [Nat.add_sub_cancel]
          split_ifs <;> first | rfl | omega
        · have : U ≤ e ∧ e < U + (k + 1) ∧ f (hd (e - U)) < f (tl (e - U)) ↔
              U ≤ e ∧ e < U + k ∧ f (hd (e - U)) < f (tl (e - U)) := by omega
          simp only [this]
  refine (hloop.frame'.used_frame fun B _ => by
    simp [forLoop, arcKeyBody, Stmt.Pushes]).mono fun c τ ⟨⟨⟨hc, hK1', hK2'⟩, hf⟩, hu⟩ => ?_
  refine ⟨hc, hK1', hK2', hf.keeps (fun y hy => ?_) (fun B hB => ?_) (by simp [forLoop,
    arcKeyBody, Stmt.Reads]) (by simp [forLoop, arcKeyBody, Stmt.Prints]) (by simp [forLoop,
    arcKeyBody, Stmt.Moves]), hf.live, hu⟩
  · simp [forLoop, arcKeyBody, Stmt.Assigns] at hy
    simp only [W20]
    omega
  · simp [forLoop, arcKeyBody, Stmt.Writes] at hB
    omega

end GraphLinear.KernelMachine.Scatter
