import GraphLinear.Dense.RefinePairs
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.IncidenceFill
import GraphLinear.Structured.Runs

/-!
# Refinement by a marked set: the passes over the marked rows

The two passes of the refinement stage that read the incidence lists (offsets `a + 3`, entries
`a + 2`) of the marked vertices only. With `n` in the variable `t`, the constant `1` in
`t + 4`, the marks in the array `mk` and the colours in the array `s`:

* `sumPass`: the number `∑_{x < n} deg x · mark x` of incidences of the marked vertices into the
  variable `v + 20` and `n + 1` into `v + 34`, in at most `10 n + 5` operations (`sumPass_wp`);
* `pairPass`: the targets and the colours of these incidences (`pairs`) into the arrays `e` and
  `e + 1`, in at most `13 n + 8 D + 4` operations for `D` incidences (`pairPass_wp`).

They use the variables `v + 20, …, v + 34`; `pairPass` keeps `v + 20`.
-/

namespace GraphLinear.Dense.RefineStage

open Machine Structured Routines

variable {w : ℕ}

/-- The variables `t` and `t + 4` of the incidence lists are not scratch variables. -/
theorem t_ne {t v i : ℕ} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hi : i < 200) : (t = v + i) ↔ False :=
  iff_false_intro (by omega)

theorem t4_ne {t v i : ℕ} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hi : i < 200) :
    (t + 4 = v + i) ↔ False :=
  iff_false_intro (by omega)

/-! ### The degree of the marked vertex -/

/-- The number of incidences of `x` read by the passes: its degree when it is marked. -/
def cnt (H : List (ℕ × ℕ)) (mark : ℕ → ℕ) (x : ℕ) : ℕ := Incidence.deg H x * mark x

/-- `v + 27 := deg x · mark x` and `v + 24 := off x` for the vertex `x` in `v + 21`. -/
def degRound (t a v mk : ℕ) : Stmt :=
  .seq (.load (v + 23) mk (v + 21)) <| .seq (.load (v + 24) (a + 3) (v + 21)) <|
  .seq (.alu .add (v + 25) (v + 21) (t + 4)) <| .seq (.load (v + 26) (a + 3) (v + 25)) <|
  .seq (.alu .sub (v + 27) (v + 26) (v + 24)) (.alu .mul (v + 27) (v + 27) (v + 23))

/-- One round of `sumPass`. -/
def sumRound (t a v mk : ℕ) : Stmt :=
  .seq (degRound t a v mk) (.alu .add (v + 20) (v + 20) (v + 27))

/-- The number of incidences of the marked vertices into `v + 20`, and `n + 1` into `v + 34`. -/
def sumPass (t a v mk : ℕ) : Stmt :=
  .seq (.const (v + 20) 0) <| .seq (forLoop (v + 21) t (v + 22) (t + 4) (sumRound t a v mk))
    (.alu .add (v + 34) t (t + 4))

theorem sumPass_core {t a v mk n : ℕ} {H : List (ℕ × ℕ)} {mark : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H)) (hmk : σ.arr mk = tab n mark)
    (hdeg : ∀ x < n, Incidence.deg H x ≤ n) (hmark : ∀ x < n, mark x ≤ 1)
    (hw : n + 1 + ∑ x ∈ Finset.range n, cnt H mark x < 2 ^ w) :
    WP w (sumPass t a v mk) (fun k τ => k ≤ 10 * n + 5 ∧
      τ.var (v + 20) = ∑ x ∈ Finset.range n, cnt H mark x ∧ τ.var (v + 34) = n + 1) σ := by
  have htv : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => t_ne ht hi
  set S : ℕ → ℕ := fun k => ∑ x ∈ Finset.range k, cnt H mark x with hS
  have hSle : ∀ k ≤ n, S k ≤ S n := fun k hk =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  rw [sumPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine forLoop_wp_const n (fun k ρ => ρ.arr = σ.arr ∧ ρ.var (v + 20) = S k) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [sumRound, degRound, Stmt.Assigns])
    (by simp [sumRound, degRound, Stmt.Assigns]; omega)
    (by simp [sumRound, degRound, Stmt.Assigns]; omega)
    (by simp [htv, hn]) (by simp [htv, h1]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, by simp [hS]⟩ (fun k ρ hk ⟨hA, hV⟩ hi hl ho => ?_)
    (fun c ρ hc ⟨hA, hV⟩ _ _ hl ho => ?_)
  · have hS1 : S k + Incidence.deg H k * mark k ≤ ∑ x ∈ Finset.range n, cnt H mark x := by
      have := hSle (k + 1) hk
      simp only [hS, Finset.sum_range_succ] at this
      exact this
    have hd := hdeg k hk
    have hm : Incidence.deg H k * mark k ≤ Incidence.deg H k :=
      (Nat.mul_le_mul_left _ (hmark k hk)).trans_eq (mul_one _)
    wp_simp [sumRound, degRound, hA, hV, hi, ho, hOFF, hmk, getD_tab _ hk,
      getD_tab _ (show k < n + 1 by omega), getD_tab _ (show k + 1 < n + 1 by omega),
      Incidence.off_succ, Nat.add_sub_cancel_left, htv, Nat.reduceLT, length_tab]
    refine ⟨hk, by omega, by omega, by omega, by omega, by omega, by omega, le_rfl, ?_⟩
    simp [hS, Finset.sum_range_succ, cnt]
  · wp_simp [hl, ho, htv, Nat.reduceLT]
    refine ⟨by omega, by omega, ?_⟩
    simpa [hS] using hV

/-- The pass `sumPass` with its frame: it changes only the variables `v + 20, …, v + 34`. -/
theorem sumPass_wp {t a v mk n : ℕ} {H : List (ℕ × ℕ)} {mark : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H)) (hmk : σ.arr mk = tab n mark)
    (hdeg : ∀ x < n, Incidence.deg H x ≤ n) (hmark : ∀ x < n, mark x ≤ 1)
    (hw : n + 1 + ∑ x ∈ Finset.range n, cnt H mark x < 2 ^ w) :
    WP w (sumPass t a v mk) (fun k τ => k ≤ 10 * n + 5 ∧
      τ.var (v + 20) = ∑ x ∈ Finset.range n, cnt H mark x ∧ τ.var (v + 34) = n + 1 ∧
      Keeps (win v 20 35) (fun _ => False) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((sumPass_core ht hn h1 hOFF hmk hdeg hmark hw).frame').used_frame
    fun B _ => by simp [sumPass, sumRound, degRound, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, h20, h34⟩, hf⟩, hu⟩ => ⟨hc, h20, h34, hf.keeps (fun x h => by
        simp only [sumPass, sumRound, degRound, forLoop, Stmt.Assigns] at h
        simp only [win]; omega)
      (fun B h => by simp [sumPass, sumRound, degRound, forLoop, Stmt.Writes] at h)
      (by simp [sumPass, sumRound, degRound, forLoop, Stmt.Reads])
      (by simp [sumPass, sumRound, degRound, forLoop, Stmt.Prints])
      (by simp [sumPass, sumRound, degRound, forLoop, Stmt.Moves]), hf.live, hu⟩

/-! ### The incidences of the marked vertices -/

/-- One round of the inner loop of `pairPass`, for the position `j` (in `v + 30`) of the row of
`x`: `TGT[p] := N[off x + j]`, `COL[p] := col x`, `p := p + 1` (`p` in `v + 28`). -/
def pairInner (t a v TGT COL : ℕ) : Stmt :=
  .seq (.alu .add (v + 32) (v + 24) (v + 30)) <| .seq (.load (v + 33) (a + 2) (v + 32)) <|
  .seq (.store TGT (v + 28) (v + 33)) <| .seq (.store COL (v + 28) (v + 29))
    (.alu .add (v + 28) (v + 28) (t + 4))

/-- One round of `pairPass`: the incidences of the vertex `x` in `v + 21` when it is marked. -/
def pairRound (t a v TGT COL s mk : ℕ) : Stmt :=
  .seq (degRound t a v mk) <| .seq (.load (v + 29) s (v + 21)) <|
    forLoop (v + 30) (v + 27) (v + 31) (t + 4) (pairInner t a v TGT COL)

/-- The targets (array `TGT`) and the colours (array `COL`) of the incidences of the marked
vertices. -/
def pairPass (t a v TGT COL s mk : ℕ) : Stmt :=
  .seq (.const (v + 28) 0) (forLoop (v + 21) t (v + 22) (t + 4) (pairRound t a v TGT COL s mk))

theorem cnt_eq_length_block {H : List (ℕ × ℕ)} {mark col : ℕ → ℕ} {x : ℕ} (hm : mark x ≤ 1) :
    cnt H mark x = (block (Incidence.row H) mark col x).length := by
  rw [length_block, cnt, Incidence.deg]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h | h <;> simp [h]

theorem length_pairs_eq_sum {H : List (ℕ × ℕ)} {mark col : ℕ → ℕ} {n k : ℕ}
    (hmark : ∀ x < n, mark x ≤ 1) (hk : k ≤ n) :
    (pairs (Incidence.row H) mark col k).length = ∑ x ∈ Finset.range k, cnt H mark x := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [pairs_succ, List.length_append, ih (by omega), Finset.sum_range_succ,
      cnt_eq_length_block (hmark k (by omega))]

/-- A position of a list whose entry agrees with an entry of another list is in range. -/
theorem lt_length_of_getElem? {l l' : List ℕ} {i j : ℕ} (h : l[i]? = l'[j]?)
    (hj : j < l'.length) : i < l.length := by
  by_contra hi
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hj] at h
  simp at h

/-- The inner loop of `pairPass` stores `N` incidences from the position `q` on: the targets
`f (q + j)` read from the entries at `b + j`, and the colour `c₀`. -/
theorem pairLoop_wp {t a v TGT COL N q b c₀ D : ℕ} {f g : ℕ → ℕ} {ρ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (h27 : ρ.var (v + 27) = N) (ho : ρ.var (t + 4) = 1)
    (h24 : ρ.var (v + 24) = b) (h29 : ρ.var (v + 29) = c₀) (hp : ρ.var (v + 28) = q)
    (hT : ρ.arr TGT = tab D fun i => if i < q then f i else 0)
    (hC : ρ.arr COL = tab D fun i => if i < q then g i else 0)
    (hN : ∀ j < N, (ρ.arr (a + 2))[b + j]? = some (f (q + j)))
    (hg : ∀ j < N, g (q + j) = c₀) (hq : q + N ≤ D) (hwb : b + N ≤ 2 ^ w)
    (hwD : D + 1 < 2 ^ w)
    (h2T : a + 2 ≠ TGT) (h2C : a + 2 ≠ COL) (hTC : TGT ≠ COL) :
    WP w (forLoop (v + 30) (v + 27) (v + 31) (t + 4) (pairInner t a v TGT COL))
      (fun c τ => c ≤ 8 * N + 3 ∧ τ.var (v + 28) = q + N ∧
        (τ.arr TGT = tab D fun i => if i < q + N then f i else 0) ∧
        (τ.arr COL = tab D fun i => if i < q + N then g i else 0) ∧
        ∀ B, B ≠ TGT → B ≠ COL → τ.arr B = ρ.arr B) ρ := by
  have htv : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => t_ne ht hi
  refine ((?_ : WP w _ (fun c τ => c ≤ 8 * N + 3 ∧ τ.var (v + 28) = q + N ∧
      (τ.arr TGT = tab D fun i => if i < q + N then f i else 0) ∧
      (τ.arr COL = tab D fun i => if i < q + N then g i else 0)) ρ).frame').mono
    fun c τ ⟨⟨hc, hp', hT', hC'⟩, hf⟩ => ⟨hc, hp', hT', hC', fun B h₁ h₂ => hf.arr B (by
      simp [forLoop, pairInner, Stmt.Writes]; exact ⟨h₁, h₂⟩)⟩
  refine forLoop_wp_const N (fun j τ => τ.arr (a + 2) = ρ.arr (a + 2) ∧
      τ.var (v + 24) = b ∧ τ.var (v + 29) = c₀ ∧ τ.var (v + 28) = q + j ∧
      (τ.arr TGT = tab D fun i => if i < q + j then f i else 0) ∧
      (τ.arr COL = tab D fun i => if i < q + j then g i else 0)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [pairInner, Stmt.Assigns]) (by simp [pairInner, Stmt.Assigns])
    (by simp [pairInner, Stmt.Assigns]; omega) h27 ho (by omega)
    (fun j τ x h => by simpa using h) (fun j τ x h => by simpa using h)
    ⟨rfl, h24, h29, hp, hT, hC⟩
    (fun j τ hj ⟨i2, i24, i29, ip, iT, iC⟩ hi' _ ho' => ?_)
    (fun c τ hc ⟨_, _, _, ip, iT, iC⟩ _ _ _ _ => ⟨by omega, ip, iT, iC⟩)
  have hNj := hN j hj
  have hlen : b + j < (ρ.arr (a + 2)).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hNj
    simp at hNj
  have hval : (ρ.arr (a + 2))[b + j]?.getD 0 = f (q + j) := by rw [hNj, Option.getD_some]
  wp_simp [pairInner, i2, i24, i29, ip, iT, iC, hi', ho', length_tab, set_tab, htv, Nat.reduceLT,
    h2T, h2C, hTC, Ne.symm hTC, hval]
  refine ⟨by omega, hlen, by omega, by omega, by omega, le_rfl, by omega, ?_, ?_⟩
  · refine tab_congr fun i _ => ?_
    rw [Function.update_apply]
    by_cases h : i = q + j
    · subst h; simp
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · refine tab_congr fun i _ => ?_
    rw [Function.update_apply]
    by_cases h : i = q + j
    · subst h; simp [hg j hj]
    · simp only [h, ↓reduceIte]
      split_ifs <;> first | rfl | omega

theorem pairPass_core {t a v TGT COL s mk n D : ℕ} {H : List (ℕ × ℕ)} {mark col : ℕ → ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hmk : σ.arr mk = tab n mark) (hs : σ.arr s = tab n col)
    (hdeg : ∀ x < n, Incidence.deg H x ≤ n) (hmark : ∀ x < n, mark x ≤ 1)
    (hD : (pairs (Incidence.row H) mark col n).length = D)
    (hT : σ.arr TGT = tab D fun _ => 0) (hC : σ.arr COL = tab D fun _ => 0)
    (hTG : ∀ B ∈ [a + 2, a + 3, mk, s], B ≠ TGT ∧ B ≠ COL) (hTC : TGT ≠ COL)
    (hw : n + D + 1 < 2 ^ w) (hwo : Incidence.off H n < 2 ^ w) :
    WP w (pairPass t a v TGT COL s mk) (fun k τ => k ≤ 13 * n + 8 * D + 4 ∧
      τ.arr TGT = tab D (tgt (pairs (Incidence.row H) mark col n)) ∧
      τ.arr COL = tab D (clr (pairs (Incidence.row H) mark col n))) σ := by
  have htv : ∀ i, i < 200 → (t = v + i ↔ False) := fun i hi => t_ne ht hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hTG
  obtain ⟨⟨n2T, n2C⟩, ⟨n3T, n3C⟩, ⟨nmT, nmC⟩, ⟨nsT, nsC⟩⟩ := hTG
  set P := pairs (Incidence.row H) mark col n with hP
  set L : ℕ → ℕ := fun k => (pairs (Incidence.row H) mark col k).length with hL
  have hLs : ∀ k ≤ n, L k = ∑ x ∈ Finset.range k, cnt H mark x := fun k hk =>
    length_pairs_eq_sum hmark hk
  have hLsucc : ∀ k < n, L (k + 1) = L k + cnt H mark k := fun k hk => by
    rw [hLs _ (by omega), hLs _ hk.le, Finset.sum_range_succ]
  have hLle : ∀ k ≤ n, L k ≤ D := fun k hk => by
    rw [← hD]; exact (pairs_prefix hk).length_le
  have hoff : ∀ k < n, Incidence.off H k + Incidence.deg H k ≤ Incidence.off H n :=
    fun k hk => by rw [← Incidence.off_succ]; exact Incidence.off_mono H (by omega)
  rw [pairPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp n (fun k ρ => ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (a + 3) = σ.arr (a + 3) ∧ ρ.arr mk = σ.arr mk ∧ ρ.arr s = σ.arr s ∧
      ρ.var (v + 28) = L k ∧ ρ.arr TGT = tab D (fun i => if i < L k then tgt P i else 0) ∧
      ρ.arr COL = tab D (fun i => if i < L k then clr P i else 0))
    (fun k => 10 + 8 * cnt H mark k)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [pairRound, degRound, pairInner, forLoop, Stmt.Assigns])
    (by simp [pairRound, degRound, pairInner, forLoop, Stmt.Assigns]; omega)
    (by simp [pairRound, degRound, pairInner, forLoop, Stmt.Assigns]; omega)
    (by simp [htv, hn]) (by simp [htv, h1]) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, rfl, rfl, rfl, by simp [hL, pairs], by simp [hT, hL, pairs],
      by simp [hC, hL, pairs]⟩
    (fun k ρ hk ⟨h2, h3, hm', hs', hp, hT', hC'⟩ hi hl ho => ?_)
    (fun c ρ hc ⟨_, _, _, _, _, hT', hC'⟩ _ _ _ _ => ?_)
  · have hd := hdeg k hk
    have hcnt : Incidence.deg H k * mark k ≤ Incidence.deg H k :=
      (Nat.mul_le_mul_left _ (hmark k hk)).trans_eq (mul_one _)
    have hcn : cnt H mark k = Incidence.deg H k * mark k := rfl
    have hLk := hLsucc k hk
    have hLk' := hLle (k + 1) hk
    have hok := hoff k hk
    wp_simp [pairRound, degRound, h2, h3, hm', hs', hp, hi, ho, hOFF, hmk, hs, getD_tab _ hk,
      getD_tab _ (show k < n + 1 by omega), getD_tab _ (show k + 1 < n + 1 by omega),
      Incidence.off_succ, Nat.add_sub_cancel_left, htv, Nat.reduceLT, length_tab]
    refine ⟨hk, by omega, by omega, by omega, by omega, by omega, hk, ?_⟩
    have hN' : ∀ j < cnt H mark k, (σ.arr (a + 2))[Incidence.off H k + j]? =
        some (tgt P (L k + j)) := by
      intro j hj
      have hm1 : mark k ≠ 0 := by rintro h; simp [cnt, h] at hj
      have hj' : j < (Incidence.row H k).length := by
        have : cnt H mark k ≤ Incidence.deg H k := hcnt
        rw [Incidence.deg] at this; omega
      have hg : P.getD (L k + j) (0, 0) = ((Incidence.row H k).getD j 0, col k) :=
        getD_pairs hk hm1 hj'
      rw [hN k hk j (by rw [Incidence.deg]; exact hj'), tgt, hg, List.getElem?_eq_getElem hj',
        List.getD_eq_getElem _ _ hj']
    have hcl : ∀ j < cnt H mark k, clr P (L k + j) = col k := by
      intro j hj
      have hm1 : mark k ≠ 0 := by rintro h; simp [cnt, h] at hj
      have hj' : j < (Incidence.row H k).length := by
        have : cnt H mark k ≤ Incidence.deg H k := hcnt
        rw [Incidence.deg] at this; omega
      have hg : P.getD (L k + j) (0, 0) = ((Incidence.row H k).getD j 0, col k) :=
        getD_pairs hk hm1 hj'
      rw [clr, hg]
    refine (pairLoop_wp (f := tgt P) (g := clr P) (N := cnt H mark k) (q := L k)
      (b := Incidence.off H k) (c₀ := col k) (D := D) ht (by simp [cnt]) (by simp [htv, ho])
      (by simp) (by simp) (by simp [hp]) (by simp [hT']) (by simp [hC'])
      (by simpa [h2] using hN') hcl (by omega) (by omega) (by omega) n2T n2C hTC).mono
      fun c τ ⟨hc, hp', hT'', hC'', hB⟩ => ?_
    rw [hLk]
    refine ⟨by omega, ?_, ?_, ?_, ?_, hp', hT'', hC''⟩
    · rw [hB _ n2T n2C]; simp [h2]
    · rw [hB _ n3T n3C]; simp [h3, hOFF]
    · rw [hB _ nmT nmC]; simp [hm', hmk]
    · rw [hB _ nsT nsC]; simp [hs', hs]
  · have hsc : ∑ k ∈ Finset.range n, cnt H mark k = D := by rw [← hLs n le_rfl]; exact hD
    have hsum : ∑ k ∈ Finset.range n, (10 + 8 * cnt H mark k + 3) = 13 * n + 8 * D := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, hsc]
      ring
    have hLn : L n = D := hD
    refine ⟨by omega, ?_, ?_⟩
    · rw [hT', hLn]; exact tab_congr fun i hi => by simp [hi]
    · rw [hC', hLn]; exact tab_congr fun i hi => by simp [hi]

/-- The pass `pairPass` with its frame: it changes only the variables `v + 21, …, v + 34` and
the arrays `TGT` and `COL`. -/
theorem pairPass_wp {t a v TGT COL s mk n D : ℕ} {H : List (ℕ × ℕ)} {mark col : ℕ → ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hN : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hmk : σ.arr mk = tab n mark) (hs : σ.arr s = tab n col)
    (hdeg : ∀ x < n, Incidence.deg H x ≤ n) (hmark : ∀ x < n, mark x ≤ 1)
    (hD : (pairs (Incidence.row H) mark col n).length = D)
    (hT : σ.arr TGT = tab D fun _ => 0) (hC : σ.arr COL = tab D fun _ => 0)
    (hTG : ∀ B ∈ [a + 2, a + 3, mk, s], B ≠ TGT ∧ B ≠ COL) (hTC : TGT ≠ COL)
    (hw : n + D + 1 < 2 ^ w) (hwo : Incidence.off H n < 2 ^ w) :
    WP w (pairPass t a v TGT COL s mk) (fun k τ => k ≤ 13 * n + 8 * D + 4 ∧
      τ.arr TGT = tab D (tgt (pairs (Incidence.row H) mark col n)) ∧
      τ.arr COL = tab D (clr (pairs (Incidence.row H) mark col n)) ∧
      Keeps (win v 21 35) (fun B => B = TGT ∨ B = COL) σ τ ∧ τ.live = σ.live ∧
      τ.used = σ.used) σ :=
  (((pairPass_core ht hn h1 hOFF hN hmk hs hdeg hmark hD hT hC hTG hTC hw hwo).frame').used_frame
    fun B _ => by simp [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hT', hC'⟩, hf⟩, hu⟩ => ⟨hc, hT', hC', hf.keeps (fun x h => by
        simp only [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Assigns, false_or]
          at h
        simp only [win]; omega)
      (fun B h => by
        simp only [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Writes] at h
        tauto)
      (by simp [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Reads])
      (by simp [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Prints])
      (by simp [pairPass, pairRound, pairInner, degRound, forLoop, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Dense.RefineStage
