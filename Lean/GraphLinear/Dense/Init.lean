import GraphLinear.Dense.Contracts
import GraphLinear.Routines.Frames

/-!
# The scales of the dense branch

`denseInit t v` computes the scales `b n = ⌈log₂ (n + 2)⌉` and `ℓ n = max 2 ⌈log₂ b n⌉` by
repeated doubling (`clogLoop`), and `b n + 1`, `n + 1`, in at most `8 b n + 15` operations
with the variables `v, …, v + 19` only (`denseInit_spec`).
-/

namespace GraphLinear.Dense

open Machine Structured Routines Scales Propagation

variable {w : ℕ}

namespace InitLoops

/-- `k := ⌈log₂ M⌉` for `M` in the variable `m`, by doubling `p` from `1` while `p < M`, with
the flag `f` and the constant `1` in `one`. -/
def clogLoop (p k f m one : ℕ) : Stmt :=
  .seq (.const p 1) <| .seq (.const k 0) <| .seq (.alu .lt f p m) <|
    .loop f (.seq (.alu .add p p p) <| .seq (.alu .add k k one) (.alu .lt f p m))

/-- The doubling loop computes `⌈log₂ M⌉` in exactly `4 ⌈log₂ M⌉ + 4` operations and assigns
only `p`, `k` and `f`. -/
theorem clogLoop_wp {p k f m one M : ℕ} {Q : ℕ → HState → Prop} {σ : HState}
    (hpk : p ≠ k) (hpf : p ≠ f) (hkf : k ≠ f) (hpm : p ≠ m) (hkm : k ≠ m) (hfm : f ≠ m)
    (hpo : p ≠ one) (hko : k ≠ one) (hfo : f ≠ one)
    (hm : σ.var m = M) (h1 : σ.var one = 1) (hM : 1 ≤ M) (hw : 2 * M < 2 ^ w)
    (hQ : ∀ τ, τ.var k = Nat.clog 2 M → (∀ x, x ≠ p → x ≠ k → x ≠ f → τ.var x = σ.var x) →
      Q (4 * Nat.clog 2 M + 4) τ) :
    WP w (clogLoop p k f m one) Q σ := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  suffices hfr : WP w (clogLoop p k f m one) (fun c τ => c = 4 * Nat.clog 2 M + 4 ∧
      τ.var k = Nat.clog 2 M) σ by
    refine hfr.frame.mono fun c τ ⟨⟨hc, hk⟩, hv, _⟩ => ?_
    subst hc
    exact hQ τ hk fun x h1 h2 h3 => hv x (by simp [clogLoop, Stmt.Assigns]; omega)
  rw [clogLoop, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, hkm.symm, hpm.symm, hpk,
    ↓reduceIte, hm]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count (Nat.clog 2 M) (fun i ρ => ρ.var p = 2 ^ i ∧ ρ.var k = i ∧
      ρ.var f = (if 2 ^ i < M then 1 else 0) ∧ ρ.var m = M ∧ ρ.var one = 1) (fun _ => 3)
    ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, -, hf, -, -⟩
    rw [hf]
    have := Nat.lt_clog_iff_pow_lt h2 (x := M) (y := i)
    split_ifs with h <;> simp <;> omega
  · rintro i ρ hi ⟨hp, hk, hf, hm', h1'⟩
    have hlt : 2 ^ i < M := (Nat.lt_clog_iff_pow_lt h2).1 hi
    have hi' : i < 2 ^ i := Nat.lt_two_pow_self
    wp_simp [hp, hk, hm', h1', hpk, hpf, hkf, hpm, hkm, hfm, hpo, hko, hfo, hpk.symm,
      hpf.symm, hkf.symm, hpm.symm, hkm.symm, hfm.symm, hpo.symm, hko.symm, hfo.symm]
    refine ⟨by omega, by omega, by split_ifs <;> omega, by rw [pow_succ]; omega, ?_⟩
    rw [pow_succ, mul_two]
  · rintro ρ ⟨-, hk, -, -, -⟩
    refine ⟨?_, hk⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [HState.setVar_apply, pow_zero] <;>
      split_ifs <;> omega

/-- `⌈log₂ b n⌉ ≤ b n`. -/
theorem clog_b_le (n : ℕ) : Nat.clog 2 (b n) ≤ b n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- One round of `initProp`: `(d + 5)[i] := i`, `(d + 6)[i] := d[i]`, `(d + 4)[i] := i + 1`. -/
def initPropRound (t v d : ℕ) : Stmt :=
  .seq (.store (d + 5) (v + 21) (v + 21)) <| .seq (.load (v + 20) d (v + 21)) <|
  .seq (.store (d + 6) (v + 21) (v + 20)) <| .seq (.alu .add (v + 23) (v + 21) (t + 4))
    (.store (d + 4) (v + 21) (v + 23))

/-- In the list `0, …, n - 1` the vertex `i < n` has the code `i + 1`. -/
theorem stCode_range {n i : ℕ} (hi : i < n) : stCode (List.range n) i = i + 1 := by
  have h := (List.nodup_range (n := n)).idxOf_getElem i (by simpa using hi)
  simp only [List.getElem_range] at h
  simp [stCode, hi, h]

/-- Storing the `k`-th entry of a table that agrees with `f` below `k`. -/
theorem set_tab_lt {n k x : ℕ} (f g : ℕ → ℕ) (hx : x = f k) :
    (tab n fun i => if i < k then f i else g i).set k x =
      tab n fun i => if i < k + 1 then f i else g i := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp [hx]
  · simp only [h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

end InitLoops

open InitLoops

/-- **The scales**: `v := b n` and `v + 1 := ℓ n` by doubling, `v + 2 := b n + 1`,
`v + 3 := n + 1`, with `n` in the variable `t` and the constant `1` in `t + 4`. -/
def denseInit (t v : ℕ) : Stmt :=
  .seq (.alu .add (v + 5) (t + 4) (t + 4)) <|
  .seq (.alu .add (v + 6) t (v + 5)) <|
  .seq (clogLoop (v + 7) v (v + 8) (v + 6) (t + 4)) <|
  .seq (clogLoop (v + 7) (v + 1) (v + 8) v (t + 4)) <|
  .seq (.alu .lt (v + 8) (v + 1) (v + 5)) <|
  .seq (.ite (v + 8) (.const (v + 1) 2) .skip) <|
  .seq (.alu .add (v + 2) v (t + 4)) (.alu .add (v + 3) t (t + 4))

/-- The scales cost at most `8 b n + 15 ≤ 20 (b n + 1)` operations. -/
theorem denseInit_spec : DenseInitSpec denseInit := by
  intro w t v n σ hn h1 ht hw
  suffices hres : WP w (denseInit t v) (fun c τ => c ≤ 20 * (b n + 1) ∧ τ.var v = b n ∧
      τ.var (v + 1) = ℓ n ∧ τ.var (v + 2) = b n + 1 ∧ τ.var (v + 3) = n + 1) σ by
    refine ((hres.frame').used_frame fun B _ => by
      simp [denseInit, clogLoop, Stmt.Pushes]).mono fun k τ ⟨⟨⟨hk, h0, h1, h2, h3⟩, hf⟩, hu⟩ =>
        ?_
    have hkp : Keeps (win v 0 20) (fun _ => False) σ τ :=
      { var := fun x hx => by
          simp only [win] at hx
          exact hf.var x (by simp [denseInit, clogLoop, Stmt.Assigns]; omega)
        arr := fun B _ => hf.arr B (by simp [denseInit, clogLoop, Stmt.Writes])
        inp := hf.inp (by simp [denseInit, clogLoop, Stmt.Reads])
        out := hf.out (by simp [denseInit, clogLoop, Stmt.Prints])
        tape := (hf.tape (by simp [denseInit, clogLoop, Stmt.Moves])).1
        head := (hf.tape (by simp [denseInit, clogLoop, Stmt.Moves])).2 }
    exact ⟨hk, h0, h1, h2, h3, hkp.inp,
      hkp.ext (new := []) (by rw [hf.live]; rfl) (by rw [hu]; rfl)⟩
  have hbn := add_two_le_two_pow_b n
  have hbl := two_pow_b_lt n
  have hb1 := one_le_b n
  have hbb : b n < 2 ^ b n := Nat.lt_two_pow_self
  have hcl := clog_b_le n
  rw [denseInit, wp_seq, wp_alu]
  simp only [AluOp.eval, h1]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, show t ≠ v + 5 by omega, ↓reduceIte, hn]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine clogLoop_wp (M := n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by simp)
    (by simp only [HState.setVar_apply]; split_ifs <;> omega) (by omega) (by omega)
    fun τ hk hv => ?_
  have hτ1 : τ.var (t + 4) = 1 := by
    rw [hv _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_apply]; split_ifs <;> omega
  have hτt : τ.var t = n := by
    rw [hv _ (by omega) (by omega) (by omega)]
    simp only [HState.setVar_apply]; split_ifs <;> omega
  have hτ5 : τ.var (v + 5) = 2 := by
    rw [hv _ (by omega) (by omega) (by omega)]
    simp
  rw [← b] at hk
  rw [wp_seq]
  refine clogLoop_wp (M := b n) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hk hτ1 hb1 (by omega) fun ρ hk' hv' => ?_
  have hρ := fun i (h : i ≠ 1) (h' : i ≠ 7) (h'' : i ≠ 8) =>
    hv' (v + i) (by omega) (by omega) (by omega)
  have hρ1 : ρ.var (t + 4) = 1 := (hv' _ (by omega) (by omega) (by omega)).trans hτ1
  have hρt : ρ.var t = n := (hv' _ (by omega) (by omega) (by omega)).trans hτt
  have hρ5 : ρ.var (v + 5) = 2 := (hρ 5 (by omega) (by omega) (by omega)).trans hτ5
  have hρ0 : ρ.var v = b n := (hv' _ (by omega) (by omega) (by omega)).trans hk
  have hc : Nat.clog 2 (n + 2) = b n := rfl
  rw [hc]
  have hℓ : ℓ n = max 2 (Nat.clog 2 (b n)) := rfl
  wp_simp [hk', hρ5, hρ0, hρ1, hρt]
  rw [hℓ]
  split_ifs <;> first | omega | contradiction

/-! ### The start of the propagation phase -/

/-- **The start of the propagation phase**: no names (`v + 6 := 0`), the step counter
`v + 8 := 0`, every vertex active (`v + 7 := n`) in the order `0, …, n - 1` with its colour
and the code `x + 1`. -/
def initProp (t v d : ℕ) : Stmt :=
  .seq (.const (v + 6) 0) <| .seq (.const (v + 8) 0) <| .seq (.alu .mul (v + 7) t (t + 4)) <|
    forLoop (v + 21) t (v + 22) (t + 4) (initPropRound t v d)

/-- The start of the propagation phase costs at most `8 n + 6` operations. -/
theorem initProp_spec : InitPropSpec initProp := by
  intro w M t a v d n X es c σ hc hE hd
  obtain ⟨hs1, hs2⟩ := hE.sep
  have hn : σ.var t = n := hE.rows.var_n
  have h1 : σ.var (t + 4) = 1 := hE.rows.var_one
  have hw : n + 2 < 2 ^ w := by have := hE.cap; nlinarith
  have hl4 := hE.len 4 (by omega) (by omega) (by omega)
  have hl5 := hE.len 5 (by omega) (by omega) (by omega)
  have hl6 := hE.len 6 (by omega) (by omega) (by omega)
  have hld : (σ.arr d).length = n := by rw [hd]; simp
  set f4 : ℕ → ℕ := fun i => (σ.arr (d + 4))[i]?.getD 0
  set f5 : ℕ → ℕ := fun i => (σ.arr (d + 5))[i]?.getD 0
  set f6 : ℕ → ℕ := fun i => (σ.arr (d + 6))[i]?.getD 0
  set g : ℕ → ℕ := fun i => (σ.arr d)[i]?.getD 0
  suffices hres : WP w (initProp t v d) (fun k τ => k ≤ 8 * n + 6 ∧ τ.var (v + 6) = 0 ∧
      τ.var (v + 7) = n ∧ τ.var (v + 8) = 0 ∧ τ.arr (d + 4) = tab n (· + 1) ∧
      τ.arr (d + 5) = tab n id ∧ τ.arr (d + 6) = tab n g) σ by
    refine ((hres.frame').used_frame fun B _ => by
      simp [initProp, initPropRound, forLoop, Stmt.Pushes]).mono
        fun k τ ⟨⟨⟨hk, h6, h7, h8, h4, h5, h6'⟩, hf⟩, hu⟩ => ?_
    have hkp : Keeps (win v 6 30) (fun B => B = d + 4 ∨ B = d + 5 ∨ B = d + 6) σ τ :=
      { var := fun x hx => by
          simp only [win] at hx
          exact hf.var x (by simp [initProp, initPropRound, forLoop, Stmt.Assigns]; omega)
        arr := fun B hB => hf.arr B (by
          simp only [not_or] at hB
          simp [initProp, initPropRound, forLoop, Stmt.Writes, hB.1, hB.2.1, hB.2.2])
        inp := hf.inp (by simp [initProp, initPropRound, forLoop, Stmt.Reads])
        out := hf.out (by simp [initProp, initPropRound, forLoop, Stmt.Prints])
        tape := (hf.tape (by simp [initProp, initPropRound, forLoop, Stmt.Moves])).1
        head := (hf.tape (by simp [initProp, initPropRound, forLoop, Stmt.Moves])).2 }
    have he := hkp.ext (new := []) (e := 0) (by rw [hf.live]; rfl) (by rw [hu]; rfl)
    refine ⟨by omega, ?_, Fr.of_ext he (fun x hx => by simp only [win] at hx ⊢; omega)
      (fun B hB => by omega) hkp.inp fun B => ?_⟩
    · refine ⟨h8, h6, by simp [stateAt_zero, Propagation.init], List.finRange n,
        List.nodup_finRange n, by simp [Sset_zero], by rw [h7, List.length_finRange], ?_, ?_, ?_⟩
      · rw [h5, List.length_finRange, List.map_coe_finRange_eq_range]
        simp [tab]
      · rw [h6', List.length_finRange, colAt_zero, ← List.ofFn_eq_map, ← hd,
          List.take_of_length_le (by simp)]
        exact (eq_tab hld).symm
      · rw [h4, List.map_coe_finRange_eq_range]
        exact tab_congr fun i hi => (stCode_range hi).symm
    · rcases eq_or_ne B (d + 4) with rfl | e4
      · rw [h4, hl4, length_tab]
      rcases eq_or_ne B (d + 5) with rfl | e5
      · rw [h5, hl5, length_tab]
      rcases eq_or_ne B (d + 6) with rfl | e6
      · rw [h6', hl6, length_tab]
      rw [hkp.arr B (by simp [e4, e5, e6])]
  rw [initProp, wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨Nat.two_pow_pos w, ?_⟩
  rw [wp_seq, wp_alu]
  simp only [AluOp.eval, HState.setVar_apply, show t ≠ v + 8 by omega,
    show t ≠ v + 6 by omega, show t + 4 ≠ v + 8 by omega, show t + 4 ≠ v + 6 by omega,
    ↓reduceIte, hn, h1, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const n (fun k ρ => ρ.var (v + 6) = 0 ∧ ρ.var (v + 7) = n ∧
      ρ.var (v + 8) = 0 ∧ ρ.arr d = σ.arr d ∧
      ρ.arr (d + 4) = tab n (fun i => if i < k then i + 1 else f4 i) ∧
      ρ.arr (d + 5) = tab n (fun i => if i < k then i else f5 i) ∧
      ρ.arr (d + 6) = tab n (fun i => if i < k then g i else f6 i)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [initPropRound, Stmt.Assigns]) (by simp [initPropRound, Stmt.Assigns]; omega)
    (by simp [initPropRound, Stmt.Assigns]; omega)
    (by simp [show t ≠ v + 7 by omega, show t ≠ v + 8 by omega, show t ≠ v + 6 by omega, hn])
    (by simp only [HState.setVar_apply]; split_ifs <;> omega) (by omega)
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h) ?_
    (fun k ρ hk ⟨h6, h7, h8, hd', h4, h5, h6'⟩ hi hl ho => ?_)
    (fun k ρ hk ⟨h6, h7, h8, hd', h4, h5, h6'⟩ _ _ _ _ => ⟨by omega, h6, h7, h8, ?_, ?_, ?_⟩)
  · refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩ <;>
      simp only [Nat.not_lt_zero, ↓reduceIte, HState.setVar_arr]
    · exact eq_tab hl4
    · exact eq_tab hl5
    · exact eq_tab hl6
  · have hgk : g k < n := by
      simp only [g, hd, List.getElem?_ofFn]
      simp [show k < n from hk, hc]
    wp_simp [initPropRound, hi, hl, ho, hd', h4, h5, h6', h6, h7, h8,
      show t ≠ v + 16 by omega]
    have hk' : k < n := hk
    exact ⟨by simpa using hk', by omega, by simpa using hk', by omega, by simpa using hk',
      le_rfl, set_tab_lt _ _ rfl, set_tab_lt _ _ rfl, set_tab_lt _ _ rfl⟩
  · rw [h4]; exact tab_congr fun i hi => by simp [hi]
  · rw [h5]; exact tab_congr fun i hi => by simp [hi]
  · rw [h6']; exact tab_congr fun i hi => by simp [hi]

end GraphLinear.Dense
