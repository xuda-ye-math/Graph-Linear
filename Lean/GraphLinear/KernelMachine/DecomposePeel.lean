import GraphLinear.Driver.Copy
import GraphLinear.KernelMachine.DecomposePrep
import GraphLinear.Routines.CoreData
import GraphLinear.Routines.CoreRun

/-!
# The decomposition on the machine: the peeling and the tables of the vertices

`peelPart t a` peels the graph to its `2`-core with the library routine `Peel.peel` in the
private window `t + 1100, …` (arrays `a + 1100, …, a + 1103`), splits the core degrees and the
branch vertices off with `Peel.coreData` (array `a + 1104`) and, inside both, runs `prep`: it
copies the core degrees and the branch flags into the arrays `a + 1000` and `a + 1001`, computes
the decoration parents, the kinds before the marks of the paths and the offsets of the kernel
incidence lists (arrays `a + 1002`, `a + 1003`, `a + 1004`), the number of kernel arcs and the
number of branch vertices (variables `t + 1000`, `t + 1001`). The scratch arrays of the peeling
are released at the end (`peelPart_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- The tables of the vertices, computed after the peeling. -/
def prep (t a : ℕ) : Stmt :=
  .seq (Driver.copyArr (t + 1140) t (t + 4) (a + 1100) (a + 1000)) <|
    .seq (Driver.copyArr (t + 1140) t (t + 4) (a + 1104) (a + 1001)) <|
    .seq (dparPass t a) <| .seq (kindPass t a) <|
    .seq (koffPass t a) (.alu .add (t + 1001) (t + 1116) (t + 1003))

/-- **The peeling and the tables of the vertices.** -/
def peelPart (t a : ℕ) : Stmt :=
  Peel.peel (t + 1100) (a + 1100) (a + 3) (a + 2) (Peel.coreData (t + 1100) (a + 1100) (prep t a))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- A table over the vertices. -/
theorem ofFn_eq_tab (f : Fin n → ℕ) : List.ofFn f = tab n (ext0 f) :=
  List.ext_getElem (by simp) fun i h₁ _ => by simp [tab, ext0, show i < n by simpa using h₁]

/-- **The tables of the vertices** from the results of the peeling, in at most `60 n + 20`
operations. -/
theorem prep_wp {t a : ℕ} {d : List ℕ} {par : ℕ → ℕ} (hG : Peel.IsRowsOf G R)
    (hd : Peel.IsMaxPeel n R 2 d) (hp : Peel.ParOK R d par)
    (hw : 4 * n + Peel.ofs R n + 9 < 2 ^ w) {ρ : HState}
    (hn : ρ.var t = n) (h1 : ρ.var (t + 4) = 1) (h0 : ρ.var (t + 1003) = 0)
    (h2 : ρ.var (t + 1004) = 2) (h4 : ρ.var (t + 1008) = 4)
    (hL : ρ.var (t + 1103) = d.length) (hq : (ρ.arr (a + 1103)).take d.length = d)
    (hpar : ρ.arr (a + 1102) = tab n par)
    (hcd : ρ.arr (a + 1100) = tab n (ext0 (coreDeg G)))
    (hbr : ρ.arr (a + 1104) = tab n (ext0 fun v => bit (v ∈ branchSet G)))
    (hnb : ρ.var (t + 1116) = #(branchSet G))
    (a0 : (ρ.arr (a + 1000)).length = n) (a1 : (ρ.arr (a + 1001)).length = n)
    (a2 : ρ.arr (a + 1002) = tab n fun _ => 0) (a3 : (ρ.arr (a + 1003)).length = n)
    (a4 : (ρ.arr (a + 1004)).length = n + 1) :
    WP w (prep t a) (fun c ρ' => c ≤ 60 * n + 20 ∧
      ρ'.arr (a + 1000) = tab n (ext0 (coreDeg G)) ∧
      ρ'.arr (a + 1001) = tab n (ext0 fun v => bit (v ∈ branchSet G)) ∧
      ρ'.arr (a + 1002) = tab n (dparOf par (ext0 (coreDeg G)) n) ∧
      ρ'.arr (a + 1003) = tab n (fun v =>
        kind0 (ext0 (coreDeg G) v) (dparOf par (ext0 (coreDeg G)) n v)) ∧
      ρ'.arr (a + 1004) = tab (n + 1) (koff G R) ∧ ρ'.var (t + 1000) = (arcs G R).length ∧
      ρ'.var (t + 1001) = #(branchSet G)) ρ := by
  have hdl := length_le_of_isMaxPeel hd
  have hcopyA : ∀ {s lim one src dst x : ℕ}, (Driver.copyArr s lim one src dst).Assigns x →
      s ≤ x ∧ x ≤ s + 2 := Driver.copyArr_assigns
  rw [prep, wp_seq]
  refine ((Driver.copyArr_wp (w := w) (s := t + 1140) (lim := t) (one := t + 4) (src := a + 1100)
    (dst := a + 1000) (N := n) (by omega) (by omega) hn h1 (by rw [hcd, length_tab]) a0
    (by omega) (by omega)).frame').mono fun c₁ ρ₁ ⟨⟨hc₁, e₁⟩, f₁⟩ => ?_
  have v₁ : ∀ x, x < t + 1140 ∨ t + 1142 < x → ρ₁.var x = ρ.var x := fun x hx =>
    f₁.var x fun h => by have := hcopyA h; omega
  have r₁ : ∀ B, B ≠ a + 1000 → ρ₁.arr B = ρ.arr B := fun B hB =>
    f₁.arr B fun h => hB (Driver.copyArr_writes h)
  rw [wp_seq]
  refine ((Driver.copyArr_wp (w := w) (s := t + 1140) (lim := t) (one := t + 4) (src := a + 1104)
    (dst := a + 1001) (N := n) (by omega) (by omega) (by rw [v₁ _ (by omega), hn])
    (by rw [v₁ _ (by omega), h1]) (by rw [r₁ _ (by omega), hbr, length_tab])
    (by rw [r₁ _ (by omega), a1]) (by omega) (by omega)).frame').mono
    fun c₂ ρ₂ ⟨⟨hc₂, e₂⟩, f₂⟩ => ?_
  have v₂ : ∀ x, x < t + 1140 ∨ t + 1142 < x → ρ₂.var x = ρ.var x := fun x hx =>
    (f₂.var x fun h => by have := hcopyA h; omega).trans (v₁ x hx)
  have r₂ : ∀ B, B ≠ a + 1000 → B ≠ a + 1001 → ρ₂.arr B = ρ.arr B := fun B hB hB' =>
    (f₂.arr B fun h => hB' (Driver.copyArr_writes h)).trans (r₁ B hB)
  have e₁' : ρ₂.arr (a + 1000) = tab n (ext0 (coreDeg G)) := by
    rw [f₂.arr _ fun h => by have := Driver.copyArr_writes h; omega, e₁, hcd]
  rw [wp_seq]
  refine ((dparPass_wp (t := t) (a := a) hG hd hp (by omega) (by rw [v₂ _ (by omega), h1])
    (by rw [v₂ _ (by omega), hL]) (by rw [r₂ _ (by omega) (by omega), hq])
    (by rw [r₂ _ (by omega) (by omega), hpar]) e₁'
    (by rw [r₂ _ (by omega) (by omega), a2])).frame').mono fun c₃ ρ₃ ⟨⟨hc₃, e₃⟩, f₃⟩ => ?_
  have v₃ : ∀ x, x < t + 1140 ∨ t + 1158 < x → ρ₃.var x = ρ.var x := fun x hx =>
    (f₃.var x fun h => by simp [dparPass, dparRound, forLoop, Stmt.Assigns] at h; omega).trans
      (v₂ x (by omega))
  have r₃ : ∀ B, B ≠ a + 1002 → ρ₃.arr B = ρ₂.arr B := fun B hB =>
    f₃.arr B fun h => by simp [dparPass, dparRound, forLoop, Stmt.Writes] at h; omega
  rw [wp_seq]
  refine ((kindPass_wp (t := t) (a := a) (C := ext0 (coreDeg G))
    (D := dparOf par (ext0 (coreDeg G)) n) (by omega) (by omega)
    (by rw [v₃ _ (by omega), hn]) (by rw [v₃ _ (by omega), h1]) (by rw [v₃ _ (by omega), h0])
    (by rw [v₃ _ (by omega), h2]) (by rw [v₃ _ (by omega), h4]) (by rw [r₃ _ (by omega), e₁'])
    e₃ (by rw [r₃ _ (by omega), r₂ _ (by omega) (by omega), a3])).frame').mono
    fun c₄ ρ₄ ⟨⟨hc₄, e₄⟩, f₄⟩ => ?_
  have v₄ : ∀ x, x < t + 1140 ∨ t + 1167 < x → ρ₄.var x = ρ.var x := fun x hx =>
    (f₄.var x fun h => by simp [kindPass, kindRound, forLoop, Stmt.Assigns] at h; omega).trans
      (v₃ x (by omega))
  have r₄ : ∀ B, B ≠ a + 1003 → ρ₄.arr B = ρ₃.arr B := fun B hB =>
    f₄.arr B fun h => by simp [kindPass, kindRound, forLoop, Stmt.Writes] at h; omega
  rw [wp_seq]
  refine ((koffPass_wp (t := t) (a := a) hG (by omega) (by rw [v₄ _ (by omega), hn])
    (by rw [v₄ _ (by omega), h1]) (by rw [r₄ _ (by omega), r₃ _ (by omega), e₁'])
    (by rw [r₄ _ (by omega), r₃ _ (by omega), e₂, r₁ _ (by omega), hbr])
    (by rw [r₄ _ (by omega), r₃ _ (by omega), r₂ _ (by omega) (by omega), a4])).frame').mono
    fun c₅ ρ₅ ⟨⟨hc₅, e₅, hA⟩, f₅⟩ => ?_
  have v₅ : ∀ x, x ≠ t + 1000 → (x < t + 1140 ∨ t + 1173 < x) → ρ₅.var x = ρ.var x :=
    fun x hx hx' =>
      (f₅.var x fun h => by simp [koffPass, koffRound, forLoop, Stmt.Assigns] at h; omega).trans
        (v₄ x (by omega))
  have r₅ : ∀ B, B ≠ a + 1004 → ρ₅.arr B = ρ₄.arr B := fun B hB =>
    f₅.arr B fun h => by simp [koffPass, koffRound, forLoop, Stmt.Writes] at h; omega
  wp_simp [v₅ (t + 1116) (by omega) (by omega), v₅ (t + 1003) (by omega) (by omega), hnb, h0]
  have hbn : #(branchSet G) ≤ n := by simpa using Finset.card_le_univ (branchSet G)
  refine ⟨by omega, by omega, by rw [r₅ _ (by omega), r₄ _ (by omega), r₃ _ (by omega), e₁'],
    by rw [r₅ _ (by omega), r₄ _ (by omega), r₃ _ (by omega), e₂, r₁ _ (by omega), hbr],
    by rw [r₅ _ (by omega), r₄ _ (by omega), e₃], by rw [r₅ _ (by omega), e₄], e₅, hA⟩

/-- **The peeling and the tables of the vertices**, in at most `102 n + 19 · 2 m + 38`
operations; the scratch arrays of the peeling are released. -/
theorem peelPart_wp {t a : ℕ} (hG : Peel.IsRowsOf G R) {σ : HState}
    (hw : σ.used + 5 * n + Peel.ofs R n + 9 < 2 ^ w)
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (h0 : σ.var (t + 1003) = 0)
    (h2 : σ.var (t + 1004) = 2) (h4 : σ.var (t + 1008) = 4) (hn' : σ.var (t + 1100) = n)
    (h2' : σ.var (t + 1101) = 2) (hO : σ.arr (a + 3) = tab (n + 1) (Peel.ofs R))
    (hN : ∀ v < n, ∀ j < (R v).length, (σ.arr (a + 2))[Peel.ofs R v + j]? = (R v)[j]?)
    (hl : ∀ i < 5, a + 1100 + i ∉ σ.live)
    (a0 : (σ.arr (a + 1000)).length = n) (a1 : (σ.arr (a + 1001)).length = n)
    (a2 : σ.arr (a + 1002) = tab n fun _ => 0) (a3 : (σ.arr (a + 1003)).length = n)
    (a4 : (σ.arr (a + 1004)).length = n + 1) :
    WP w (peelPart t a) (fun c τ => c ≤ 102 * n + 19 * Peel.ofs R n + 38 ∧
      τ.arr (a + 1000) = tab n (ext0 (coreDeg G)) ∧
      τ.arr (a + 1001) = tab n (ext0 fun v => bit (v ∈ branchSet G)) ∧
      τ.arr (a + 1002) = tab n (ext0 (dpar G)) ∧
      τ.arr (a + 1003) = tab n (fun v => kind0 (ext0 (coreDeg G) v) (ext0 (dpar G) v)) ∧
      τ.arr (a + 1004) = tab (n + 1) (koff G R) ∧ τ.var (t + 1000) = (arcs G R).length ∧
      τ.var (t + 1001) = #(branchSet G) ∧
      (∀ x, x ≠ t + 1000 → x ≠ t + 1001 → ¬ (t + 1100 ≤ x ∧ x < t + 1200) →
        τ.var x = σ.var x) ∧
      (∀ B, B ≠ a + 1000 → B ≠ a + 1001 → B ≠ a + 1002 → B ≠ a + 1003 → B ≠ a + 1004 →
        ¬ (a + 1100 ≤ B ∧ B < a + 1105) → τ.arr B = σ.arr B) ∧
      τ.live = σ.live ∧ τ.inp = σ.inp ∧ τ.out = σ.out ∧ τ.tape = σ.tape ∧ τ.head = σ.head) σ := by
  rw [peelPart]
  refine Peel.peel_wp (R := R) (k := 2) hG.symRows (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hn' (by simpa using h2') hO hN
    (by simpa using hl 0 (by omega)) (by simpa using hl 1 (by omega))
    (by simpa using hl 2 (by omega)) (by simpa using hl 3 (by omega)) fun τ₁ hτ₁ => ?_
  obtain ⟨d, par, hd, hp, hcur, hst, hpar, hL, -, hq⟩ := hτ₁.exists_isMaxPeel
  obtain ⟨d', hP⟩ := hτ₁.peel
  have hone₁ : τ₁.var (t + 1100 + 2) = 1 := hP.env.var_one
  have hdl := length_le_of_isMaxPeel hd
  have hRl : ∀ v, v < n → (R v).length ≤ Peel.ofs R n := fun v hv => by
    have := Peel.ofs_mono R (show v + 1 ≤ n by omega)
    rw [Peel.ofs_succ] at this
    omega
  refine Peel.coreData_wp (t := t + 1100) (a := a + 1100) (f := Peel.rdeg R d)
    (g := fun x => if x ∈ d then 2 else 0) (by rw [hτ₁.used]; omega)
    (fun v hv => by have := Peel.rdeg_le_length (R := R) d v; have := hRl v hv; omega)
    hP.env.var_n hone₁ hcur hst
    (by rw [hτ₁.live]; simpa using hl 4 (by omega)) fun τ₂ hτ₂ => ?_
  obtain ⟨gc, gb, -, gnb⟩ := Peel.coreSplit_graph hG hd hτ₂
  have v₁ : ∀ x, x < t + 1100 → τ₂.var x = σ.var x := fun x hx =>
    (hτ₂.var x (by omega)).trans (hτ₁.var x (by omega))
  have r₁ : ∀ B, B ≠ a + 1100 → B ≠ a + 1101 → B ≠ a + 1102 → B ≠ a + 1103 → B ≠ a + 1104 →
      τ₂.arr B = σ.arr B := fun B b0 b1 b2 b3 b4 =>
    (hτ₂.arr B b0 (by omega)).trans (hτ₁.arr B b0 (by omega) (by omega) (by omega))
  have hcd : τ₂.arr (a + 1100) = tab n (ext0 (coreDeg G)) := by
    refine (eq_tab (by rw [hτ₂.cur, length_tab])).trans (tab_congr fun v hv => ?_)
    have := gc ⟨v, hv⟩
    simp only at this
    rw [this]
    simp [ext0, hv]
  have hbr : τ₂.arr (a + 1104) = tab n (ext0 fun v => bit (v ∈ branchSet G)) := by
    refine (eq_tab (by rw [hτ₂.br, length_tab])).trans (tab_congr fun v hv => ?_)
    have := gb ⟨v, hv⟩
    simp only at this
    rw [this]
    simp [ext0, hv, bit]
  have hpA : ∀ x, (prep t a).Assigns x → x = t + 1000 ∨ x = t + 1001 ∨
      (t + 1140 ≤ x ∧ x < t + 1174) := fun x h => by
    simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound, koffPass, koffRound,
      forLoop, Stmt.Assigns] at h
    omega
  have hpW : ∀ B, (prep t a).Writes B → a + 1000 ≤ B ∧ B < a + 1005 := fun B h => by
    simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound, koffPass, koffRound,
      forLoop, Stmt.Writes] at h
    omega
  refine ((prep_wp (t := t) (a := a) hG hd hp (by omega) (by rw [v₁ _ (by omega), hn])
    (by rw [v₁ _ (by omega), h1]) (by rw [v₁ _ (by omega), h0]) (by rw [v₁ _ (by omega), h2])
    (by rw [v₁ _ (by omega), h4]) (by rw [hτ₂.var _ (by omega)]; simpa using hL)
    (by rw [hτ₂.arr _ (by omega) (by omega)]; simpa using hq)
    (by rw [hτ₂.arr _ (by omega) (by omega)]; simpa using hpar) hcd hbr (by simpa using gnb)
    (by rw [r₁ _ (by omega) (by omega) (by omega) (by omega) (by omega), a0])
    (by rw [r₁ _ (by omega) (by omega) (by omega) (by omega) (by omega), a1])
    (by rw [r₁ _ (by omega) (by omega) (by omega) (by omega) (by omega), a2])
    (by rw [r₁ _ (by omega) (by omega) (by omega) (by omega) (by omega), a3])
    (by rw [r₁ _ (by omega) (by omega) (by omega) (by omega) (by omega), a4])).frame').mono
    fun c τ₃ ⟨⟨hc, e0, e1, e2, e3, e4, hA, hB⟩, f⟩ c₀ hc₀ => ?_
  have hdp : tab n (dparOf par (ext0 (coreDeg G)) n) = tab n (ext0 (dpar G)) :=
    tab_congr fun v hv => by
      rw [show ext0 (dpar G) v = dpar G ⟨v, hv⟩ by simp [ext0, hv], dpar_eq G hG hd hp ⟨v, hv⟩]
  have hfa : ∀ B, B ≠ a + 1100 → B ≠ a + 1101 → B ≠ a + 1102 → B ≠ a + 1103 → B ≠ a + 1104 →
      (((((τ₃.free (a + 1100 + 4)).free (a + 1100 + 3)).free (a + 1100 + 2)).free
        (a + 1100 + 1)).free (a + 1100)).arr B = τ₃.arr B := fun B b0 b1 b2 b3 b4 => by
    simp [b0, b1, b2, b3, b4]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by simpa using hA, by simpa using hB,
    fun x x0 x1 x2 => ?_, fun B b0 b1 b2 b3 b4 b5 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega), e0]
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega), e1]
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega), e2, hdp]
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega), e3]
    refine tab_congr fun v hv => ?_
    have := congrArg (fun l : List ℕ => l[v]?.getD 0) hdp
    simp only [getD_tab _ hv] at this
    rw [this]
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega), e4]
  · simp only [HState.free_var]
    rw [f.var x fun h => by have := hpA x h; omega]
    by_cases hx : x < t + 1100
    · exact v₁ x hx
    · exact (hτ₂.var x (by omega)).trans (hτ₁.var x (by omega))
  · rw [hfa _ (by omega) (by omega) (by omega) (by omega) (by omega),
      f.arr B fun h => by have := hpW B h; omega]
    exact r₁ B (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [f.live, hτ₂.live, hτ₁.live]
  · simp [f.inp (by simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound,
      koffPass, koffRound, forLoop, Stmt.Reads]), hτ₂.inp, hτ₁.inp]
  · simp [f.out (by simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound,
      koffPass, koffRound, forLoop, Stmt.Prints]), hτ₂.out, hτ₁.out]
  · simp [(f.tape (by simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound,
      koffPass, koffRound, forLoop, Stmt.Moves])).1, hτ₂.tape, hτ₁.tape]
  · simp [(f.tape (by simp [prep, Driver.copyArr, dparPass, dparRound, kindPass, kindRound,
      koffPass, koffRound, forLoop, Stmt.Moves])).2, hτ₂.head, hτ₁.head]

end Decompose

end GraphLinear.KernelMachine
