import GraphLinear.KernelMachine.DecomposeOpp
import GraphLinear.Structured.Scopes

/-!
# The decomposition on the machine: the second walks and the opposite arcs

`bucketsPart t a` allocates the scratch arrays of the buckets of the heads (`a + 1105`,
`a + 1106`, `a + 1107`), of the heads (`a + 1108`) and of the marks (`a + 1109`), walks along
every kernel arc a second time (`storePass`), finds the opposite arcs (`oppPass`) and copies the
heads into the array `a + 1006`, which held the first vertices of the arcs. At the end the
scratch arrays are released (`bucketsPart_wp`).
-/

namespace GraphLinear.KernelMachine

open Finset Structured Machine Decomp HEGraph Kernel Routines

namespace Decompose

variable {w : ℕ}

/-- **The second walks, the opposite arcs and the heads.** -/
def bucketsPart (t a : ℕ) : Stmt :=
  .scope (a + 1105) t <| .scope (a + 1106) (t + 1) <| .scope (a + 1107) (t + 1) <|
    .scope (a + 1108) (t + 1000) <| .scope (a + 1109) t <|
    .seq (storePass t a) <|
    .seq (oppPass t a) (Driver.copyArr (t + 1140) (t + 1000) (t + 4) (a + 1108) (a + 1006))

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ}

/-- **The second walks, the opposite arcs and the heads**, in at most
`51 n + 31 · 2 m + 29 A + 15` operations for `A` arcs. -/
theorem bucketsPart_wp {t a : ℕ} (hG : Peel.IsRowsOf G R)
    (hw : 4 * n + Peel.ofs R n + 2 < 2 ^ w) {ρ : HState} (hE : WEnv t a n G R ρ)
    (hn : ρ.var t = n) (hm : ρ.var (t + 1) = Peel.ofs R n)
    (hA : ρ.var (t + 1000) = (arcs G R).length)
    (hcap : ρ.used + 2 * n + 2 * Peel.ofs R n + (arcs G R).length < 2 ^ w)
    (hl : ∀ i < 5, a + 1105 + i ∉ ρ.live)
    (hko : ρ.arr (a + 1004) = tab (n + 1) (koff G R))
    (hTL : ρ.arr (a + 1005) = atab G R (fun h => h.1.fst.val))
    (hFS : ρ.arr (a + 1006) = atab G R (fun h => h.1.snd.val))
    (hO : ρ.arr (a + 1007) = tab (arcs G R).length fun _ => 0)
    (hV : ρ.arr (a + 1009) = tab (ints G R).flatten.length fun _ => 0) :
    WP w (bucketsPart t a) (fun c τ =>
      c ≤ 51 * n + 31 * Peel.ofs R n + 29 * (arcs G R).length + 15 ∧
      τ.arr (a + 1006) = atab G R hdf ∧ τ.arr (a + 1007) = atab G R (oppf R) ∧
      τ.arr (a + 1009) = (ints G R).flatten ∧
      (∀ x, ¬ (t + 1050 ≤ x ∧ x < t + 1200) → τ.var x = ρ.var x) ∧
      (∀ B, B ≠ a + 1006 → B ≠ a + 1007 → B ≠ a + 1009 → ¬ (a + 1105 ≤ B ∧ B < a + 1110) →
        τ.arr B = ρ.arr B) ∧
      τ.live = ρ.live ∧ τ.inp = ρ.inp ∧ τ.out = ρ.out ∧ τ.tape = ρ.tape ∧
      τ.head = ρ.head) ρ := by
  have hAo : (arcs G R).length ≤ Peel.ofs R n := length_arcsBelow_le R n
  rw [bucketsPart]
  wp_simp [hn, hm, hA]
  have l0 : a + 1105 ∉ ρ.live := by simpa using hl 0 (by omega)
  have l1 : a + 1106 ∉ ρ.live := by simpa using hl 1 (by omega)
  have l2 : a + 1107 ∉ ρ.live := by simpa using hl 2 (by omega)
  have l3 : a + 1108 ∉ ρ.live := by simpa using hl 3 (by omega)
  have l4 : a + 1109 ∉ ρ.live := by simpa using hl 4 (by omega)
  set A := (arcs G R).length with hAdef
  set M := Peel.ofs R n with hM
  set σ₁ := ρ.alloc (a + 1105) n with hσ₁
  set σ₂ := σ₁.alloc (a + 1106) M with hσ₂
  set σ₃ := σ₂.alloc (a + 1107) M with hσ₃
  set σ₄ := σ₃.alloc (a + 1108) A with hσ₄
  set σ₅ := σ₄.alloc (a + 1109) n with hσ₅
  have u1 : σ₁.used = ρ.used + n := HState.used_alloc _ l0 _
  have u2 : σ₂.used = ρ.used + n + M := by
    rw [hσ₂, HState.used_alloc _ (by simp [hσ₁, l1]), u1]
  have u3 : σ₃.used = ρ.used + n + M + M := by
    rw [hσ₃, HState.used_alloc _ (by simp [hσ₂, hσ₁, l2]), u2]
  have u4 : σ₄.used = ρ.used + n + M + M + A := by
    rw [hσ₄, HState.used_alloc _ (by simp [hσ₃, hσ₂, hσ₁, l3]), u3]
  refine ⟨l0, by omega, l1, by omega, l2, by omega, l3, by omega, l4, by omega, ?_⟩
  have hE₅ : WEnv t a n G R σ₅ := ⟨by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hE.one],
    by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hE.zero], by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hE.two],
    by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hE.offs], by simpa [σ₅, σ₄, σ₃, σ₂, σ₁] using hE.rows,
    by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hE.cd]⟩
  refine ((storePass_wp hG hw hE₅ (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hA, hAdef])
    (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hTL]) (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hFS])
    (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, hV]) (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, replicate_eq_tab])
    (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, replicate_eq_tab, hM])
    (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, replicate_eq_tab, hM])
    (by simp [σ₅, σ₄, σ₃, σ₂, σ₁, replicate_eq_tab, hAdef])).frame').mono
    fun c₁ ρ₁ ⟨⟨hc₁, e09, e05, hB, hPl, hJl, e08⟩, f₁⟩ => ?_
  have v₁ : ∀ x, ¬ (t + 1050 ≤ x ∧ x < t + 1087) → ρ₁.var x = σ₅.var x := fun x hx =>
    f₁.var x fun h => by
      simp [storePass, storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop,
        Stmt.Assigns] at h
      omega
  have r₁ : ∀ B, B ≠ a + 1009 → ¬ (a + 1105 ≤ B ∧ B < a + 1109) → ρ₁.arr B = σ₅.arr B :=
    fun B hB hB' => f₁.arr B fun h => by
      simp [storePass, storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop,
        Stmt.Writes] at h
      omega
  have s5v : ∀ x, σ₅.var x = ρ.var x := fun x => by simp [σ₅, σ₄, σ₃, σ₂, σ₁]
  have s5a : ∀ B, ¬ (a + 1105 ≤ B ∧ B < a + 1110) → σ₅.arr B = ρ.arr B := fun B hB => by
    simp only [σ₅, σ₄, σ₃, σ₂, σ₁, HState.alloc_arr]
    split_ifs <;> first | omega | rfl
  refine ((oppPass_wp hG (by omega) (by rw [v₁ _ (by omega), s5v, hn])
    (by rw [v₁ _ (by omega), s5v, hE.one]) (by rw [r₁ _ (by omega) (by omega), s5a _ (by omega),
      hE.offs]) (by rw [r₁ _ (by omega) (by omega), s5a _ (by omega), hko])
    (by rw [r₁ _ (by omega) (by omega), s5a _ (by omega), hFS]) e05 hB hPl hJl
    (by rw [r₁ _ (by omega) (by omega)]; simp [σ₅]) (by rw [r₁ _ (by omega) (by omega),
      s5a _ (by omega), hO])).frame').mono fun c₂ ρ₂ ⟨⟨hc₂, e07⟩, f₂⟩ => ?_
  have v₂ : ∀ x, ¬ (t + 1120 ≤ x ∧ x < t + 1138) → ρ₂.var x = ρ₁.var x := fun x hx =>
    f₂.var x fun h => by
      simp [oppPass, oppMark, oppArcs, forLoop, Stmt.Assigns] at h
      omega
  have r₂ : ∀ B, B ≠ a + 1007 → B ≠ a + 1109 → ρ₂.arr B = ρ₁.arr B := fun B hB hB' =>
    f₂.arr B fun h => by
      simp [oppPass, oppMark, oppArcs, forLoop, Stmt.Writes] at h
      omega
  refine ((Driver.copyArr_wp (w := w) (s := t + 1140) (lim := t + 1000) (one := t + 4)
    (src := a + 1108) (dst := a + 1006) (N := A) (by omega) (by omega)
    (by rw [v₂ _ (by omega), v₁ _ (by omega), s5v, hA])
    (by rw [v₂ _ (by omega), v₁ _ (by omega), s5v, hE.one])
    (by rw [r₂ _ (by omega) (by omega), e08]; simp [atab, hAdef])
    (by rw [r₂ _ (by omega) (by omega), r₁ _ (by omega) (by omega), s5a _ (by omega), hFS]
        simp [atab, hAdef])
    (by omega) (by omega)).frame').mono fun c₃ ρ₃ ⟨⟨hc₃, e06⟩, f₃⟩ => ?_
  have v₃ : ∀ x, ¬ (t + 1140 ≤ x ∧ x < t + 1143) → ρ₃.var x = ρ₂.var x := fun x hx =>
    f₃.var x fun h => by have := Driver.copyArr_assigns h; omega
  have r₃ : ∀ B, B ≠ a + 1006 → ρ₃.arr B = ρ₂.arr B := fun B hB =>
    f₃.arr B fun h => hB (Driver.copyArr_writes h)
  have q₁ : ¬ (storePass t a).Reads ∧ ¬ (storePass t a).Prints ∧ ¬ (storePass t a).Moves := by
    simp [storePass, storeRound, walk, walkStep, scan, scanRound, storeAct, forLoop, Stmt.Reads,
      Stmt.Prints, Stmt.Moves]
  have q₂ : ¬ (oppPass t a).Reads ∧ ¬ (oppPass t a).Prints ∧ ¬ (oppPass t a).Moves := by
    simp [oppPass, oppMark, oppArcs, forLoop, Stmt.Reads, Stmt.Prints, Stmt.Moves]
  obtain ⟨-, q₃r, q₃p, q₃m⟩ := Driver.copyArr_quiet (s := t + 1140) (lim := t + 1000)
    (one := t + 4) (src := a + 1108) (dst := a + 1006)
  refine ⟨by omega, by rw [e06, r₂ _ (by omega) (by omega), e08],
    by rw [r₃ _ (by omega), e07], by rw [r₃ _ (by omega), r₂ _ (by omega) (by omega), e09],
    fun x hx => by rw [v₃ x (by omega), v₂ x (by omega), v₁ x (by omega), s5v],
    fun B b6 b7 b9 bs => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [show ¬ B = a + 1105 by omega, show ¬ B = a + 1106 by omega,
      show ¬ B = a + 1107 by omega, show ¬ B = a + 1108 by omega, show ¬ B = a + 1109 by omega,
      ↓reduceIte]
    rw [r₃ _ b6, r₂ _ b7 (by omega), r₁ _ b9 (by omega), s5a _ bs]
  · rw [f₃.live, f₂.live, f₁.live]
    simp [σ₅, σ₄, σ₃, σ₂, σ₁]
  · rw [f₃.inp q₃r, f₂.inp q₂.1, f₁.inp q₁.1]
    simp [σ₅, σ₄, σ₃, σ₂, σ₁]
  · rw [f₃.out q₃p, f₂.out q₂.2.1, f₁.out q₁.2.1]
    simp [σ₅, σ₄, σ₃, σ₂, σ₁]
  · rw [(f₃.tape q₃m).1, (f₂.tape q₂.2.2).1, (f₁.tape q₁.2.2).1]
    simp [σ₅, σ₄, σ₃, σ₂, σ₁]
  · rw [(f₃.tape q₃m).2, (f₂.tape q₂.2.2).2, (f₁.tape q₁.2.2).2]
    simp [σ₅, σ₄, σ₃, σ₂, σ₁]

end Decompose

end GraphLinear.KernelMachine
