import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.Decompose
import GraphLinear.KernelMachine.DecomposeBuckets
import GraphLinear.KernelMachine.DecomposeCount
import GraphLinear.KernelMachine.DecomposePeel
import GraphLinear.KernelMachine.DecomposeTails

/-!
# The kernel procedure on the machine: the decomposition

The program `decomposeP` of the stage `decompose` sets its constants (zero, two, three and four
in the variables `t + 1003`, `t + 1004`, `t + 1005`, `t + 1008`, `n + 1` in `t + 1006`, and
`n`, `2` in the window `t + 1100`, `t + 1101` of the peeling), allocates the arrays of the
vertices `a + 1000, …, a + 1004` and runs `peelPart` (the peeling to the `2`-core, the core
degrees, the branch flags, the decoration parents, the kinds and the offsets of the kernel
incidence lists). With the number `A` of kernel arcs known, it allocates the arrays of the arcs
`a + 1005, …, a + 1008`, lists the tails and the first vertices of the arcs (`tails`), counts
and marks the internal vertices of the suppressed paths (`countPass`), allocates the array
`a + 1009` of the internal vertices and fills it, together with the heads and the opposite
arcs, in `bucketsPart`; then it runs its continuation.

`decompose_spec`: the stage meets its contract, in at most `1000 (n + m + 1)` operations.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines
open Decompose

namespace Decompose

/-- The allocated arrays are filled with zeros. -/
theorem allocs_arr_mem : ∀ (L : List (ℕ × ℕ)) (σ : HState), (L.map Prod.fst).Nodup →
    ∀ p ∈ L, (allocs σ L).arr p.1 = tab (σ.var p.2) fun _ => 0
  | [], _, _, p, hp => absurd hp (by simp)
  | q :: L, σ, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [allocs_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [allocs_arr_of_not_mem L _ _ hnd.1]
      simp [replicate_eq_tab]
    · rw [allocs_arr_mem L _ hnd.2 p hp]
      rfl

/-- A run that keeps the live arrays and their lengths keeps the number of used cells. -/
theorem used_eq_of {σ τ : HState} (hl : τ.live = σ.live)
    (h : ∀ B ∈ σ.live, (τ.arr B).length = (σ.arr B).length) : τ.used = σ.used := by
  unfold HState.used
  rw [hl]
  exact usedOf_congr h

/-- The arrays of the kernel arcs, the walks and the continuation. -/
def arcsPart (t a : ℕ) (k : Stmt) : Stmt :=
  scopes [(a + 1005, t + 1000), (a + 1006, t + 1000), (a + 1007, t + 1000), (a + 1008, t + 1007)] <|
    .seq (tails t a) <| .seq (Decompose.countPass t a) <|
    scopes [(a + 1009, t + 1002)] (.seq (bucketsPart t a) k)

end Decompose

/-- The program of the stage `decompose`. -/
def decomposeP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 1003) 0) <| .seq (.const (t + 1004) 2) <| .seq (.const (t + 1005) 3) <|
    .seq (.const (t + 1008) 4) <| .seq (.alu .add (t + 1006) t (t + 4)) <|
    .seq (.alu .add (t + 1100) t (t + 1003)) <| .seq (.const (t + 1101) 2) <|
    scopes [(a + 1000, t), (a + 1001, t), (a + 1002, t), (a + 1003, t), (a + 1004, t + 1006)] <|
    .seq (peelPart t a) <| .seq (.alu .add (t + 1007) (t + 1000) (t + 4)) (arcsPart t a k)

/-- The contract of the stage `decompose`. -/
theorem decompose_spec (R : Procs) (hR : R.decompose = decomposeP) :
    StageSpec (fun G _ es _ _ t a => decompose G es R t a) fun _ _ _ => True := by
  intro n G _ es ℓ U loc t a w hes _ hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT, hh⟩ := hp
  have hrow := hH.1 _ (show _ ∈ FL G es ℓ loc from List.mem_append_left _ (by unfold FL0; mem_tac))
    (show 2 ∈ (decompose G es R t a).needA by simp [decompose, decomposeShape])
  have h3 : σ.arr (a + 3) = tab (n + 1) (off (half (vals es))) :=
    hH.arr_eq (List.mem_append_left _ (by unfold FL0; mem_tac))
      (by simp [decompose, decomposeShape])
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac)
    (by simp [decompose, decomposeShape])
  have hm : σ.var (t + 1) = 2 * es.length := hH.var_eq (by unfold VL; mem_tac)
    (by simp [decompose, decomposeShape])
  have h1 : σ.var (t + 4) = 1 := hH.var_eq (by unfold VL; mem_tac)
    (by simp [decompose, decomposeShape])
  have hdd : ∀ i, (1100 ≤ i ∧ i < 1300 ∨ 1000 ≤ i ∧ i < 1010) → a + i ∉ σ.live := fun i hi =>
    hdead _ ⟨i, by simp [decompose, decomposeShape, sc]; omega, rfl⟩
  have hcap' : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  obtain ⟨hAl, hIl⟩ := arcs_length_le G hes
  set Rw := rows es with hRw
  have hG : Peel.IsRowsOf G Rw := Peel.isRowsOf_row_half hes
  have hofs : Peel.ofs Rw n = 2 * es.length := ofs_rows es
  have hO : σ.arr (a + 3) = tab (n + 1) (Peel.ofs Rw) := h3
  have hN : ∀ v < n, ∀ j < (Rw v).length, (σ.arr (a + 2))[Peel.ofs Rw v + j]? = (Rw v)[j]? :=
    fun v hv j hj => hrow.2 v hv j hj
  show WP w (R.decompose t a k) (fun c τ' => Q c τ'.out) σ
  rw [hR, decomposeP]
  wp_simp [hn, h1]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  set σ₀ := ((((((σ.setVar (t + 1003) 0).setVar (t + 1004) 2).setVar (t + 1005) 3).setVar
    (t + 1008) 4).setVar (t + 1006) (n + 1)).setVar (t + 1100) n).setVar (t + 1101) 2 with hσ₀
  set L₁ : List (ℕ × ℕ) :=
    [(a + 1000, t), (a + 1001, t), (a + 1002, t), (a + 1003, t), (a + 1004, t + 1006)] with hL₁
  have hnd₁ : (L₁.map Prod.fst).Nodup := by simp [hL₁]
  have c₀ : σ₀.var (t + 1003) = 0 ∧ σ₀.var (t + 1004) = 2 ∧ σ₀.var (t + 1005) = 3 ∧
      σ₀.var (t + 1008) = 4 := by simp [hσ₀]
  have v₀' : ∀ x, ¬ (t + 1000 ≤ x ∧ x < t + 1200) → σ₀.var x = σ.var x := fun x hx => by
    simp only [hσ₀, HState.setVar_apply]
    split_ifs <;> omega
  have v₀ : ∀ x, x < t + 1003 → σ₀.var x = σ.var x := fun x hx => by
    simp only [hσ₀, HState.setVar_apply]
    split_ifs <;> omega
  have hd₁ : ∀ p ∈ L₁, p.1 ∉ σ₀.live := by
    intro p hp
    simp only [hL₁, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simpa [hσ₀] using hdd _ (by omega)
  refine (wp_scopes (w := w) L₁ σ₀ (fun c o => Q (7 + c) o) hnd₁ hd₁ ?_ ?_).mono
    fun c τ h => hQ _ _ _ (by omega) h
  · simp [hL₁, hσ₀, hn]
    omega
  set σ₁ := allocs σ₀ L₁ with hσ₁
  have s₁v : σ₁.var = σ₀.var := allocs_var L₁ σ₀
  have s₁a : ∀ i < 5, σ₁.arr (a + 1000 + i) = tab (if i = 4 then n + 1 else n) fun _ => 0 := by
    intro i hi
    have := allocs_arr_mem L₁ σ₀ hnd₁ (L₁[i]'(by simp [hL₁]; omega)) (List.getElem_mem _)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
      simpa [hL₁, hσ₀, hn] using this
  have s₁o : ∀ B, ¬ (a + 1000 ≤ B ∧ B < a + 1005) → σ₁.arr B = σ.arr B := fun B hB => by
    rw [hσ₁, allocs_arr_of_not_mem L₁ σ₀ B (by simp [hL₁]; omega)]
    simp [hσ₀]
  have s₁l : σ₁.live = [a + 1004, a + 1003, a + 1002, a + 1001, a + 1000] ++ σ.live := by
    rw [hσ₁, allocs_live]; simp [hL₁, hσ₀]
  have s₁u : σ₁.used = σ.used + (5 * n + 1) := by
    rw [hσ₁, allocs_used L₁ σ₀ hnd₁ hd₁]
    simp [hL₁, hσ₀, hn]
    ring
  rw [wp_seq]
  refine (peelPart_wp (w := w) (t := t) (a := a) hG (σ := σ₁) (by rw [s₁u]; omega)
    (by rw [s₁v, v₀ _ (by omega), hn]) (by rw [s₁v, v₀ _ (by omega), h1])
    (by simp [s₁v, hσ₀]) (by simp [s₁v, hσ₀]) (by simp [s₁v, hσ₀]) (by simp [s₁v, hσ₀])
    (by simp [s₁v, hσ₀]) (by rw [s₁o _ (by omega), hO]) (fun v hv j hj => by
      rw [s₁o _ (by omega)]; exact hN v hv j hj)
    (fun i hi => by
      rw [s₁l]
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by
        rw [Nat.add_assoc]; exact hdd (1100 + i) (by omega)⟩)
    (by have := s₁a 0 (by omega); simp at this; simp [this])
    (by have := s₁a 1 (by omega); simp at this; simp [this])
    (by have := s₁a 2 (by omega); simpa using this)
    (by have := s₁a 3 (by omega); simp at this; simp [this])
    (by have := s₁a 4 (by omega); simp at this; simp [this])).mono
    fun c₁ τ₁ ⟨hc₁, p0, p1, p2, p3, p4, pA, pB, pv, pa, pl, pi, po, pt, ph⟩ => ?_
  have hS₁ : (L₁.map fun p => σ₀.var p.2 + 1).sum = 5 * n + 6 := by
    simp [hL₁, hσ₀, hn]; ring
  have w₁ : ∀ x, x ≠ t + 1000 → x ≠ t + 1001 → ¬ (t + 1100 ≤ x ∧ x < t + 1200) →
      τ₁.var x = σ₀.var x := fun x h0 h1 h2 => by rw [pv x h0 h1 h2, s₁v]
  have hA₁ : τ₁.var (t + 1000) = (arcs G Rw).length := pA
  have hτ₁u : τ₁.used = σ.used + (5 * n + 1) := by
    rw [← s₁u]
    refine used_eq_of pl fun B hB => ?_
    rw [s₁l] at hB
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | hB
    · rw [p4, length_tab, show a + 1004 = a + 1000 + 4 by ring, s₁a 4 (by omega)]; simp
    · rw [p3, length_tab, show a + 1003 = a + 1000 + 3 by ring, s₁a 3 (by omega)]; simp
    · rw [p2, length_tab, show a + 1002 = a + 1000 + 2 by ring, s₁a 2 (by omega)]; simp
    · rw [p1, length_tab, show a + 1001 = a + 1000 + 1 by ring, s₁a 1 (by omega)]; simp
    · rw [p0, length_tab, show a + 1000 = a + 1000 + 0 by ring, s₁a 0 (by omega)]; simp
    · have h1 : ¬ (a + 1000 ≤ B ∧ B < a + 1010) := fun h =>
        hdd (B - a) (by omega) (by rw [show a + (B - a) = B by omega]; exact hB)
      have h2 : ¬ (a + 1100 ≤ B ∧ B < a + 1300) := fun h =>
        hdd (B - a) (by omega) (by rw [show a + (B - a) = B by omega]; exact hB)
      rw [pa B (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  wp_simp [hA₁, w₁ (t + 4) (by omega) (by omega) (by omega), v₀ (t + 4) (by omega), h1]
  refine ⟨by omega, ?_⟩
  set σ₂ := τ₁.setVar (t + 1007) ((arcs G Rw).length + 1) with hσ₂
  set L₂ : List (ℕ × ℕ) := [(a + 1005, t + 1000), (a + 1006, t + 1000), (a + 1007, t + 1000),
    (a + 1008, t + 1007)] with hL₂
  have hnd₂ : (L₂.map Prod.fst).Nodup := by simp [hL₂]
  have hd₂ : ∀ p ∈ L₂, p.1 ∉ σ₂.live := by
    intro p hp
    simp only [hL₂, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · simp only [hσ₂, HState.setVar_live, pl, s₁l, List.cons_append, List.nil_append,
        List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, by omega, by omega, hdd _ (by omega)⟩
  rw [arcsPart]
  refine (wp_scopes (w := w) L₂ σ₂ (fun c o => Q (c₁ + 5 * n + 14 + c) o) hnd₂ hd₂ ?_ ?_).mono
    fun c τ h => hQ _ _ _ (by omega) h
  · simp [hL₂, hσ₂, hA₁, hτ₁u]
    omega
  set σ₃ := allocs σ₂ L₂ with hσ₃
  have s₃v : ∀ x, x ≠ t + 1007 → σ₃.var x = τ₁.var x := fun x hx => by
    rw [hσ₃, allocs_var L₂ σ₂, hσ₂]; simp [hx]
  have hS₂ : (L₂.map fun p => σ₂.var p.2 + 1).sum = 4 * (arcs G Rw).length + 5 := by
    simp [hL₂, hσ₂, hA₁]; ring
  have s₃a : ∀ p ∈ L₂, σ₃.arr p.1 = tab (σ₂.var p.2) fun _ => 0 := allocs_arr_mem L₂ σ₂ hnd₂
  have s₃o : ∀ B, ¬ (a + 1005 ≤ B ∧ B < a + 1009) → σ₃.arr B = τ₁.arr B := fun B hB => by
    rw [hσ₃, allocs_arr_of_not_mem L₂ σ₂ B (by simp [hL₂]; omega), hσ₂]; rfl
  have g₃ : ∀ B, ¬ (a + 1000 ≤ B ∧ B < a + 1010) → ¬ (a + 1100 ≤ B ∧ B < a + 1105) →
      σ₃.arr B = σ.arr B := fun B h1 h2 => by
    rw [s₃o B (by omega), pa B (by omega) (by omega) (by omega) (by omega) (by omega) h2,
      s₁o B (by omega)]
  have s₃l : σ₃.live = [a + 1008, a + 1007, a + 1006, a + 1005] ++ τ₁.live := by
    rw [hσ₃, allocs_live]; simp [hL₂, hσ₂]
  have k₃ : σ₃.var (t + 1003) = 0 :=
    (s₃v (t + 1003) (by simp)).trans ((w₁ (t + 1003) (by simp) (by simp) (by simp)).trans c₀.1)
  have k₄ : σ₃.var (t + 1004) = 2 :=
    (s₃v (t + 1004) (by simp)).trans ((w₁ (t + 1004) (by simp) (by simp) (by simp)).trans c₀.2.1)
  have k₅ : σ₃.var (t + 1005) = 3 :=
    (s₃v (t + 1005) (by simp)).trans ((w₁ (t + 1005) (by simp) (by simp) (by simp)).trans c₀.2.2.1)
  have k₁ : σ₃.var (t + 4) = 1 := by
    rw [s₃v (t + 4) (by omega), w₁ (t + 4) (by omega) (by omega) (by omega),
      v₀ (t + 4) (by omega), h1]
  have hE₃ : WEnv t a n G Rw σ₃ := ⟨k₁, k₃, k₄,
    by rw [g₃ (a + 3) (by omega) (by omega), hO],
    fun v hv j hj => by rw [g₃ (a + 2) (by omega) (by omega)]; exact hN v hv j hj,
    by rw [s₃o (a + 1000) (by omega), p0, ofFn_eq_tab]⟩
  have hn₃ : σ₃.var t = n := by
    rw [s₃v _ (by omega), w₁ _ (by omega) (by omega) (by omega), v₀ _ (by omega), hn]
  rw [wp_seq]
  refine ((tails_wp (w := w) hG (by omega) hE₃ (by rw [s₃o _ (by omega), p1, ofFn_eq_tab]) hn₃
    (by simpa [hL₂, hσ₂, hA₁] using s₃a (a + 1005, t + 1000) (by simp [hL₂]))
    (by simpa [hL₂, hσ₂, hA₁] using s₃a (a + 1006, t + 1000) (by simp [hL₂]))).used_frame
    fun B _ => by
      simp [Decompose.tails, tailsVertex, tailsRound, forLoop, Stmt.Pushes]).mono
    fun c₂ τ₂ ⟨⟨hc₂, t05, t06, tv, ta, tl, ti, tO, tt, th⟩, tu⟩ => ?_
  have hE₄ : WEnv t a n G Rw τ₂ := hE₃.of_keeps ⟨tv, fun B hB => ta B (by
      intro h; exact hB (Or.inl h)) (fun h => hB (Or.inr h)), ti, tO, tt, th⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s₃u : σ₃.used = σ.used + (5 * n + 1) + (4 * (arcs G Rw).length + 1) := by
    rw [hσ₃, allocs_used L₂ σ₂ hnd₂ hd₂]
    simp [hL₂, hσ₂, hA₁, hτ₁u]
    ring
  have u₂ : ∀ x, ¬ (t + 1020 ≤ x ∧ x < t + 1033) → x ≠ t + 1007 → τ₂.var x = τ₁.var x :=
    fun x h h' => (tv x h).trans (s₃v x h')
  rw [wp_seq]
  refine ((countPass_wp (w := w)
    (K0 := fun v => kind0 (ext0 (coreDeg G) v) (ext0 (dpar G) v)) hG (by omega) hE₄
    (by rw [u₂ _ (by simp) (by simp), hA₁])
    (by rw [tv (t + 1005) (by simp), k₅]) t05 t06
    (by rw [ta _ (by simp) (by simp)]
        simpa [hL₂, hσ₂, hA₁] using s₃a (a + 1008, t + 1007) (by simp [hL₂]))
    (by rw [ta _ (by simp) (by simp), s₃o _ (by simp), p3])).used_frame
    fun B _ => by
      simp [Decompose.countPass, Decompose.countRound, countAct, walk, walkStep, Decompose.scan,
        Decompose.scanRound, forLoop,
        Stmt.Pushes]).mono
    fun c₃ τ₃ ⟨⟨hc₃, c08, c03, c02, cv, ca, cl, ci, cO, ct, ch⟩, cu⟩ => ?_
  set I := (ints G Rw).flatten.length with hIdef
  set A := (arcs G Rw).length with hAdef
  have l₃ : τ₃.live = [a + 1008, a + 1007, a + 1006, a + 1005] ++
      ([a + 1004, a + 1003, a + 1002, a + 1001, a + 1000] ++ σ.live) := by
    rw [cl, tl, s₃l, pl, s₁l]
  have hd₃ : ∀ p ∈ [(a + 1009, t + 1002)], p.1 ∉ τ₃.live := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    simp only [l₃, List.cons_append, List.nil_append, List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, hdd 1009 (by omega)⟩
  have u₃ : τ₃.used = σ.used + (5 * n + 1) + (4 * A + 1) := by rw [cu, tu, s₃u]
  refine (wp_scopes (w := w) [(a + 1009, t + 1002)] τ₃
    (fun c o => Q (c₁ + 5 * n + 14 + c₂ + c₃ + 4 * A + 5 + c) o) (by simp) hd₃ ?_ ?_).mono
    fun c τ h => hQ _ _ _ (by omega) h
  · simp [c02, u₃]
    omega
  set σ₅ := allocs τ₃ [(a + 1009, t + 1002)] with hσ₅
  have s₅v : σ₅.var = τ₃.var := allocs_var _ τ₃
  have s₅o : ∀ B, B ≠ a + 1009 → σ₅.arr B = τ₃.arr B := fun B hB => by
    rw [hσ₅, allocs_arr_of_not_mem _ τ₃ B (by simp [hB])]
  have s₅a : σ₅.arr (a + 1009) = tab I fun _ => 0 := by
    have := allocs_arr_mem [(a + 1009, t + 1002)] τ₃ (by simp) _ (List.mem_singleton_self _)
    rw [this, c02]
  have s₅l : σ₅.live = (a + 1009) :: τ₃.live := by rw [hσ₅, allocs_live]; simp
  have s₅u : σ₅.used = σ.used + (5 * n + 1) + (4 * A + 1) + I := by
    rw [hσ₅, allocs_used _ τ₃ (by simp) hd₃, u₃]; simp [c02]
  -- the variables and arrays at `σ₅`
  have u₅ : ∀ x, ¬ (t + 1020 ≤ x ∧ x < t + 1033) → ¬ (t + 1040 ≤ x ∧ x < t + 1087) →
      x ≠ t + 1002 → x ≠ t + 1007 → σ₅.var x = τ₁.var x := fun x h1 h2 h3 h4 => by
    rw [s₅v, cv x (by omega), tv x h1, s₃v x h4]
  have hE₅ : WEnv t a n G Rw σ₅ :=
    ⟨by rw [u₅ (t + 4) (by simp) (by simp) (by simp) (by simp)]; exact
      (w₁ (t + 4) (by simp) (by simp) (by simp)).trans ((v₀ (t + 4) (by simp)).trans h1),
    by rw [s₅v, cv _ (by simp), tv _ (by simp)]; exact k₃,
    by rw [s₅v, cv _ (by simp), tv _ (by simp)]; exact k₄,
    by rw [s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp)]; exact hE₃.offs,
    by rw [s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp)]; exact hE₃.rows,
    by rw [s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp)]; exact hE₃.cd⟩
  have h07 : σ₃.arr (a + 1007) = tab A fun _ => 0 := by
    simpa [hL₂, hσ₂, hA₁] using s₃a (a + 1007, t + 1000) (by simp [hL₂])
  rw [wp_seq]
  refine (bucketsPart_wp (w := w) hG (by omega) hE₅
    (by rw [u₅ t (by simp) (by simp) (by simp) (by simp)]; exact
      (w₁ t (by simp) (by simp) (by simp)).trans ((v₀ t (by simp)).trans hn))
    (by rw [u₅ (t + 1) (by simp) (by simp) (by simp) (by simp), hofs]; exact
      (w₁ (t + 1) (by simp) (by simp) (by simp)).trans ((v₀ (t + 1) (by simp)).trans hm))
    (by rw [u₅ (t + 1000) (by simp) (by simp) (by simp) (by simp)]; exact hA₁)
    (by rw [s₅u, hofs]; omega)
    (fun i hi => by
      rw [s₅l, l₃]
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ?_⟩
      rw [Nat.add_assoc]; exact hdd (1105 + i) (by omega))
    (by rw [s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp),
      s₃o _ (by simp), p4])
    (by rw [s₅o _ (by simp), ca _ (by simp) (by simp), t05])
    (by rw [s₅o _ (by simp), ca _ (by simp) (by simp), t06])
    (by rw [s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp), h07])
    s₅a).mono fun c₄ τ₄ ⟨hc₄, b06, b07, b09, bv, ba, bl, bi, bO, bt, bh⟩ => ?_
  -- the tables at the end
  have f₄ : ∀ B, B ≠ a + 1003 → B ≠ a + 1005 → B ≠ a + 1006 → B ≠ a + 1007 → B ≠ a + 1008 →
      B ≠ a + 1009 → ¬ (a + 1105 ≤ B ∧ B < a + 1110) → τ₄.arr B = τ₁.arr B :=
    fun B h3 h5 h6 h7 h8 h9 h => by
      rw [ba B h6 h7 h9 h, s₅o B h9, ca B h3 h8, ta B h5 h6, s₃o B (by omega)]
  have e00 : τ₄.arr (a + 1000) = List.ofFn (coreDeg G) := by
    rw [f₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), p0,
      ofFn_eq_tab]
  have e01 : τ₄.arr (a + 1001) = List.ofFn fun v => bit (v ∈ branchSet G) := by
    rw [f₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), p1,
      ofFn_eq_tab]
  have e02 : τ₄.arr (a + 1002) = List.ofFn (dpar G) := by
    rw [f₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), p2,
      ofFn_eq_tab]
  have e03 : τ₄.arr (a + 1003) = List.ofFn (kind G) := by
    rw [ba _ (by simp) (by simp) (by simp) (by simp), s₅o _ (by simp), c03, ofFn_eq_tab]
    refine tab_congr fun v hv => ?_
    have hk := kind_eq hG ⟨v, hv⟩
    simp only at hk
    simp [ext0, hv, hk]
  have e04 : τ₄.arr (a + 1004) = tab (n + 1) (koff G Rw) := by
    rw [f₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), p4]
  have e05 : τ₄.arr (a + 1005) = atab G Rw fun h => h.1.fst.val := by
    rw [ba _ (by simp) (by simp) (by simp) (by simp), s₅o _ (by simp), ca _ (by simp) (by simp),
      t05]
  have e08 : τ₄.arr (a + 1008) = tab (A + 1) (offs (ints G Rw)) := by
    rw [ba _ (by simp) (by simp) (by simp) (by simp), s₅o _ (by simp), c08]
  have g₄ : ∀ x, ¬ (t + 1020 ≤ x ∧ x < t + 1033) → ¬ (t + 1040 ≤ x ∧ x < t + 1200) →
      x ≠ t + 1002 → x ≠ t + 1007 → τ₄.var x = τ₁.var x := fun x h1 h2 h3 h4 => by
    rw [bv x (by omega), u₅ x h1 (by omega) h3 h4]
  have g00 : τ₄.var (t + 1000) = A := by
    rw [g₄ _ (by simp) (by simp) (by simp) (by simp)]; exact hA₁
  have g01 : τ₄.var (t + 1001) = #(branchSet G) := by
    rw [g₄ _ (by simp) (by simp) (by simp) (by simp)]; exact pB
  have g02 : τ₄.var (t + 1002) = I := by rw [bv _ (by simp), s₅v, c02]
  -- the contract
  have hFLK : ∀ i c, is i c ∈ FLK G es ℓ loc → τ₄.arr (a + i) = c →
      ∀ p ∈ FL G es ℓ loc, p.1 = i → p.2 (τ₄.arr (a + p.1)) := by
    intro i c hc he p hp hpi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp (mem_FLK hc) hpi
    exact he
  have hVLn : ((VL G es ℓ U).map Prod.fst).Nodup := by
    rw [show (VL G es ℓ U).map Prod.fst = [0, 1, 4, 998, 999, 1000, 1001, 1002, 1220, 1221,
      1222, 1400, 1800, 1801, 1802, 2900, 3200] from rfl]
    decide
  have hVar : ∀ x, ¬ (t + 1000 ≤ x ∧ x < t + 1200) → τ₄.var x = σ.var x := fun x hx => by
    rw [g₄ x (by omega) (by omega) (by omega) (by omega),
      w₁ x (by omega) (by omega) (by omega), v₀' x hx]
  have hArr : ∀ B, ¬ (a + 1000 ≤ B ∧ B < a + 1010) → ¬ (a + 1100 ≤ B ∧ B < a + 1300) →
      τ₄.arr B = σ.arr B := fun B h1 h2 => by
    rw [f₄ B (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      pa B (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), s₁o B (by omega)]
  have hl₄ : τ₄.live = [a + 1009, a + 1008, a + 1007, a + 1006, a + 1005, a + 1004, a + 1003,
      a + 1002, a + 1001, a + 1000] ++ σ.live := by
    rw [bl, s₅l, l₃]; simp
  have hu₄ : τ₄.used = σ₅.used := by
    refine used_eq_of (by rw [bl]) fun B hB => ?_
    have hBn : ¬ (a + 1105 ≤ B ∧ B < a + 1110) := by
      rw [s₅l, l₃] at hB
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hB
      rcases hB with h | h | h | h | h | h | h | h | h | h | h
      all_goals first
        | omega
        | exact fun hh => hdd (B - a) (by omega) (by rw [show a + (B - a) = B by omega]; exact h)
    by_cases h6 : B = a + 1006
    · subst h6
      rw [b06, s₅o _ (by simp), ca _ (by simp) (by simp), t06]; simp [atab]
    by_cases h7 : B = a + 1007
    · subst h7
      rw [b07, s₅o _ (by simp), ca _ (by simp) (by simp), ta _ (by simp) (by simp), h07]
      simp [atab, hAdef]
    by_cases h9 : B = a + 1009
    · subst h9
      rw [b09, s₅a]; simp [hIdef]
    rw [ba B h6 h7 h9 hBn]
  have hsyn : ∀ τ : HState, τ.out = σ.out → τ.out = σ.out := fun _ h => h
  refine (hk (fun h => h) τ₄ ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1000 ∨ p.1 = 1001 ∨ p.1 = 1002 ∨ p.1 = 1003 ∨ p.1 = 1004 ∨ p.1 = 1005 ∨
        p.1 = 1006 ∨ p.1 = 1007 ∨ p.1 = 1008 ∨ p.1 = 1009 := by
      simpa [decompose, decomposeShape] using hi
    rcases hi' with h | h | h | h | h | h | h | h | h | h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e00 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e01 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e02 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e03 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e04 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e05 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) b06 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) b07 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) e08 p hp h
    · exact hFLK _ _ (by unfold FLK; mem_tac) b09 p hp h
  · have hx' : p.1 = 1000 ∨ p.1 = 1001 ∨ p.1 = 1002 := by
      simpa [decompose, decomposeShape] using hx
    rcases hx' with h | h | h
    · obtain rfl := eq_of_fst_eq hVLn hp (show (1000, A) ∈ VL G es ℓ U by unfold VL; mem_tac) h
      exact g00
    · obtain rfl := eq_of_fst_eq hVLn hp
        (show (1001, #(branchSet G)) ∈ VL G es ℓ U by unfold VL; mem_tac) h
      exact g01
    · obtain rfl := eq_of_fst_eq hVLn hp (show (1002, I) ∈ VL G es ℓ U by unfold VL; mem_tac) h
      exact g02
  · exact bi.trans ((allocs_inp _ τ₃).trans (ci.trans (ti.trans ((allocs_inp _ σ₂).trans
      (pi.trans ((allocs_inp _ σ₀).trans rfl))))))
  · refine ⟨fun x hx => hVar x (by simpa [decompose, decomposeShape, win] using hx),
      fun B hB => hArr B (fun h => hB ⟨B - a, Or.inr (by
        simp only [decompose, decomposeShape, List.mem_cons, List.mem_nil_iff, or_false]; omega),
        by omega⟩) (fun h => hB ⟨B - a, Or.inl (by
        simp only [decompose, decomposeShape, sc, List.mem_range'_1]; omega), by omega⟩),
      by rw [hl₄]; simp [decompose, decomposeShape, Shape.new],
      by rw [hu₄, s₅u]; simp only [decompose]; ring,
      bO.trans ((allocs_out _ τ₃).trans (cO.trans (tO.trans ((allocs_out _ σ₂).trans
        (po.trans ((allocs_out _ σ₀).trans rfl)))))),
      bt.trans ((allocs_tape _ τ₃).trans (ct.trans (tt.trans ((allocs_tape _ σ₂).trans
        (pt.trans ((allocs_tape _ σ₀).trans rfl)))))),
      bh.trans ((allocs_head _ τ₃).trans (ch.trans (th.trans ((allocs_head _ σ₂).trans
        (ph.trans ((allocs_head _ σ₀).trans rfl))))))⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c02]
    show _ ≤ 1000 * (n + es.length + 1) + c
    omega

end GraphLinear.KernelMachine
