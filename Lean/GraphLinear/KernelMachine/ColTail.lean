import GraphLinear.KernelMachine.ColOut
import GraphLinear.Structured.Runs
import GraphLinear.Routines.DenseRank

/-!
# The kernel procedure on the machine: frames for the stage of the colours, and its last passes

Frames in the form `Ext V As [] 0` (variables outside `V` and arrays outside `As` unchanged, the
same live arrays and the same number of used cells): from the frame of a run (`ext_of_frame`),
around a scope (`ext_free_scope`) and around a dense rank with its continuation
(`ext_of_ranked`). The last passes of the stage, in two scopes of `n` cells (`1109`, `1110`):
the counts, the positions, then the ranks, the flags and the positions at the vertices
(`tail_wp`).
-/

namespace GraphLinear.KernelMachine.ColPasses

open Structured Machine Routines

variable {w : ℕ}

/-- The frame of a run that pushes onto no array, as an extension without new arrays. -/
theorem ext_of_frame {V As : ℕ → Prop} {s : Stmt} {σ τ : HState} (hf : Frame s σ τ)
    (hu : τ.used = σ.used) (hV : ∀ x, s.Assigns x → V x) (hA : ∀ B, s.Writes B → As B)
    (hp : ¬ s.Prints) (hm : ¬ s.Moves) : Ext V As [] 0 σ τ where
  var x hx := hf.var x fun h => hx (hV x h)
  arr B hB := hf.arr B fun h => hB (hA B h)
  live := by rw [hf.live, List.nil_append]
  used := by rw [hu, Nat.add_zero]
  out := hf.out hp
  tape := (hf.tape hm).1
  head := (hf.tape hm).2

/-- A run inside a scope, freed at the end. -/
theorem ext_free_scope {V As : ℕ → Prop} {σ τ : HState} {A e : ℕ}
    (h : Ext V As [] 0 (σ.alloc A e) τ) (hA : As A) (hAl : A ∉ σ.live)
    (hlen : (τ.arr A).length = e) : Ext V As [] 0 σ (τ.free A) where
  var x hx := by rw [HState.free_var, h.var x hx, HState.alloc_var]
  arr B hB := by
    have hne : B ≠ A := fun e => hB (e ▸ hA)
    rw [HState.free_arr, ite_eq_right hne, h.arr B hB, HState.alloc_arr, ite_eq_right hne]
  live := by rw [HState.free_live, h.live, List.nil_append, HState.alloc_live, List.tail_cons,
    List.nil_append]
  used := by
    have hl : τ.live = A :: σ.live := by rw [h.live, List.nil_append, HState.alloc_live]
    have h1 := HState.used_free τ hl hAl
    have h2 := h.used
    rw [HState.used_alloc σ hAl] at h2
    omega
  out := by rw [HState.free_out, h.out, HState.alloc_out]
  tape := by rw [HState.free_tape, h.tape, HState.alloc_tape]
  head := by rw [HState.free_head, h.head, HState.alloc_head]

/-- A dense rank with its continuation, the ranks freed at the end. -/
theorem ext_of_ranked {V As W : ℕ → Prop} {t RK N : ℕ} {r : ℕ → ℕ} {σ τ τ' : HState}
    (hR : Ranked t RK W N r σ τ) (h : Ext V As [] 0 τ τ') (hV : ∀ x, ScanVars t x → V x)
    (hA : ∀ B, B = RK ∨ W B → As B) (hRK : RK ∉ σ.live) (hlen : (τ'.arr RK).length = N) :
    Ext V As [] 0 σ (τ'.free RK) where
  var x hx := by rw [HState.free_var, h.var x hx, hR.keeps.var x fun h' => hx (hV x h')]
  arr B hB := by
    have hne : B ≠ RK := fun e => hB (hA B (Or.inl e))
    rw [HState.free_arr, ite_eq_right hne, h.arr B hB, hR.keeps.arr B fun h' => hB (hA B h')]
  live := by rw [HState.free_live, h.live, List.nil_append, hR.live, List.tail_cons,
    List.nil_append]
  used := by
    have hl : τ'.live = RK :: σ.live := by rw [h.live, List.nil_append, hR.live]
    have h1 := HState.used_free τ' hl hRK
    have h2 := h.used
    rw [hR.used] at h2
    omega
  out := by rw [HState.free_out, h.out, hR.keeps.out]
  tape := by rw [HState.free_tape, h.tape, hR.keeps.tape]
  head := by rw [HState.free_head, h.head, hR.keeps.head]

/-- Two extensions without new arrays. -/
theorem ext_trans0 {V As : ℕ → Prop} {σ τ ρ : HState} (h₁ : Ext V As [] 0 σ τ)
    (h₂ : Ext V As [] 0 τ ρ) : Ext V As [] 0 σ ρ :=
  (h₁.trans h₂).mono (fun _ h => h.elim id id) fun _ h => h.elim id id

/-- The arrays that the stage of the colours writes before its continuation. -/
def AsC (a B : ℕ) : Prop :=
  B = a + 1016 ∨ B = a + 1017 ∨ B = a + 1018 ∨ a + 1100 ≤ B ∧ B < a + 1300

/-- The arrays that the last passes write. -/
def AsT (a B : ℕ) : Prop :=
  B = a + 1016 ∨ B = a + 1017 ∨ B = a + 1018 ∨ B = a + 1109 ∨ B = a + 1110

/-- **The last passes.** -/
def tailP (t a : ℕ) : Stmt :=
  .scope (a + 1109) t <| .scope (a + 1110) t <|
  .seq (countP t a) <| .seq (prefP t a) (outP t a)

/-- **The last passes**: the counts, the positions, then the ranks, the flags and the
positions at the vertices. -/
theorem tail_wp {t a n : ℕ} {br ch : ℕ → ℕ} {σ : HState} (hn : σ.var t = n)
    (h1 : σ.var (t + 4) = 1) (hbr : σ.arr (a + 1001) = tab n br)
    (hch : σ.arr (a + 1108) = tab n ch) (hc : σ.arr (a + 1016) = tab n fun _ => 0)
    (hf : σ.arr (a + 1017) = tab n fun _ => 0) (hp : σ.arr (a + 1018) = tab n fun _ => 0)
    (hl9 : a + 1109 ∉ σ.live) (hl10 : a + 1110 ∉ σ.live) (hcap : σ.used + 2 * n < 2 ^ w)
    (hchn : ∀ v < n, br v ≠ 0 → ch v < n) (hw : n + 1 < 2 ^ w) :
    WP w (tailP t a) (fun c τ => c ≤ 32 * n + 20 ∧
      τ.arr (a + 1016) = (tab n fun v => if v < n ∧ br v ≠ 0 then ch v else 0) ∧
      τ.arr (a + 1017) =
        (tab n fun v => if v < n ∧ br v ≠ 0 then flagOf (cntK br ch n) ch v else 0) ∧
      τ.arr (a + 1018) =
        (tab n fun v => if v < n ∧ br v ≠ 0 then pc (cntK br ch n) (ch v) else 0) ∧
      τ.var (t + 1800) = numF br (cntK br ch n) ch n ∧
      τ.var (t + 1835) = pc (cntK br ch n) n ∧
      Ext (win t 1800 2000) (AsT a) [] 0 σ τ) σ := by
  have hl10' : a + 1110 ∉ (σ.alloc (a + 1109) n).live := by
    simp [hl10]
  unfold tailP
  rw [wp_scope, hn]
  refine ⟨hl9, by omega, ?_⟩
  rw [wp_scope]
  refine ⟨hl10', by simp [HState.used_alloc _ hl9, hn]; omega, ?_⟩
  simp only [HState.alloc_var, hn]
  set σ0 := (σ.alloc (a + 1109) n).alloc (a + 1110) n with hσ0
  rw [wp_seq]
  refine ((count_wp (ρ := σ0) (br := br) (ch := ch) (by simp [hσ0, hn]) (by simp [hσ0, h1])
    (by simp [hσ0, hbr]) (by simp [hσ0, hch]) (by simp [hσ0, replicate_eq_tab]) hchn
    hw).frame'.used_frame (fun _ _ => by simp [countP, forLoop, Stmt.Pushes])).mono
    fun c1 ρ1 ⟨⟨⟨hc1, hcnt⟩, hfr1⟩, hu1⟩ => ?_
  have e1 : ∀ x, x < t + 1830 ∨ t + 1834 < x → ρ1.var x = σ.var x := fun x hx => by
    rw [hfr1.var x fun h => by have := countP_assigns h; omega]; simp [hσ0]
  have f1 : ∀ B, B ≠ a + 1109 → ρ1.arr B = σ0.arr B := fun B hB =>
    hfr1.arr B fun h => hB (countP_writes h)
  rw [wp_seq]
  refine ((pref_wp (ρ := ρ1) (cnt := cntK br ch n) (by rw [e1 _ (by omega), hn])
    (by rw [e1 _ (by omega), h1]) hcnt
    (by rw [f1 _ (by omega)]; simp [hσ0, replicate_eq_tab]) hw).frame'.used_frame
    (fun _ _ => by simp [prefP, forLoop, Stmt.Pushes])).mono
    fun c2 ρ2 ⟨⟨⟨hc2, hacc, hnp⟩, hfr2⟩, hu2⟩ => ?_
  have e2 : ∀ x, x < t + 1835 ∨ t + 1839 < x → ρ2.var x = ρ1.var x := fun x hx =>
    hfr2.var x fun h => by have := prefP_assigns h; omega
  have f2 : ∀ B, B ≠ a + 1110 → ρ2.arr B = ρ1.arr B := fun B hB =>
    hfr2.arr B fun h => hB (prefP_writes h)
  refine ((out_wp (ρ := ρ2) (br := br) (ch := ch) (cnt := cntK br ch n)
    (np := pc (cntK br ch n)) (by rw [e2 _ (by omega), e1 _ (by omega), hn])
    (by rw [e2 _ (by omega), e1 _ (by omega), h1])
    (by rw [f2 _ (by omega), f1 _ (by omega)]; simp [hσ0, hbr])
    (by rw [f2 _ (by omega), f1 _ (by omega)]; simp [hσ0, hch])
    (by rw [f2 _ (by omega), hcnt]) hnp
    (by rw [f2 _ (by omega), f1 _ (by omega)]; simp [hσ0, hc])
    (by rw [f2 _ (by omega), f1 _ (by omega)]; simp [hσ0, hf])
    (by rw [f2 _ (by omega), f1 _ (by omega)]; simp [hσ0, hp]) hchn hw).frame'.used_frame
    (fun _ _ => by simp [outP, forLoop, Stmt.Pushes])).mono
    fun c3 ρ3 ⟨⟨⟨hc3, hout⟩, hfr3⟩, hu3⟩ => ?_
  have e3 : ∀ x, x ≠ t + 1800 → x < t + 1840 ∨ t + 1846 < x → ρ3.var x = ρ2.var x :=
    fun x h1 h2 => hfr3.var x fun h => by have := outP_assigns h; omega
  have f3 : ∀ B, B ≠ a + 1016 → B ≠ a + 1017 → B ≠ a + 1018 → ρ3.arr B = ρ2.arr B :=
    fun B b1 b2 b3 => hfr3.arr B fun h => by have := outP_writes h; omega
  have X1 : Ext (win t 1800 2000) (AsT a) [] 0 σ0 ρ1 :=
    ext_of_frame hfr1 hu1 (fun x h => by have := countP_assigns h; simp only [win]; omega)
      (fun B h => by rw [countP_writes h]; unfold AsT; omega)
      (by simp [countP, forLoop, Stmt.Prints]) (by simp [countP, forLoop, Stmt.Moves])
  have X2 : Ext (win t 1800 2000) (AsT a) [] 0 ρ1 ρ2 :=
    ext_of_frame hfr2 hu2 (fun x h => by have := prefP_assigns h; simp only [win]; omega)
      (fun B h => by rw [prefP_writes h]; unfold AsT; omega)
      (by simp [prefP, forLoop, Stmt.Prints]) (by simp [prefP, forLoop, Stmt.Moves])
  have X3 : Ext (win t 1800 2000) (AsT a) [] 0 ρ2 ρ3 :=
    ext_of_frame hfr3 hu3 (fun x h => by have := outP_assigns h; simp only [win]; omega)
      (fun B h => by have := outP_writes h; unfold AsT; omega)
      (by simp [outP, forLoop, Stmt.Prints]) (by simp [outP, forLoop, Stmt.Moves])
  have h10 : (ρ3.arr (a + 1110)).length = n := by
    rw [f3 _ (by omega) (by omega) (by omega), hnp, length_tab]
  have h9 : ((ρ3.free (a + 1110)).arr (a + 1109)).length = n := by
    rw [HState.free_arr, ite_eq_right (by omega), f3 _ (by omega) (by omega) (by omega),
      f2 _ (by omega), hcnt, length_tab]
  have X := ext_free_scope (ext_free_scope (A := a + 1110) (ext_trans0 X1 (ext_trans0 X2 X3))
    (by unfold AsT; omega) hl10' h10) (by unfold AsT; omega) hl9 h9
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, X⟩
  · simp [hout.arr_c]
  · simp [hout.arr_f]
  · simp [hout.arr_p]
  · simp [hout.var_u]
  · simp only [HState.free_var]
    rw [e3 _ (by omega) (by omega), hacc]

end GraphLinear.KernelMachine.ColPasses
