import GraphLinear.Structured.ForLoop
import GraphLinear.Routines.Keeps

/-!
# The traversal of a rooted tree with an explicit stack

The walk of the stage `treeTrav` writes the traversal of the tree at a vertex `v` into the array
`TR = a + 1033` from the position `pos` (`t + 2740`), with a stack `STK = a + 1105` of vertices
and its size `sp` (`t + 2750`): pop `u`, write it, and push the children of `u` in reverse
order, so that the first child comes out next. The children of `u` are read as the block
`OUT[C[u]], …, OUT[C[u + 1] - 1]` (`Blocks`), the arrays `C = a + 1103`, `OUT = a + 1104` left by
a stable sort.

`dfs_wp`: for a traversal function `Tr` with `Tr u = u :: (ks u).flatMap Tr`, the walk writes
`Tr v` after the prefix `P` in at most `24 |Tr v|` operations. The proof runs the loop with a
potential: with the stack `s` and the written part `D` of `Tr v`, `D ++ s.flatMap Tr = Tr v`, and
`12 (2 |s.flatMap Tr| - |s|)` drops by `12 (1 + d)` when a vertex with `d` children is popped.
-/

namespace GraphLinear.KernelMachine.TreeTrav

open Structured Routines

variable {w : ℕ}

/-! ### Lists -/

theorem set_append_replicate (P : List ℕ) (m x : ℕ) :
    (P ++ List.replicate (m + 1) 0).set P.length x = (P ++ [x]) ++ List.replicate m 0 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem take_set_succ {l : List ℕ} {k x : ℕ} (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self hk, List.take_set_of_le (le_refl k)]
  rfl

theorem take_reverse_succ {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp

theorem length_le_length_flatMap {Tr : ℕ → List ℕ} :
    ∀ {s : List ℕ}, (∀ x ∈ s, Tr x ≠ []) → s.length ≤ (s.flatMap Tr).length
  | [], _ => by simp
  | x :: s, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := List.length_pos_of_ne_nil (h x List.mem_cons_self)
    have h2 := length_le_length_flatMap (s := s) fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-! ### The program -/

/-- The blocks of the children: for every `u < N`, the entries `C[u] ≤ C[u + 1] ≤ |OUT|` delimit
the children `ks u` of `u` in `OUT`. -/
def Blocks (C O : List ℕ) (ks : ℕ → List ℕ) (N : ℕ) : Prop :=
  ∀ u < N, u + 1 < C.length ∧ C[u + 1]?.getD 0 = C[u]?.getD 0 + (ks u).length ∧
    C[u + 1]?.getD 0 ≤ O.length ∧
      ∀ j < (ks u).length, O[C[u]?.getD 0 + j]?.getD 0 = (ks u)[j]?.getD 0

/-- Push the child of round `i` (in `t + 2756`): `j := e - i - 1`, `x := OUT[j]`,
`STK[sp] := x`, `sp := sp + 1`. -/
def pushRound (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 2758) (t + 2754) (t + 2756)) <|
  .seq (.alu .sub (t + 2758) (t + 2758) (t + 4)) <|
  .seq (.load (t + 2759) (a + 1104) (t + 2758)) <|
  .seq (.store (a + 1105) (t + 2750) (t + 2759)) <|
  .alu .add (t + 2750) (t + 2750) (t + 4)

/-- Push the `d` children (`d` in `t + 2755`) in reverse order. -/
def pushLoop (t a : ℕ) : Stmt := forLoop (t + 2756) (t + 2755) (t + 2757) (t + 4) (pushRound t a)

/-- Pop `u`, write it at `pos`, read its block `b = C[u]`, `e = C[u + 1]`, `d = e - b` and push
its children. -/
def popRound (t a : ℕ) : Stmt :=
  .seq (.alu .sub (t + 2750) (t + 2750) (t + 4)) <|
  .seq (.load (t + 2751) (a + 1105) (t + 2750)) <|
  .seq (.store (a + 1033) (t + 2740) (t + 2751)) <|
  .seq (.alu .add (t + 2740) (t + 2740) (t + 4)) <|
  .seq (.alu .add (t + 2752) (t + 2751) (t + 4)) <|
  .seq (.load (t + 2753) (a + 1103) (t + 2751)) <|
  .seq (.load (t + 2754) (a + 1103) (t + 2752)) <|
  .seq (.alu .sub (t + 2755) (t + 2754) (t + 2753)) <|
  pushLoop t a

/-- **The walk of the tree at `v`** (`v` in `t + 2741`): push `v`, then pop until the stack is
empty. -/
def dfs (t a : ℕ) : Stmt :=
  .seq (.const (t + 2750) 0) <| .seq (.store (a + 1105) (t + 2750) (t + 2741)) <|
  .seq (.alu .add (t + 2750) (t + 2750) (t + 4)) <| .loop (t + 2750) (popRound t a)

/-! ### Pushing the children -/

/-- **Pushing the children**: the `d` entries `OUT[b], …, OUT[b + d - 1]` go onto the stack in
reverse order, so that the stack becomes `ks ++ s`, in `8 d + 3` operations. -/
theorem pushLoop_wp {t a N b : ℕ} {ks s : List ℕ} {σ : HState}
    (hd : σ.var (t + 2755) = ks.length) (he : σ.var (t + 2754) = b + ks.length)
    (h1 : σ.var (t + 4) = 1) (hsp : σ.var (t + 2750) = s.length)
    (hst : ((σ.arr (a + 1105)).take s.length).reverse = s)
    (hS : (σ.arr (a + 1105)).length = N) (hfit : s.length + ks.length ≤ N)
    (hO : ∀ j < ks.length, b + j < (σ.arr (a + 1104)).length ∧
      (σ.arr (a + 1104))[b + j]?.getD 0 = ks[j]?.getD 0)
    (hw : N + b + 1 < 2 ^ w) :
    WP w (pushLoop t a) (fun c τ => c ≤ 8 * ks.length + 3 ∧
      τ.var (t + 2750) = (ks ++ s).length ∧
      ((τ.arr (a + 1105)).take (ks ++ s).length).reverse = ks ++ s ∧
      (τ.arr (a + 1105)).length = N) σ := by
  set d := ks.length with hdl
  refine forLoop_wp_const d (fun i ρ => ρ.var (t + 2750) = s.length + i ∧
      ((ρ.arr (a + 1105)).take (s.length + i)).reverse = ks.drop (d - i) ++ s ∧
      (ρ.arr (a + 1105)).length = N ∧ ρ.var (t + 2754) = b + d ∧
      ρ.arr (a + 1104) = σ.arr (a + 1104)) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [pushRound, Stmt.Assigns]) (by simp [pushRound, Stmt.Assigns])
    (by simp [pushRound, Stmt.Assigns]) hd h1 (by omega)
    (fun k ρ v h => by simpa using h) (fun k ρ v h => by simpa using h)
    ⟨by rw [hsp, Nat.add_zero], by simpa [hdl] using hst, hS, he, rfl⟩
    (fun i ρ hi ⟨hsp', hst', hS', he', hO'⟩ hc _ hone => ?_)
    (fun c ρ hc ⟨hsp', hst', hS', _, _⟩ _ _ _ _ => ⟨by omega, ?_, ?_, hS'⟩)
  · have hj : d - 1 - i < d := by omega
    obtain ⟨hjO, hjv⟩ := hO (d - 1 - i) hj
    have e1 : b + d - i - 1 = b + (d - 1 - i) := by omega
    wp_simp [pushRound, hc, hone, he', hsp', hO', e1, hjv]
    refine ⟨by omega, by omega, hjO, by omega, by omega, le_rfl, by omega, ?_, hS'⟩
    rw [← Nat.add_assoc, take_set_succ (by omega), List.reverse_append, hst',
      List.reverse_singleton, List.singleton_append, show d - (i + 1) = d - 1 - i by omega,
      List.drop_eq_getElem_cons (by omega : d - 1 - i < ks.length),
      show d - 1 - i + 1 = d - i by omega, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.cons_append]
  · rw [hsp', List.length_append]
    omega
  · rw [List.length_append, Nat.add_comm, hst', Nat.sub_self, List.drop_zero]

/-! ### The walk -/

/-- **The walk of the tree at `v`** writes `Tr v` after the prefix `P` of `TR`, in at most
`24 |Tr v|` operations. -/
theorem dfs_wp {t a N v m : ℕ} {Tr ks : ℕ → List ℕ} {P : List ℕ} {σ : HState}
    (hTr : ∀ u < N, Tr u = u :: (ks u).flatMap Tr) (hks : ∀ u < N, ∀ x ∈ ks u, x < N)
    (hlen : (Tr v).length ≤ N) (hv : v < N)
    (hB : Blocks (σ.arr (a + 1103)) (σ.arr (a + 1104)) ks N)
    (hOl : (σ.arr (a + 1104)).length ≤ N)
    (hvv : σ.var (t + 2741) = v) (h1 : σ.var (t + 4) = 1)
    (hpos : σ.var (t + 2740) = P.length)
    (hTR : σ.arr (a + 1033) = P ++ List.replicate m 0) (hm : (Tr v).length ≤ m)
    (hS : (σ.arr (a + 1105)).length = N)
    (hw : 2 * N + P.length + m + 2 < 2 ^ w) :
    WP w (dfs t a) (fun c τ => c ≤ 24 * (Tr v).length ∧
      τ.var (t + 2740) = P.length + (Tr v).length ∧
      τ.arr (a + 1033) = (P ++ Tr v) ++ List.replicate (m - (Tr v).length) 0 ∧
      (τ.arr (a + 1105)).length = N) σ := by
  have hne : ∀ x, x < N → Tr x ≠ [] := fun x hx => by rw [hTr x hx]; exact List.cons_ne_nil _ _
  have hTv1 : 1 ≤ (Tr v).length := List.length_pos_of_ne_nil (hne v hv)
  set C₀ := σ.arr (a + 1103) with hC₀
  set O₀ := σ.arr (a + 1104) with hO₀
  let I : HState → Prop := fun ρ => ∃ s D : List ℕ, D ++ s.flatMap Tr = Tr v ∧
    (∀ x ∈ s, x < N) ∧ ρ.var (t + 2750) = s.length ∧
    ((ρ.arr (a + 1105)).take s.length).reverse = s ∧ (ρ.arr (a + 1105)).length = N ∧
    ρ.var (t + 2740) = P.length + D.length ∧
    ρ.arr (a + 1033) = (P ++ D) ++ List.replicate (m - D.length) 0 ∧
    ρ.var (t + 4) = 1 ∧ ρ.arr (a + 1103) = C₀ ∧ ρ.arr (a + 1104) = O₀
  let Φ : HState → ℕ := fun ρ =>
    12 * (2 * (P.length + (Tr v).length - ρ.var (t + 2740)) - ρ.var (t + 2750))
  wp_simp [dfs, hvv, h1, hS]
  refine ⟨by omega, by omega, ?_⟩
  refine (wp_loop_potential I Φ (fun ρ hI hsp => ?_) ?_).mono fun c τ ⟨hI, hsp0, hc⟩ => ?_
  · obtain ⟨s, D, hDs, hsN, hsp', hst, hSl, hpos', hTR', hone, hC, hO⟩ := hI
    obtain ⟨u, s', rfl⟩ : ∃ u s', s = u :: s' := by
      cases s with
      | nil => simp at hsp'; exact absurd hsp' hsp
      | cons u s' => exact ⟨u, s', rfl⟩
    have hu : u < N := hsN u List.mem_cons_self
    have hs'N : ∀ x ∈ s', x < N := fun x hx => hsN x (List.mem_cons_of_mem _ hx)
    obtain ⟨hC1, hCe, hCO, hCk⟩ := hB u hu
    have hlen' : s'.length < (ρ.arr (a + 1105)).length := by
      have := length_le_length_flatMap (Tr := Tr) (s := u :: s') fun x hx => hne x (hsN x hx)
      have e := congrArg List.length hDs
      rw [List.length_append] at e
      simp only [List.length_cons] at this
      omega
    rw [List.length_cons, take_reverse_succ hlen', List.cons.injEq] at hst
    obtain ⟨hu', hst'⟩ := hst
    set d := (ks u).length with hd
    set b := C₀[u]?.getD 0 with hb
    have hFl : (Tr u).length = 1 + ((ks u).flatMap Tr).length := by
      rw [hTr u hu, List.length_cons]; omega
    have hL := congrArg List.length hDs
    rw [List.flatMap_cons, List.length_append, List.length_append, hFl] at hL
    have hd1 : d ≤ ((ks u).flatMap Tr).length :=
      length_le_length_flatMap fun x hx => hne x (hks u hu x hx)
    have hs1 : s'.length ≤ (s'.flatMap Tr).length :=
      length_le_length_flatMap fun x hx => hne x (hs'N x hx)
    have hTRl : (ρ.arr (a + 1033)).length = P.length + D.length + (m - D.length) := by
      rw [hTR']; simp only [List.length_append, List.length_replicate]
    have hset : (ρ.arr (a + 1033)).set (P.length + D.length) u =
        (P ++ (D ++ [u])) ++ List.replicate (m - (D ++ [u]).length) 0 := by
      rw [hTR', List.length_append, List.length_singleton,
        show m - D.length = (m - (D.length + 1)) + 1 by omega, ← List.length_append,
        set_append_replicate]
      simp
    have hgu : (ρ.arr (a + 1105))[s'.length]?.getD 0 = u := by
      rw [List.getElem?_eq_getElem hlen', Option.getD_some, hu']
    have hbO : C₀[u + 1]?.getD 0 ≤ N := le_trans hCO hOl
    wp_simp [popRound, hsp', hone, hpos', hgu, Nat.add_sub_cancel, hset, hC, hO]
    refine ⟨by omega, hlen', by omega, by omega, by omega, by omega, hC1, by omega, ?_⟩
    refine ((pushLoop_wp (N := N) (b := b) (ks := ks u) (s := s') (by simp [hCe, hd]; omega)
      (by simp [hCe, hd]) (by simp [hone]) (by simp) (by simpa using hst')
      (by simpa using hSl)
      (by omega) (fun j hj => ⟨by simp [hO]; omega, by simpa [hO] using hCk j hj⟩)
      (by omega)).frame').mono fun c τ ⟨⟨hc, hsp2, hst2, hS2⟩, hf⟩ => ?_
    have nA : ∀ x, x ≠ t + 2750 → ¬ (t + 2756 ≤ x ∧ x < t + 2760) →
        ¬ (pushLoop t a).Assigns x := fun x hx₁ hx₂ h => by
      simp only [pushLoop, pushRound, forLoop, Stmt.Assigns, false_or] at h; omega
    have nW : ∀ B, B ≠ a + 1105 → ¬ (pushLoop t a).Writes B := fun B hB h => by
      simp only [pushLoop, pushRound, forLoop, Stmt.Writes, or_false, false_or] at h; omega
    refine ⟨⟨ks u ++ s', D ++ [u], ?_, ?_, hsp2, hst2, hS2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hDs, List.flatMap_cons, hTr u hu, List.flatMap_append]
      simp
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hks u hu x hx
      · exact hs'N x hx
    · rw [hf.var _ (nA _ (by omega) (by omega))]
      simp; omega
    · rw [hf.arr _ (nW _ (by omega))]
      simp
    · rw [hf.var _ (nA _ (by omega) (by omega))]
      simp [hone]
    · rw [hf.arr _ (nW _ (by omega))]
      simp [hC]
    · rw [hf.arr _ (nW _ (by omega))]
      simp [hO]
    · have hp2 : τ.var (t + 2740) = P.length + D.length + 1 := by
        rw [hf.var _ (nA _ (by omega) (by omega))]
        simp
      simp only [Φ, hp2, hsp2, hsp', List.length_append, List.length_cons]
      omega
  · have hv0 : 0 < (σ.arr (a + 1105)).length := by omega
    refine ⟨[v], [], by simp, fun x hx => by simp at hx; omega, by simp, ?_, by simp [hS],
      by simp [hpos], by simp [hTR], by simp [h1], by simp [hC₀], by simp [hO₀]⟩
    have := take_set_succ (k := 0) (x := v) hv0
    simp only [List.take_zero, List.nil_append] at this
    simp [this]
  · obtain ⟨s, D, hDs, -, hsp', -, hSl, hpos', hTR', -⟩ := hI
    rw [hsp0] at hsp'
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hsp'.symm
    simp only [List.flatMap_nil, List.append_nil] at hDs
    subst hDs
    simp only [Φ] at hc
    refine ⟨?_, hpos', hTR', hSl⟩
    simp [hpos] at hc
    omega

end GraphLinear.KernelMachine.TreeTrav
