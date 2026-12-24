import GraphLinear.Structured.Arrays
import GraphLinear.Structured.WPTransfer

/-!
# Contracts of routines with continuations

Arrays live in nested scopes, so a routine that allocates arrays takes the rest of the program
as a continuation `k` and runs it inside its scopes. When the postcondition of the whole program
is a property of the cost and the output only, as it is for the output specification and the
running time, the arrays freed after `k` do not matter, and the contract of such a routine is
`Runs w r pre exit post cost`: started in a state `σ` with `pre σ`, `r k` either rejects (when
`exit σ`: it writes the word `0` and does not run `k`) or runs `k` once from a state `τ` with
`post σ τ`; in both cases the routine itself spends at most `cost σ` operations.

* `Runs.mono`, `Runs.comp` (a routine followed by a routine without rejection), `Runs.seq`
  (a plain statement as a routine);
* `reject x`: write `0` and stop, the rejection of the comparison;
* `Ext V As new e σ τ`: the frame of a routine, i.e. the variables outside `V` and the arrays
  outside `As` unchanged, the arrays `new` allocated on top of the live arrays with `e` cells in
  all, the output and the tape unchanged; `Ext.trans`, `Ext.mono`; `win t lo hi` is the window
  of variables `t + lo, …, t + hi - 1`;
* `exact_and_timeSup_of_wp`: exactness and the bound `T(G) ≤ 7 B n G` from one weakest
  precondition per presentation, for a cost bound `B n G` that is an isomorphism invariant.
-/

namespace GraphLinear.Structured

open Machine Input

variable {w : ℕ}

/-! ### Contracts -/

/-- A postcondition on the cost and the output that is antitone in the cost. -/
def CostAntitone (Q : ℕ → List ℕ → Prop) : Prop := ∀ c c' o, c ≤ c' → Q c' o → Q c o

theorem CostAntitone.shift {Q : ℕ → List ℕ → Prop} (hQ : CostAntitone Q) (d : ℕ) :
    CostAntitone (fun c o => Q (d + c) o) :=
  fun _ _ o h hq => hQ _ _ o (by omega) hq

/-- **Routine contracts.** The routine `r` takes its continuation `k`. Started in a state `σ`
with `pre σ`, it either rejects (when `exit σ`: it writes the decision `0` and does not run
`k`), or it runs `k` once from a state `τ` with `post σ τ`; in both cases it spends at most
`cost σ` operations itself. The postcondition of the whole program is on the cost and the
output only. -/
def Runs (w : ℕ) (r : Stmt → Stmt) (pre : HState → Prop) (exit : HState → Prop)
    (post : HState → HState → Prop) (cost : HState → ℕ) : Prop :=
  ∀ (k : Stmt) (Q : ℕ → List ℕ → Prop) (σ : HState), CostAntitone Q → pre σ →
    (exit σ → Q (cost σ) (σ.out ++ [0])) →
    (¬ exit σ → ∀ τ, post σ τ → WP w k (fun c τ' => Q (cost σ + c) τ'.out) τ) →
    WP w (r k) (fun c τ' => Q c τ'.out) σ

variable {r r₁ r₂ : Stmt → Stmt} {pre pre' pre₂ exit exit' exit₁ : HState → Prop}
  {post post' post₁ post₂ : HState → HState → Prop} {cost cost' cost₁ cost₂ : HState → ℕ}

/-- Weakening of a contract. -/
theorem Runs.mono (h : Runs w r pre exit post cost) (hpre : ∀ σ, pre' σ → pre σ)
    (hexit : ∀ σ, pre' σ → (exit' σ ↔ exit σ))
    (hpost : ∀ σ τ, pre' σ → ¬ exit σ → post σ τ → post' σ τ)
    (hcost : ∀ σ, pre' σ → cost σ ≤ cost' σ) : Runs w r pre' exit' post' cost' := by
  intro k Q σ hQ hp hex hk
  have hp' := hpre σ hp
  refine h k Q σ hQ hp' (fun he => hQ _ _ _ (hcost σ hp) (hex ((hexit σ hp).2 he)))
    fun hne τ hτ => ?_
  refine (hk (fun he => hne ((hexit σ hp).1 he)) τ (hpost σ τ hp hne hτ)).mono
    fun c τ' hq => hQ _ _ _ (by have := hcost σ hp; omega) hq

/-- **Composition.** A routine followed by a routine that does not reject. -/
theorem Runs.comp (h₁ : Runs w r₁ pre exit₁ post₁ cost₁)
    (h₂ : Runs w r₂ pre₂ (fun _ => False) post₂ cost₂) (c₂ : HState → ℕ)
    (hmid : ∀ σ τ, pre σ → ¬ exit₁ σ → post₁ σ τ → pre₂ τ)
    (hcost : ∀ σ τ, pre σ → ¬ exit₁ σ → post₁ σ τ → cost₂ τ ≤ c₂ σ) :
    Runs w (fun k => r₁ (r₂ k)) pre exit₁ (fun σ ρ => ∃ τ, post₁ σ τ ∧ post₂ τ ρ)
      (fun σ => cost₁ σ + c₂ σ) := by
  intro k Q σ hQ hp hex hk
  refine h₁ (r₂ k) Q σ hQ hp (fun he => hQ _ _ _ (Nat.le_add_right _ _) (hex he))
    fun hne τ hτ => ?_
  have hc := hcost σ τ hp hne hτ
  refine h₂ k (fun c o => Q (cost₁ σ + c) o) τ (hQ.shift _) (hmid σ τ hp hne hτ)
    (fun h => h.elim) fun _ ρ hρ => ?_
  refine (hk hne ρ ⟨τ, hτ, hρ⟩).mono fun c ρ' hq => hQ _ _ _ ?_ hq
  beta_reduce
  omega

/-- A plain statement with a weakest precondition is a routine that does not reject. -/
theorem Runs.seq {s : Stmt}
    (h : ∀ σ, pre σ → WP w s (fun c τ => c ≤ cost σ ∧ post σ τ) σ) :
    Runs w (fun k => .seq s k) pre (fun _ => False) post cost := by
  rintro k Q σ hQ hp - hk
  rw [wp_seq]
  refine (h σ hp).mono fun c τ ⟨hc, hτ⟩ => ?_
  exact (hk not_false τ hτ).mono fun c' τ' hq => hQ _ _ _ (by omega) hq

/-! ### Rejection -/

/-- Reject: write the decision `0` (through the variable `x`) and do nothing more. -/
def reject (x : ℕ) : Stmt := .seq (.const x 0) (.write x)

theorem wp_reject {x : ℕ} {Q : ℕ → HState → Prop} {σ : HState} :
    WP w (reject x) Q σ ↔ Q 2 ((σ.setVar x 0).setOut (σ.out ++ [0])) := by
  rw [reject, wp_seq, wp_const]
  simp [wp_write]

/-- The rejection establishes the postcondition of a rejecting routine. -/
theorem wp_reject_of {x : ℕ} {Q : ℕ → List ℕ → Prop} {σ : HState} (h : Q 2 (σ.out ++ [0])) :
    WP w (reject x) (fun c τ => Q c τ.out) σ :=
  wp_reject.2 (by simpa using h)

/-! ### Frames -/

/-- The frame of a routine: variables outside `V` and arrays outside `As` unchanged, the arrays
`new` allocated on top of the live arrays with `e` cells in all, the output and the tape
unchanged. -/
structure Ext (V As : ℕ → Prop) (new : List ℕ) (e : ℕ) (σ τ : HState) : Prop where
  var : ∀ x, ¬ V x → τ.var x = σ.var x
  arr : ∀ B, ¬ As B → τ.arr B = σ.arr B
  live : τ.live = new ++ σ.live
  used : τ.used = σ.used + e
  out : τ.out = σ.out
  tape : τ.tape = σ.tape
  head : τ.head = σ.head

namespace Ext

variable {V V' As As' : ℕ → Prop} {new new' : List ℕ} {e e' : ℕ} {σ τ ρ : HState}

theorem refl (σ : HState) : Ext V As [] 0 σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : Ext V As new e σ τ) (h₂ : Ext V' As' new' e' τ ρ) :
    Ext (fun x => V x ∨ V' x) (fun B => As B ∨ As' B) (new' ++ new) (e + e') σ ρ where
  var x hx := (h₂.var x fun h => hx (Or.inr h)).trans (h₁.var x fun h => hx (Or.inl h))
  arr B hB := (h₂.arr B fun h => hB (Or.inr h)).trans (h₁.arr B fun h => hB (Or.inl h))
  live := by rw [h₂.live, h₁.live, List.append_assoc]
  used := by rw [h₂.used, h₁.used, Nat.add_assoc]
  out := h₂.out.trans h₁.out
  tape := h₂.tape.trans h₁.tape
  head := h₂.head.trans h₁.head

theorem mono (h : Ext V As new e σ τ) (hV : ∀ x, V x → V' x) (hA : ∀ B, As B → As' B) :
    Ext V' As' new e σ τ where
  var x hx := h.var x fun h' => hx (hV x h')
  arr B hB := h.arr B fun h' => hB (hA B h')
  live := h.live
  used := h.used
  out := h.out
  tape := h.tape
  head := h.head

end Ext

/-- The window of variables `t + lo, …, t + hi - 1`. -/
def win (t lo hi : ℕ) (x : ℕ) : Prop := t + lo ≤ x ∧ x < t + hi

/-- Side conditions of frames: membership in windows of variables and in sets of arrays. -/
macro "frame_tac" : tactic => `(tactic| first
  | omega
  | (beta_reduce; omega)
  | (simp only [win]; omega)
  | (beta_reduce; simp only [win]; omega)
  | simp [win])

/-! ### Transfer -/

/-- **Exactness and `T(G)` in one step**, for a cost bound `B n G` that is an isomorphism
invariant: a weakest precondition from the start state on every presentation of every pair of
graphs, with the required output and the cost bound `B n G`, makes the compiled program exact
and bounds its `T(G)` by `7 B n G`. -/
theorem exact_and_timeSup_of_wp {fmt : Format} {κ : ℕ} {s : Stmt}
    (canon : ∀ n, Graph n → Graph n) (hc : IsCanonForm canon) (B : ∀ n, Graph n → ℕ)
    (hB : ∀ n (G G' : Graph n), Nonempty (G ≃g G') → B n G = B n G')
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s (fun c σ' => c ≤ B n G ∧ OutputSpec (canon n G) G H σ'.out)
        (HState.start (x ++ y))) :
    Exact fmt κ (compile s) ∧
      ∀ n (G : Graph n), TimeSup fmt κ (compile s) G ≤ ((7 * B n G : ℕ) : ℕ∞) := by
  refine ⟨exact_of_wp canon hc fun n G H x y hx hy => (h n G H x y hx hy).mono
    fun _ _ h' => h'.2, fun n G => ?_⟩
  refine timeSup_le fun H => time_le_of_wp fun G' H' hG _ x y hx hy => ?_
  rw [hB n G G' hG]
  exact (h n G' H' x y hx hy).mono fun _ _ h' => h'.1

end GraphLinear.Structured
