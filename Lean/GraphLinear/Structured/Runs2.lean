import GraphLinear.Structured.Runs

/-!
# Contracts of routines with two continuations

A routine that may decline takes two continuations: the rest of the program for the accepting
case and the program to run when it declines. `Runs2 w r pre dec post postN cost` is the
contract of such a routine `r`: started in a state `σ` with `pre σ`, `r k kN` runs `kN` once
from a state `τ` with `postN σ τ` when `dec σ`, and `k` once from a state `τ` with `post σ τ`
otherwise, and spends at most `cost σ` operations itself.

* `Runs2.reject`: with the rejection as the declining continuation, a contract `Runs`;
* `Runs2.comp`, `Runs2.mono`: composition with a routine that does not reject, weakening;
* `Quiet σ`: the tape is blank and the head is at the origin;
* `Holds t a FL VL IA IV σ`: the entries of a table `FL` of contents of arrays and of a table
  `VL` of values of variables hold in `σ` at the listed offsets from the bases `a` and `t`.
-/

namespace GraphLinear.Structured

open Machine

variable {w : ℕ}

/-- **Contracts of routines with two continuations.** The routine `r` takes the continuation
`k` of the accepting case and the continuation `kN` of the declining case. Started in a state
`σ` with `pre σ`, it runs `kN` once from a state `τ` with `postN σ τ` when `dec σ`, and `k` once
from a state `τ` with `post σ τ` otherwise; in both cases it spends at most `cost σ` operations
itself. -/
def Runs2 (w : ℕ) (r : Stmt → Stmt → Stmt) (pre dec : HState → Prop)
    (post postN : HState → HState → Prop) (cost : HState → ℕ) : Prop :=
  ∀ (k kN : Stmt) (Q : ℕ → List ℕ → Prop) (σ : HState), CostAntitone Q → pre σ →
    (dec σ → ∀ τ, postN σ τ → WP w kN (fun c τ' => Q (cost σ + c) τ'.out) τ) →
    (¬ dec σ → ∀ τ, post σ τ → WP w k (fun c τ' => Q (cost σ + c) τ'.out) τ) →
    WP w (r k kN) (fun c τ' => Q c τ'.out) σ

/-- A routine with two continuations whose declining continuation is the rejection is a routine
with one continuation that rejects. -/
theorem Runs2.reject {r : Stmt → Stmt → Stmt} {pre dec : HState → Prop}
    {post postN : HState → HState → Prop} {cost : HState → ℕ} {x : ℕ}
    (h : Runs2 w r pre dec post postN cost) (hN : ∀ σ τ, postN σ τ → τ.out = σ.out) :
    Runs w (fun k => r k (reject x)) pre dec post (fun σ => cost σ + 2) := by
  intro k Q σ hQ hp hex hk
  refine h k (Structured.reject x) Q σ hQ hp (fun hd τ hτ => ?_) fun hd τ hτ => ?_
  · refine wp_reject_of ?_
    rw [hN σ τ hτ]
    exact hex hd
  · exact (hk hd τ hτ).mono fun c τ' hq =>
      hQ _ _ _ (show cost σ + c ≤ cost σ + 2 + c by omega) hq

/-- A routine with two continuations followed, in the accepting case, by a routine that does
not reject. -/
theorem Runs2.comp {r : Stmt → Stmt → Stmt} {r₂ : Stmt → Stmt} {pre dec pre₂ : HState → Prop}
    {post postN post₂ : HState → HState → Prop} {cost cost₂ : HState → ℕ}
    (h₁ : Runs2 w r pre dec post postN cost)
    (h₂ : Runs w r₂ pre₂ (fun _ => False) post₂ cost₂) (c₂ : HState → ℕ)
    (hmid : ∀ σ τ, pre σ → ¬ dec σ → post σ τ → pre₂ τ)
    (hcost : ∀ σ τ, pre σ → ¬ dec σ → post σ τ → cost₂ τ ≤ c₂ σ) :
    Runs2 w (fun k kN => r (r₂ k) kN) pre dec (fun σ ρ => ∃ τ, post σ τ ∧ post₂ τ ρ) postN
      (fun σ => cost σ + c₂ σ) := by
  intro k kN Q σ hQ hp hN hk
  refine h₁ (r₂ k) kN Q σ hQ hp (fun hd τ hτ => ?_) fun hd τ hτ => ?_
  · exact (hN hd τ hτ).mono fun c τ' hq =>
      hQ _ _ _ (show cost σ + c ≤ cost σ + c₂ σ + c by omega) hq
  · have hc := hcost σ τ hp hd hτ
    refine h₂ k (fun c o => Q (cost σ + c) o) τ (hQ.shift _) (hmid σ τ hp hd hτ)
      (fun h => h.elim) fun _ ρ hρ => ?_
    refine (hk hd ρ ⟨τ, hτ, hρ⟩).mono fun c ρ' hq => hQ _ _ _ ?_ hq
    beta_reduce
    omega

/-- Weakening of a contract with two continuations. -/
theorem Runs2.mono {r : Stmt → Stmt → Stmt} {pre pre' dec dec' : HState → Prop}
    {post post' postN postN' : HState → HState → Prop} {cost cost' : HState → ℕ}
    (h : Runs2 w r pre dec post postN cost) (hpre : ∀ σ, pre' σ → pre σ)
    (hdec : ∀ σ, pre' σ → (dec' σ ↔ dec σ))
    (hpost : ∀ σ τ, pre' σ → ¬ dec σ → post σ τ → post' σ τ)
    (hpostN : ∀ σ τ, pre' σ → dec σ → postN σ τ → postN' σ τ)
    (hcost : ∀ σ, pre' σ → cost σ ≤ cost' σ) : Runs2 w r pre' dec' post' postN' cost' := by
  intro k kN Q σ hQ hp hN hk
  have hc := hcost σ hp
  refine h k kN Q σ hQ (hpre σ hp) (fun hd τ hτ => ?_) fun hd τ hτ => ?_
  · exact (hN ((hdec σ hp).2 hd) τ (hpostN σ τ hp hd hτ)).mono fun c τ' hq =>
      hQ _ _ _ (by omega) hq
  · exact (hk (fun h' => hd ((hdec σ hp).1 h')) τ (hpost σ τ hp hd hτ)).mono fun c τ' hq =>
      hQ _ _ _ (by omega) hq

/-- The tape is blank and the head is at the origin. -/
def Quiet (σ : HState) : Prop := σ.tape = (fun _ => false) ∧ σ.head = 0

/-- **Facts about a state**, read from a table `FL` of the contents of the arrays (offset from
the array base `a`, property of the array) and a table `VL` of the values of the variables
(offset from the variable base `t`, value): the entries of the tables at the array offsets `IA`
and the variable offsets `IV` hold. -/
def Holds (t a : ℕ) (FL : List (ℕ × (List ℕ → Prop))) (VL : List (ℕ × ℕ)) (IA IV : List ℕ)
    (σ : HState) : Prop :=
  (∀ p ∈ FL, p.1 ∈ IA → p.2 (σ.arr (a + p.1))) ∧ ∀ p ∈ VL, p.1 ∈ IV → σ.var (t + p.1) = p.2

/-- The table entry "the array at offset `i` is the list `c`". -/
def is (i : ℕ) (c : List ℕ) : ℕ × (List ℕ → Prop) := (i, fun l => l = c)

variable {t a : ℕ} {FL : List (ℕ × (List ℕ → Prop))} {VL : List (ℕ × ℕ)}
  {IA IA' IV IV' : List ℕ} {σ τ : HState}

theorem Holds.ext {W B : ℕ → Prop} {new : List ℕ} {e : ℕ} (h : Holds t a FL VL IA IV σ)
    (he : Ext W B new e σ τ) (hA : ∀ i ∈ IA, ¬ B (a + i)) (hV : ∀ x ∈ IV, ¬ W (t + x)) :
    Holds t a FL VL IA IV τ :=
  ⟨fun p hp hi => by rw [he.arr _ (hA _ hi)]; exact h.1 p hp hi,
    fun p hp hx => (he.var _ (hV _ hx)).trans (h.2 p hp hx)⟩

theorem Holds.append (h : Holds t a FL VL IA IV σ) (h' : Holds t a FL VL IA' IV' σ) :
    Holds t a FL VL (IA ++ IA') (IV ++ IV') σ :=
  ⟨fun p hp hi => (List.mem_append.1 hi).elim (h.1 p hp) (h'.1 p hp),
    fun p hp hx => (List.mem_append.1 hx).elim (h.2 p hp) (h'.2 p hp)⟩

theorem Holds.mono (h : Holds t a FL VL IA IV σ) (hA : ∀ i ∈ IA', i ∈ IA)
    (hV : ∀ x ∈ IV', x ∈ IV) : Holds t a FL VL IA' IV' σ :=
  ⟨fun p hp hi => h.1 p hp (hA _ hi), fun p hp hx => h.2 p hp (hV _ hx)⟩

theorem Holds.arr_eq {i : ℕ} {c : List ℕ} (h : Holds t a FL VL IA IV σ) (hc : is i c ∈ FL)
    (hi : i ∈ IA) : σ.arr (a + i) = c :=
  h.1 _ hc hi

theorem Holds.var_eq {x v : ℕ} (h : Holds t a FL VL IA IV σ) (hv : (x, v) ∈ VL)
    (hx : x ∈ IV) : σ.var (t + x) = v :=
  h.2 _ hv hx

end GraphLinear.Structured
