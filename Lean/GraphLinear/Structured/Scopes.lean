import GraphLinear.Structured.Runs

/-!
# Nested scopes, dead arrays and small frames

Tools for programs that allocate a block of arrays and run their stages on it.

* `Exec.dead_nil`, `WP.dead_nil`: an array that is dead and empty before a run is empty after
  it. So a routine that frees its scratch arrays leaves them empty, whatever it does inside.
* `wp_ite_of_ne`, `wp_ite_of_eq`: the conditional with a known test.
* `ext_setVar`, `ext_log`: the frames of an assignment and of a store followed by two
  assignments.
* `scopes L k`: the nested scopes that allocate the arrays of the list `L`, with the state
  `allocs σ L` after the allocations and the rule `wp_scopes`.
-/

namespace GraphLinear.Structured

open Machine

variable {w : ℕ}

/-! ### Dead arrays -/

/-- An array that is dead and empty before a run is empty after it: a store needs a cell, a
push goes to a live array, and a scope empties its array at the end. -/
theorem Exec.dead_nil {s : Stmt} {σ σ' : HState} {c : ℕ} (h : Exec w s σ c σ') {B : ℕ}
    (hB : B ∉ σ.live) (h0 : σ.arr B = []) : σ'.arr B = [] := by
  induction h with
  | store A i y σ h =>
    show Function.update σ.arr A _ B = []
    by_cases e : B = A
    · subst e
      rw [h0] at h
      exact absurd h (by simp)
    · rw [Function.update_of_ne e]
      exact h0
  | push A y σ hA h =>
    show Function.update σ.arr A _ B = []
    have e : B ≠ A := fun e => hB (by subst e; exact List.mem_of_mem_head? hA)
    rw [Function.update_of_ne e]
    exact h0
  | seq h₁ _ ih₁ ih₂ => exact ih₂ (by rw [h₁.live_eq]; exact hB) (ih₁ hB h0)
  | iteT _ _ ih => exact ih hB h0
  | iteF _ _ ih => exact ih hB h0
  | loopT _ h₁ _ ih₁ ih₂ => exact ih₂ (by rw [h₁.live_eq]; exact hB) (ih₁ hB h0)
  | loopF _ => exact h0
  | @scope A e s σ σ' k hA _ _ ih =>
    show Function.update σ'.arr A [] B = []
    by_cases e' : B = A
    · subst e'
      exact Function.update_self ..
    · rw [Function.update_of_ne e']
      refine ih (fun hm => ?_) ?_
      · rcases List.mem_cons.1 hm with h | h
        · exact e' h
        · exact hB h
      · show Function.update σ.arr A _ B = []
        rw [Function.update_of_ne e']
        exact h0
  | _ => exact h0

/-- The arrays that are dead and empty before a routine are empty after it. -/
theorem WP.dead_nil {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (h : WP w s Q σ) :
    WP w s (fun c τ => Q c τ ∧ ∀ B, B ∉ σ.live → σ.arr B = [] → τ.arr B = []) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, fun B hB h0 => he.dead_nil hB h0⟩

/-! ### Conditionals and small frames -/

theorem wp_ite_of_ne {c : ℕ} {s s' : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (h : σ.var c ≠ 0) (hs : WP w s (fun k σ' => Q (k + 1) σ') σ) : WP w (.ite c s s') Q σ :=
  wp_ite.2 (by simp only [h, ↓reduceIte]; exact hs)

theorem wp_ite_of_eq {c : ℕ} {s s' : Stmt} {Q : ℕ → HState → Prop} {σ : HState}
    (h : σ.var c = 0) (hs : WP w s' (fun k σ' => Q (k + 1) σ') σ) : WP w (.ite c s s') Q σ :=
  wp_ite.2 (by simp only [h, ↓reduceIte]; exact hs)

/-- The frame of an assignment. -/
theorem ext_setVar (σ : HState) (x y : ℕ) :
    Ext (· = x) (fun _ => False) [] 0 σ (σ.setVar x y) where
  var z hz := by simp only [HState.setVar_var]; exact Function.update_of_ne hz _ _
  arr _ _ := rfl
  live := rfl
  used := rfl
  out := rfl
  tape := rfl
  head := rfl

/-- The frame of a store into an array followed by two assignments. -/
theorem ext_log (σ : HState) (A : ℕ) (l : List ℕ) (hl : l.length = (σ.arr A).length)
    (x y vx vy : ℕ) :
    Ext (fun z => z = x ∨ z = y) (· = A) [] 0 σ (((σ.setArr A l).setVar x vx).setVar y vy) where
  var z hz := by
    have h1 : z ≠ x := fun e => hz (Or.inl e)
    have h2 : z ≠ y := fun e => hz (Or.inr e)
    simp [h1, h2]
  arr B hB := by simp [show B ≠ A from hB]
  live := rfl
  used := by simp [HState.used_setArr _ hl]
  out := rfl
  tape := rfl
  head := rfl

/-! ### Nested scopes -/

/-- Nested scopes: allocate the arrays of the list `L` (the name of the array and the variable
that holds its size), the first one outermost. -/
def scopes (L : List (ℕ × ℕ)) (k : Stmt) : Stmt := L.foldr (fun p s => .scope p.1 p.2 s) k

/-- The state after the allocations of `scopes`. -/
def allocs (σ : HState) (L : List (ℕ × ℕ)) : HState :=
  L.foldl (fun ρ p => ρ.alloc p.1 (ρ.var p.2)) σ

theorem allocs_cons (σ : HState) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    allocs σ (p :: L) = allocs (σ.alloc p.1 (σ.var p.2)) L := rfl

theorem allocs_var : ∀ (L : List (ℕ × ℕ)) (σ : HState), (allocs σ L).var = σ.var
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_var L]; rfl

theorem allocs_inp : ∀ (L : List (ℕ × ℕ)) (σ : HState), (allocs σ L).inp = σ.inp
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_inp L]; rfl

theorem allocs_out : ∀ (L : List (ℕ × ℕ)) (σ : HState), (allocs σ L).out = σ.out
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_out L]; rfl

theorem allocs_tape : ∀ (L : List (ℕ × ℕ)) (σ : HState), (allocs σ L).tape = σ.tape
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_tape L]; rfl

theorem allocs_head : ∀ (L : List (ℕ × ℕ)) (σ : HState), (allocs σ L).head = σ.head
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_head L]; rfl

theorem allocs_live : ∀ (L : List (ℕ × ℕ)) (σ : HState),
    (allocs σ L).live = (L.map Prod.fst).reverse ++ σ.live
  | [], _ => rfl
  | p :: L, σ => by rw [allocs_cons, allocs_live L]; simp

theorem allocs_arr_of_not_mem : ∀ (L : List (ℕ × ℕ)) (σ : HState) (B : ℕ),
    B ∉ L.map Prod.fst → (allocs σ L).arr B = σ.arr B
  | [], _, _, _ => rfl
  | p :: L, σ, B, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [allocs_cons, allocs_arr_of_not_mem L _ B h.2]
    simp [h.1]

theorem allocs_length : ∀ (L : List (ℕ × ℕ)) (σ : HState), (L.map Prod.fst).Nodup →
    ∀ p ∈ L, ((allocs σ L).arr p.1).length = σ.var p.2
  | [], _, _, p, hp => absurd hp (by simp)
  | q :: L, σ, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [allocs_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [allocs_arr_of_not_mem L _ _ hnd.1]
      simp
    · rw [allocs_length L _ hnd.2 p hp]
      rfl

theorem allocs_used : ∀ (L : List (ℕ × ℕ)) (σ : HState), (L.map Prod.fst).Nodup →
    (∀ p ∈ L, p.1 ∉ σ.live) → (allocs σ L).used = σ.used + (L.map fun p => σ.var p.2).sum
  | [], _, _, _ => rfl
  | p :: L, σ, hnd, hl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hl p (List.mem_cons_self ..)
    rw [allocs_cons, allocs_used L _ hnd.2 fun q hq => by
      simp only [HState.alloc_live, List.mem_cons, not_or]
      exact ⟨fun e => hnd.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩), hl q (List.mem_cons_of_mem _ hq)⟩,
      HState.used_alloc _ hp]
    simp [Nat.add_assoc]

/-- **Nested scopes** before a continuation whose postcondition is on the cost and the output:
the arrays are distinct and dead, the cells fit, and the continuation runs from the state with
all arrays allocated; the scopes cost one operation and one cell-filling per cell. -/
theorem wp_scopes {k : Stmt} : ∀ (L : List (ℕ × ℕ)) (σ : HState) (Q : ℕ → List ℕ → Prop),
    (L.map Prod.fst).Nodup → (∀ p ∈ L, p.1 ∉ σ.live) →
    σ.used + (L.map fun p => σ.var p.2).sum < 2 ^ w →
    WP w k (fun c τ => Q (c + (L.map fun p => σ.var p.2 + 1).sum) τ.out) (allocs σ L) →
    WP w (scopes L k) (fun c τ => Q c τ.out) σ
  | [], σ, Q, _, _, _, h => by simpa [scopes, allocs] using h
  | p :: L, σ, Q, hnd, hl, hcap, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hl p (List.mem_cons_self ..)
    show WP w (.scope p.1 p.2 (scopes L k)) _ σ
    rw [wp_scope]
    simp only [List.map_cons, List.sum_cons] at hcap h
    refine ⟨hp, by omega, ?_⟩
    simp only [HState.free_out]
    refine wp_scopes L (σ.alloc p.1 (σ.var p.2)) (fun c o => Q (c + σ.var p.2 + 1) o) hnd.2
      (fun q hq => ?_) ?_ ?_
    · simp only [HState.alloc_live, List.mem_cons, not_or]
      exact ⟨fun e => hnd.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩), hl q (List.mem_cons_of_mem _ hq)⟩
    · rw [HState.used_alloc _ hp]
      simp only [HState.alloc_var]
      omega
    · rw [allocs_cons] at h
      simp only [HState.alloc_var]
      refine h.mono fun c τ hq => ?_
      rwa [show c + (L.map fun p => σ.var p.2 + 1).sum + σ.var p.2 + 1 =
        c + (σ.var p.2 + 1 + (L.map fun p => σ.var p.2 + 1).sum) by omega]


end GraphLinear.Structured
