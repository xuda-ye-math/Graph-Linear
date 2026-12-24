import GraphLinear.Driver.Orient
import GraphLinear.Pilot.Colours
import GraphLinear.Pilot.Read

/-!
# Reading a graph and building the incidence lists of its working graph

The first phase on each of the two graphs, at a variable base `t` and an array base `a`:
read a presentation (`Pilot.readG`, or `Pilot.readH` with the cutoff at the edge count of the
first graph), orient the graph (`orient`), and build the incidence lists of the working graph
at the bases `t + 200`, `a + 100` (`Incidence.build`).

`frontG_runs` and `frontH_runs`: the continuation starts in a state described by `Fronted`,
after at most `120 (n + m + 1)` and `125 (n + m + 1)` operations, where `m` is the number of
edges of the first graph; the second graph is rejected exactly when its number of edges is not
`m`. The phase changes only the variables `t, …, t + 208` and the arrays `a`, `a + 13` and
`a + 100, …, a + 103`.
-/

namespace GraphLinear.Driver

open Machine Input Structured Structured.Incidence Pilot Linear

variable {w : ℕ}

/-- Orient the stored graph and build the incidence lists of the working graph. -/
def workRows (t a : ℕ) (k : Stmt) : Stmt := orient t a (build (t + 200) (a + 100) k)

/-- The first phase on the first graph. -/
def frontG (fmt : Format) (t a : ℕ) (k : Stmt) : Stmt := readG fmt t a (workRows t a k)

/-- The first phase on the second graph, with the cutoff at half the value of the variable
`c`. -/
def frontH (fmt : Format) (t a c : ℕ) (k : Stmt) : Stmt := readH fmt t a c (workRows t a k)

/-- The state after the first phase on `G`: `n`, `2 m` and the constant `1` in the variables
`t`, `t + 1`, `t + 4`, an edge list of `G` in the array `a`, and the incidence lists of an edge
list of the working graph at the bases `t + 200`, `a + 100`. -/
structure Fronted (t a n : ℕ) (G : Graph n) (τ : HState) : Prop where
  var_n : τ.var t = n
  var_m2 : τ.var (t + 1) = 2 * edgeCount G
  one : τ.var (t + 4) = 1
  edges : ∃ es : List (Fin n × Fin n), IsEdgeList G es ∧ τ.arr a = flat (vals es)
  rows : ∃ es : List (Fin n × Fin n), IsEdgeList (work G) es ∧
    HasRows (t + 200) (a + 100) n (vals es) τ

/-- An `Ext` frame as a frame from the state with the input already consumed. -/
theorem grows_setInp {V As : ℕ → Prop} {new : List ℕ} {e c : ℕ} {σ τ : HState}
    (h : Ext V As new e σ τ) (hn : ∀ B ∈ new, As B) (he : e ≤ c) :
    Grows V As c (σ.setInp τ.inp) τ where
  var := h.var
  arr := h.arr
  live B hB hl := by
    rw [h.live, List.mem_append] at hl
    exact hl.resolve_left fun h' => hB (hn B h')
  used := by rw [h.used]; simp only [HState.used_setInp]; omega
  inp := rfl
  out := h.out
  tape := h.tape
  head := h.head

/-- **The incidence lists of the working graph**, from the stored edges of `G`. -/
theorem workRows_runs (t a : ℕ) {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) :
    Runs w (workRows t a)
      (fun σ => σ.var t = n ∧ σ.var (t + 1) = 2 * es.length ∧ σ.arr a = flat (vals es) ∧
        (∀ B, a + 13 ≤ B → B < a + 104 → B ∉ σ.live) ∧
        σ.used + 5 * (n * n + n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => (∃ esX : List (Fin n × Fin n), IsEdgeList (work G) esX ∧
          HasRows (t + 200) (a + 100) n (vals esX) τ) ∧ τ.var (t + 4) = 1 ∧
        Grows (fun x => x = t + 4 ∨ win t 180 209 x)
          (fun B => B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104)) (5 * (n * n + n + 1)) σ τ)
      (fun _ => 100 * (n + edgeCount G + 1)) := by
  rintro k Q σ hQ ⟨h0, h1, hE, hl, hcap⟩ - hk
  have hmn := two_mul_edgeCount_add_le (work G)
  have hmw := edgeCount_work_le G
  unfold workRows
  refine orient_runs t a hes _ Q σ hQ ⟨h0, h1, hE, hl _ (by omega) (by omega),
    hl _ (by omega) (by omega), by omega⟩ (fun h => h.elim) fun _ τ₁ o₁ => ?_
  obtain ⟨esX, hX, hXa, hXc⟩ := o₁.edges
  have hlen : (vals esX).length = esX.length := by simp [vals]
  have hXl := hX.length_eq
  have g₁ := o₁.grows
  have u₁ := g₁.used
  refine build_runs (t + 200) (a + 100) (Parse.vals_lt esX) _ _ τ₁ (hQ.shift _)
    ⟨by rw [hlen]; omega, o₁.var_n, by rw [hlen]; exact hXc, hXa,
      g₁.not_live (by omega) (hl _ (by omega) (by omega)),
      g₁.not_live (by omega) (hl _ (by omega) (by omega)),
      g₁.not_live (by omega) (hl _ (by omega) (by omega))⟩ (fun h => h.elim) fun _ τ₂ b₂ => ?_
  have g₂ : Grows (win (t + 200) 2 9) (fun B => a + 100 + 1 ≤ B ∧ B ≤ a + 100 + 3)
      (2 * n + 2 * esX.length + 1) τ₁ τ₂ :=
    b₂.ext.grows b₂.inp (fun B hB => by simp at hB; omega) (by rw [hlen])
  refine (hk not_false τ₂ ⟨⟨esX, hX, b₂.hasRows o₁.var_n (by rw [hlen]; exact hXc)⟩, ?_,
    (g₁.trans g₂).mono (fun x hx => ?_) (fun B hB => ?_) (by omega)⟩).mono
    fun c τ' h => hQ _ _ _ ?_ h
  · rw [b₂.var _ (by omega)]
    exact o₁.one
  · simp only [win] at hx ⊢
    omega
  · omega
  · beta_reduce
    rw [hlen]
    omega

/-- **The first phase on the first graph.** Cost `120 (n + m + 1)`. -/
theorem frontG_runs (fmt : Format) (t a : ℕ) {n : ℕ} {G : Graph n} {x : List ℕ}
    (hx : Presents fmt n G x) (rest : List ℕ) :
    Runs w (frontG fmt t a)
      (fun σ => σ.inp = x ++ rest ∧ (∀ B, a ≤ B → B < a + 104 → B ∉ σ.live) ∧
        σ.used + 10 * (n * n + n + 1) < 2 ^ w)
      (fun _ => False)
      (fun σ τ => Fronted t a n G τ ∧
        Grows (win t 0 209) (fun B => B = a ∨ B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
          (7 * (n * n + n + 1)) (σ.setInp rest) τ)
      (fun _ => 120 * (n + edgeCount G + 1)) := by
  rintro k Q σ hQ ⟨hin, hl, hcap⟩ - hk
  have hmn := two_mul_edgeCount_add_le G
  unfold frontG
  refine readG_runs fmt t a hx rest _ Q σ hQ ⟨hin, hl _ (by omega) (by omega), by omega,
    by omega⟩ (fun h => h.elim) fun _ τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁⟩, e₁⟩ => ?_
  have g₁ : Grows (win t 0 12) (· = a) (2 * edgeCount G) (σ.setInp rest) τ₁ := by
    have := grows_setInp e₁ (c := 2 * edgeCount G) (fun B hB => by simpa using hB) le_rfl
    rwa [i₁] at this
  have u₁ := g₁.used
  simp only [HState.used_setInp] at u₁
  refine workRows_runs t a hes _ _ τ₁ (hQ.shift _)
    ⟨v₁0, by rw [v₁1, hes.length_eq], a₁,
      fun B h1 h2 => g₁.not_live (by omega) (hl B (by omega) h2), by omega⟩
    (fun h => h.elim) fun _ τ₂ ⟨hrows, h4, g₂⟩ => ?_
  refine (hk not_false τ₂ ⟨⟨?_, ?_, h4, ⟨es, hes, ?_⟩, hrows⟩,
    (g₁.trans g₂).mono (fun x hx => ?_) (fun B hB => ?_) (by omega)⟩).mono
    fun c τ' h => hQ _ _ _ (by beta_reduce; omega) h
  · rw [g₂.var _ (by simp [win]), v₁0]
  · rw [g₂.var _ (by simp [win]), v₁1]
  · rw [g₂.arr _ (by omega), a₁]
  · simp only [win] at hx ⊢
    omega
  · omega

/-- **The first phase on the second graph**, with the cutoff at the number `m` of edges of the
first graph (`2 m` in the variable `c`): the graph is rejected exactly when it does not have
`m` edges, and the cost is at most `125 (n + m + 1)` whatever the presentation is. -/
theorem frontH_runs (fmt : Format) (t a c : ℕ) {n : ℕ} {H : Graph n} {y : List ℕ}
    (hy : Presents fmt n H y) (rest : List ℕ) (m : ℕ) (hc : c < t ∨ t + 12 ≤ c) :
    Runs w (frontH fmt t a c)
      (fun σ => σ.inp = y ++ rest ∧ σ.var c = 2 * m ∧ m ≤ n * n ∧
        (∀ B, a ≤ B → B < a + 104 → B ∉ σ.live) ∧ σ.used + 10 * (n * n + n + 1) < 2 ^ w)
      (fun _ => edgeCount H ≠ m)
      (fun σ τ => Fronted t a n H τ ∧
        Grows (win t 0 209) (fun B => B = a ∨ B = a + 13 ∨ (a + 100 ≤ B ∧ B < a + 104))
          (7 * (n * n + n + 1)) (σ.setInp rest) τ)
      (fun _ => 125 * (n + m + 1)) := by
  rintro k Q σ hQ ⟨hin, hcv, hm, hl, hcap⟩ hex hk
  unfold frontH
  refine readH_runs fmt t a c hy rest m hc _ Q σ hQ ⟨hin, hcv, hm, hl _ (by omega) (by omega),
    by omega, by omega⟩ (fun h => hQ _ _ _ (by beta_reduce; omega) (hex h))
    fun hne τ₁ ⟨i₁, v₁0, v₁1, ⟨es, hes, a₁⟩, e₁⟩ => ?_
  have hmH : edgeCount H = m := not_not.1 hne
  have hmn := two_mul_edgeCount_add_le H
  have g₁ : Grows (win t 0 12) (· = a) (2 * m) (σ.setInp rest) τ₁ := by
    have := grows_setInp e₁ (c := 2 * m) (fun B hB => by simpa using hB) le_rfl
    rwa [i₁] at this
  have u₁ := g₁.used
  simp only [HState.used_setInp] at u₁
  refine workRows_runs t a hes _ _ τ₁ (hQ.shift _)
    ⟨v₁0, by rw [v₁1, hes.length_eq, hmH], a₁,
      fun B h1 h2 => g₁.not_live (by omega) (hl B (by omega) h2), by omega⟩
    (fun h => h.elim) fun _ τ₂ ⟨hrows, h4, g₂⟩ => ?_
  refine (hk hne τ₂ ⟨⟨?_, ?_, h4, ⟨es, hes, ?_⟩, hrows⟩,
    (g₁.trans g₂).mono (fun x hx => ?_) (fun B hB => ?_) (by omega)⟩).mono
    fun c τ' h => hQ _ _ _ (by beta_reduce; omega) h
  · rw [g₂.var _ (by simp [win]), v₁0]
  · rw [g₂.var _ (by simp [win]), v₁1, hmH]
  · rw [g₂.arr _ (by omega), a₁]
  · simp only [win] at hx ⊢
    omega
  · omega

end GraphLinear.Driver
