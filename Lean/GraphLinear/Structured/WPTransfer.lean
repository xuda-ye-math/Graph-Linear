import GraphLinear.Structured.Transfer
import GraphLinear.Structured.Logic

/-!
# From weakest preconditions to the machine statements

A weakest precondition from the start state, proved in the structured layer, gives the
statements about the compiled machine program in one step:

* `WP.compile_run`: a halting machine run of at most `7 c` steps with the same output, from
  every initial memory;
* `exact_of_wp`: exactness (`Input.Exact`) from an output specification on every presentation;
* `time_le_of_wp`: `T(G, H) ≤ 7 B` from a cost bound `B` on every presentation of every
  numbering;
* `exact_and_time_of_wp`: both at once, for a cost bound `B n m` depending on the order and the
  number of edges of `G`, which also bounds `T(G) = sup_H T(G, H)`.
-/

namespace GraphLinear.Structured

open Machine Input

variable {fmt : Format} {κ : ℕ} {s : Stmt}

/-- A structured run from the start state becomes a halting machine run of the compiled
program of at most seven steps per operation, with the same output, from every initial
memory. -/
theorem WP.compile_run {w : ℕ} {inp : List ℕ} {Q : ℕ → HState → Prop}
    (h : WP w s Q (HState.start inp)) (g : Garbage w) :
    ∃ c σ' t m, Q c σ' ∧ HaltsIn w (compile s) (init w inp g) t m ∧ t ≤ 7 * c ∧
      m.out = σ'.out := by
  obtain ⟨c, σ', he, hq⟩ := h
  obtain ⟨t, m, ht, hle, hout⟩ := Structured.compile_run he g
  exact ⟨c, σ', t, m, hq, ht, hle, hout⟩

/-- Structured exactness from an output specification on every presentation. -/
theorem hExact_of_wp (canon : ∀ n, Graph n → Graph n) (hc : IsCanonForm canon)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s (fun _ σ' => OutputSpec (canon n G) G H σ'.out)
        (HState.start (x ++ y))) :
    HExact fmt κ s :=
  ⟨canon, hc, fun n G H x y hx hy => h n G H x y hx hy⟩

/-- **Exactness in one step.** An output specification on every presentation of every pair of
graphs makes the compiled program exact. -/
theorem exact_of_wp (canon : ∀ n, Graph n → Graph n) (hc : IsCanonForm canon)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s (fun _ σ' => OutputSpec (canon n G) G H σ'.out)
        (HState.start (x ++ y))) :
    Exact fmt κ (compile s) :=
  exact_compile (hExact_of_wp canon hc h)

/-- The structured `T(G, H)` is at most a cost bound proved on every presentation of every
numbering. -/
theorem hTime_le_of_wp {n : ℕ} {G H : Graph n} {B : ℕ}
    (h : ∀ G' H' : Graph n, Nonempty (G ≃g G') → Nonempty (H ≃g H') → ∀ x y,
      Presents fmt n G' x → Presents fmt n H' y →
        WP (wordSize κ n) s (fun c _ => c ≤ B) (HState.start (x ++ y))) :
    HTime fmt κ s G H ≤ B :=
  iSup_le fun G' => iSup_le fun hG => iSup_le fun H' => iSup_le fun hH => iSup_le fun x =>
    iSup_le fun hx => iSup_le fun y => iSup_le fun hy => (h G' H' hG hH x y hx hy).cost_le

/-- **Running time in one step.** A cost bound `B` on every presentation of every numbering
gives `T(G, H) ≤ 7 B` for the compiled program. -/
theorem time_le_of_wp {n : ℕ} {G H : Graph n} {B : ℕ}
    (h : ∀ G' H' : Graph n, Nonempty (G ≃g G') → Nonempty (H ≃g H') → ∀ x y,
      Presents fmt n G' x → Presents fmt n H' y →
        WP (wordSize κ n) s (fun c _ => c ≤ B) (HState.start (x ++ y))) :
    Time fmt κ (compile s) G H ≤ ((7 * B : ℕ) : ℕ∞) :=
  time_compile_le_of fun G' H' hG hH x y hx hy => h G' H' hG hH x y hx hy

/-- A cost bound depending only on the order and the number of edges of the first graph,
proved on every presentation, bounds `T(G, H)` and `T(G)`. -/
theorem time_le_of_wp_edgeCount (B : ℕ → ℕ → ℕ)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s (fun c _ => c ≤ B n (edgeCount G)) (HState.start (x ++ y)))
    {n : ℕ} (G H : Graph n) :
    Time fmt κ (compile s) G H ≤ ((7 * B n (edgeCount G) : ℕ) : ℕ∞) ∧
      TimeSup fmt κ (compile s) G ≤ ((7 * B n (edgeCount G) : ℕ) : ℕ∞) := by
  have hT : ∀ H : Graph n, Time fmt κ (compile s) G H ≤ ((7 * B n (edgeCount G) : ℕ) : ℕ∞) :=
    fun H => time_le_of_wp fun G' H' hG _ x y hx hy => by
      obtain ⟨e⟩ := hG
      simpa [edgeCount_iso e] using h n G' H' x y hx hy
  exact ⟨hT H, timeSup_le hT⟩

/-- **Exactness and running time in one step.** A weakest precondition from the start state on
every presentation of every pair of graphs, with the required output and a cost bound
`B n (edgeCount G)`, makes the compiled program exact and bounds its `T(G, H)` and `T(G)` by
`7 B n (edgeCount G)`. -/
theorem exact_and_time_of_wp (canon : ∀ n, Graph n → Graph n) (hc : IsCanonForm canon)
    (B : ℕ → ℕ → ℕ)
    (h : ∀ n (G H : Graph n) x y, Presents fmt n G x → Presents fmt n H y →
      WP (wordSize κ n) s
        (fun c σ' => c ≤ B n (edgeCount G) ∧ OutputSpec (canon n G) G H σ'.out)
        (HState.start (x ++ y))) :
    Exact fmt κ (compile s) ∧ ∀ n (G H : Graph n),
      Time fmt κ (compile s) G H ≤ ((7 * B n (edgeCount G) : ℕ) : ℕ∞) ∧
        TimeSup fmt κ (compile s) G ≤ ((7 * B n (edgeCount G) : ℕ) : ℕ∞) :=
  ⟨exact_of_wp canon hc fun n G H x y hx hy => (h n G H x y hx hy).mono fun _ _ h' => h'.2,
    fun _ G H => time_le_of_wp_edgeCount B
      (fun n G H x y hx hy => (h n G H x y hx hy).mono fun _ _ h' => h'.1) G H⟩

end GraphLinear.Structured
