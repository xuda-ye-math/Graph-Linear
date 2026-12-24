import GraphLinear.Structured.Bridge
import GraphLinear.Input.Spec

/-!
# From structured programs to the machine statements

`compile_run`: a structured run of cost `c` from the start state on the input `inp` becomes a
halting machine run of `compile s` of at most `7 c` steps with the same output, from every
initial memory. Hence `runTime ≤ 7 cost` (`runTime_le_cost`).

The statements of the project are about machine programs (`Input.Exact`, `Input.Time`). Their
structured analogues `HExact` and `HTime` transfer to the compiled program: `exact_compile` and
`time_compile_le` (`T(G, H) ≤ 7 T_struct(G, H)`), so all algorithmic proofs can be done on
structured programs.
-/

namespace GraphLinear.Structured

open Machine External Input

variable {w : ℕ}

theorem sim_start (w : ℕ) (inp : List ℕ) (g : Garbage w) :
    Sim w (HState.start inp) (init w inp g) where
  var _ := rfl
  zero := rfl
  sp := rfl
  layout := trivial
  wf := ⟨List.nodup_nil, fun _ _ => rfl⟩
  cap := Nat.two_pow_pos w
  inp := rfl
  out := rfl
  tape := rfl
  head := rfl

/-- **The bridge.** A structured run of cost `c` from the start state becomes a halting machine
run of at most `7 c` steps with the same output, whatever the initial memory. -/
theorem compile_run {s : Stmt} {inp : List ℕ} {c : ℕ} {σ' : HState}
    (h : Exec w s (HState.start inp) c σ') (g : Garbage w) :
    ∃ t m', HaltsIn w (compile s) (init w inp g) t m' ∧ t ≤ 7 * c ∧ m'.out = σ'.out := by
  obtain ⟨k, m', r, p, s', b⟩ :=
    sim h (P := compile s) (o := 0) (fun _ _ => by simp [compile]) (sim_start w inp g)
      (words_init w inp g) rfl
  refine ⟨k, m', ⟨r, ?_⟩, b, s'.out⟩
  simp [Halted, p, compile, length_comp]

/-- The machine time of a compiled program is at most seven times the cost of a structured
run. -/
theorem runTime_compile_le {s : Stmt} {inp : List ℕ} {c : ℕ} {σ' : HState}
    (h : Exec w s (HState.start inp) c σ') (g : Garbage w) :
    runTime w (compile s) (init w inp g) ≤ ((7 * c : ℕ) : ℕ∞) := by
  obtain ⟨t, m', ht, hle, -⟩ := compile_run h g
  exact (runTime_le ht).trans (ENat.natCast_le_natCast.2 hle)

/-- The machine time of a compiled program is at most seven times the structured cost. -/
theorem runTime_le_cost (s : Stmt) (inp : List ℕ) (g : Garbage w) :
    runTime w (compile s) (init w inp g) ≤ 7 * cost w s (HState.start inp) := by
  by_cases h : ∃ c σ', Exec w s (HState.start inp) c σ'
  · obtain ⟨c, σ', h⟩ := h
    rw [cost_eq h]
    exact (runTime_compile_le h g).trans (le_of_eq (by push_cast; rfl))
  · have hcost : cost w s (HState.start inp) = ⊤ :=
      iInf₂_eq_top.2 fun c σ' => iInf_eq_top.2 fun he => (h ⟨c, σ', he⟩).elim
    rw [hcost]
    simp

/-! ### Transfer of the statements -/

/-- Exactness of a structured program, as in `Input.Exact`. -/
def HExact (fmt : Format) (κ : ℕ) (s : Stmt) : Prop :=
  ∃ canon, IsCanonForm canon ∧
    ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∃ c σ', Exec (wordSize κ n) s (HState.start (x ++ y)) c σ' ∧
        OutputSpec (canon n G) G H σ'.out

/-- `T(G, H)` of a structured program: its maximum cost over all numberings and
presentations. -/
noncomputable def HTime (fmt : Format) (κ : ℕ) (s : Stmt) {n : ℕ} (G H : Graph n) : ℕ∞ :=
  ⨆ (G' : Graph n) (_ : Nonempty (G ≃g G')) (H' : Graph n) (_ : Nonempty (H ≃g H'))
    (x : List ℕ) (_ : Presents fmt n G' x) (y : List ℕ) (_ : Presents fmt n H' y),
    cost (wordSize κ n) s (HState.start (x ++ y))

theorem exact_compile {fmt : Format} {κ : ℕ} {s : Stmt} (h : HExact fmt κ s) :
    Exact fmt κ (compile s) := by
  obtain ⟨canon, hc, h⟩ := h
  refine ⟨canon, hc, fun n G H x y hx hy g => ?_⟩
  obtain ⟨c, σ', he, hout⟩ := h n G H x y hx hy
  obtain ⟨t, m', ht, -, hm⟩ := compile_run he g
  exact ⟨t, m', ht, hm ▸ hout⟩

/-- **Transfer of running times.** The machine `T(G, H)` of a compiled program is at most
seven times the structured `T(G, H)`. -/
theorem time_compile_le (fmt : Format) (κ : ℕ) (s : Stmt) {n : ℕ} (G H : Graph n) :
    Time fmt κ (compile s) G H ≤ 7 * HTime fmt κ s G H := by
  refine time_le fun G' H' hG hH x y hx hy g => ?_
  refine (runTime_le_cost s (x ++ y) g).trans (mul_le_mul_right ?_ 7)
  exact le_iSup_of_le G' <| le_iSup_of_le hG <| le_iSup_of_le H' <| le_iSup_of_le hH <|
    le_iSup_of_le x <| le_iSup_of_le hx <| le_iSup_of_le y <| le_iSup_of_le hy le_rfl

/-- A uniform bound on the structured cost bounds `T(G, H)` of the compiled program. -/
theorem time_compile_le_of {fmt : Format} {κ : ℕ} {s : Stmt} {n : ℕ} {G H : Graph n} {B : ℕ}
    (h : ∀ G' H' : Graph n, Nonempty (G ≃g G') → Nonempty (H ≃g H') → ∀ x y,
      Presents fmt n G' x → Presents fmt n H' y →
        ∃ c σ', Exec (wordSize κ n) s (HState.start (x ++ y)) c σ' ∧ c ≤ B) :
    Time fmt κ (compile s) G H ≤ ((7 * B : ℕ) : ℕ∞) := by
  refine time_le fun G' H' hG hH x y hx hy g => ?_
  obtain ⟨c, σ', he, hc⟩ := h G' H' hG hH x y hx hy
  exact (runTime_compile_le he g).trans (ENat.natCast_le_natCast.2 (by omega))

end GraphLinear.Structured
