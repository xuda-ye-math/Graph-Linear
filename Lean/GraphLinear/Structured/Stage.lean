import GraphLinear.Structured.Runs2

/-!
# Pipelines of stages

A branch of the algorithm is a list of *stages*: routines with two continuations that read
arrays and variables established by earlier stages, allocate arrays that stay live for the rest
of the branch, and may decline. A `Shape` lists the offsets of the arrays and variables that a
stage needs and gives, its window of variables and its scratch arrays; a `Stage` adds the
program, the condition under which it declines, the cells it keeps, the free cells it needs and
its cost. `Stage.Spec` is the contract of a stage for a table of facts (`Holds`).

* `Chain FA FV shapes` (decidable): every stage reads only facts established before it and
  writes no array or variable that carries a fact;
* `runAll Ss k kN`: the stages run one inside the other, with the common declining
  continuation `kN`;
* `runAll_runs`: the contract of a chain of stages from the contracts of its stages; the cost
  `runCost Ss` counts the stages up to the first that declines;
* `pipeline_runs`: the same inside fixed windows of variables and arrays.
-/

namespace GraphLinear.Structured

open Machine

variable {w : ℕ}

/-- **The shape of a stage**: the offsets of the arrays and variables it needs, of the arrays it
allocates (in this order) and of the variables it sets for later stages, its window
`vlo, …, vhi - 1` of variable offsets and the offsets of its scratch arrays. -/
structure Shape where
  /-- The offsets of the arrays that the stage reads. -/
  needA : List ℕ := []
  /-- The offsets of the variables that the stage reads. -/
  needV : List ℕ := []
  /-- The offsets of the arrays that the stage allocates, in order. -/
  giveA : List ℕ := []
  /-- The offsets of the variables that the stage sets for later stages. -/
  giveV : List ℕ := []
  /-- The first offset of the window of variables. -/
  vlo : ℕ := 0
  /-- The end of the window of variables. -/
  vhi : ℕ := 0
  /-- The offsets of the scratch arrays. -/
  scratch : List ℕ := []

/-- **A stage**: a routine with two continuations (the rest of the branch, and what to do when
the branch declines). It reads the arrays and variables of its needs. When `dec` holds it
declines: it runs the second continuation, having allocated nothing. Otherwise it allocates the
arrays `giveA` (`keep` cells in all; they stay live for the continuation and are never written
again), establishes the table entries of `giveA` and `giveV` and runs the first continuation.
It writes no variable outside its window and no other array than its scratch arrays (which it
allocates and releases itself), needs `peak` free cells and spends at most `cost` operations. -/
structure Stage extends Shape where
  /-- The program, with its two continuations. -/
  prog : Stmt → Stmt → Stmt
  /-- The stage declines. -/
  dec : Prop := False
  /-- The number of cells of the allocated arrays. -/
  keep : ℕ := 0
  /-- The number of free cells that the stage needs. -/
  peak : ℕ := 0
  /-- The bound on the number of operations of the stage. -/
  cost : ℕ

/-- The arrays that a stage allocates, the most recent first. -/
def Shape.new (S : Shape) (a : ℕ) : List ℕ := (S.giveA.map (a + ·)).reverse

/-- The arrays that a stage may write: its scratch arrays and the arrays it allocates. -/
def Shape.arrs (S : Shape) (a B : ℕ) : Prop := ∃ i, (i ∈ S.scratch ∨ i ∈ S.giveA) ∧ B = a + i

/-- **The contract of a stage**, at the bases `t`, `a` and for the tables `FL`, `VL`. -/
def Stage.Spec (w t a : ℕ) (FL : List (ℕ × (List ℕ → Prop))) (VL : List (ℕ × ℕ))
    (S : Stage) : Prop :=
  Runs2 w S.prog
    (fun σ => Holds t a FL VL S.needA S.needV σ ∧ (∀ B, S.arrs a B → B ∉ σ.live) ∧
      σ.used + S.peak < 2 ^ w ∧ Quiet σ)
    (fun _ => S.dec)
    (fun σ τ => Holds t a FL VL S.giveA S.giveV τ ∧ τ.inp = σ.inp ∧
      Ext (win t S.vlo S.vhi) (S.arrs a) (S.new a) S.keep σ τ)
    (fun σ τ => τ.inp = σ.inp ∧ Ext (win t S.vlo S.vhi) (S.arrs a) [] 0 σ τ)
    (fun _ => S.cost)

/-- The contracts of the stages of a list: each stage is only required to meet its contract when
no earlier stage declines. -/
def Specs (w t a : ℕ) (FL : List (ℕ × (List ℕ → Prop))) (VL : List (ℕ × ℕ)) :
    List Stage → Prop
  | [] => True
  | S :: Ss => S.Spec w t a FL VL ∧ (¬ S.dec → Specs w t a FL VL Ss)

/-- The stages of a list, run one inside the other, with the common declining continuation. -/
def runAll : List Stage → Stmt → Stmt → Stmt
  | [], k, _ => k
  | S :: Ss, k, kN => S.prog (runAll Ss k kN) kN

/-- Some stage of the list declines. -/
def decOf (Ss : List Stage) : Prop := ∃ S ∈ Ss, S.dec

/-- The offsets of the arrays allocated by a list of stages. -/
def allA (Ss : List Shape) : List ℕ := Ss.flatMap (·.giveA)

/-- The offsets of the variables set by a list of stages. -/
def allV (Ss : List Shape) : List ℕ := Ss.flatMap (·.giveV)

/-- The cost of a list of stages. -/
def costOf (Ss : List Stage) : ℕ := (Ss.map (·.cost)).sum

/-- The cost of a list of stages up to the first stage that declines (all of it when no stage
declines). -/
noncomputable def runCost : List Stage → ℕ
  | [] => 0
  | S :: Ss => by classical exact S.cost + if S.dec then 0 else runCost Ss

theorem runCost_cons_of_dec {S : Stage} (Ss : List Stage) (h : S.dec) :
    runCost (S :: Ss) = S.cost := by
  simp [runCost, h]

theorem runCost_cons_of_not_dec {S : Stage} (Ss : List Stage) (h : ¬ S.dec) :
    runCost (S :: Ss) = S.cost + runCost Ss := by
  simp [runCost, h]

theorem runCost_le_costOf : ∀ Ss : List Stage, runCost Ss ≤ costOf Ss
  | [] => le_rfl
  | S :: Ss => by
    have ih := runCost_le_costOf Ss
    have e : costOf (S :: Ss) = S.cost + costOf Ss := by simp [costOf]
    by_cases h : S.dec
    · rw [runCost_cons_of_dec Ss h, e]
      omega
    · rw [runCost_cons_of_not_dec Ss h, e]
      omega

theorem runCost_append : ∀ Ss Ts : List Stage,
    runCost (Ss ++ Ts) ≤ runCost Ss + runCost Ts ∧
      (decOf Ss → runCost (Ss ++ Ts) = runCost Ss)
  | [], Ts => by simp [runCost, decOf]
  | S :: Ss, Ts => by
    obtain ⟨i1, i2⟩ := runCost_append Ss Ts
    by_cases h : S.dec
    · rw [List.cons_append, runCost_cons_of_dec _ h, runCost_cons_of_dec _ h]
      exact ⟨Nat.le_add_right _ _, fun _ => rfl⟩
    · rw [List.cons_append, runCost_cons_of_not_dec _ h, runCost_cons_of_not_dec _ h]
      refine ⟨by omega, fun hd => ?_⟩
      obtain ⟨T, hT, hd⟩ := hd
      rcases List.mem_cons.1 hT with rfl | hT
      · exact absurd hd h
      · rw [i2 ⟨T, hT, hd⟩]

/-- The cells kept by a list of stages. -/
def keepOf (Ss : List Stage) : ℕ := (Ss.map (·.keep)).sum

/-- The arrays allocated by a list of stages, the most recent first. -/
def newOf (a : ℕ) : List Shape → List ℕ
  | [] => []
  | S :: Ss => newOf a Ss ++ S.new a

/-- The free cells that a list of stages needs. -/
def capOf : List Stage → ℕ
  | [] => 0
  | S :: Ss => max S.peak (S.keep + capOf Ss)

/-- **A well-formed chain of stages**, from the offsets `FA`, `FV` of the facts at the start:
every stage finds its needs among the facts so far, and writes none of the arrays and variables
that carry a fact. -/
def Chain : List ℕ → List ℕ → List Shape → Prop
  | _, _, [] => True
  | FA, FV, S :: Ss =>
    (∀ i ∈ S.needA, i ∈ FA) ∧ (∀ x ∈ S.needV, x ∈ FV) ∧
      (∀ i ∈ FA, i ∉ S.scratch ∧ i ∉ S.giveA) ∧ (∀ x ∈ FV, ¬ (S.vlo ≤ x ∧ x < S.vhi)) ∧
      Chain (FA ++ S.giveA) (FV ++ S.giveV) Ss

instance Chain.decidable : ∀ (FA FV : List ℕ) (Ss : List Shape), Decidable (Chain FA FV Ss)
  | _, _, [] => isTrue trivial
  | FA, FV, S :: Ss =>
    have := Chain.decidable (FA ++ S.giveA) (FV ++ S.giveV) Ss
    by unfold Chain; infer_instance

theorem Chain.arrs : ∀ {Ss : List Shape} {FA FV : List ℕ},
    Chain FA FV Ss → ∀ S ∈ Ss, ∀ i ∈ FA, i ∉ S.scratch ∧ i ∉ S.giveA
  | [], _, _, _, S, hS, _, _ => by simp at hS
  | T :: Ts, FA, FV, h, S, hS, i, hi => by
    rcases List.mem_cons.1 hS with rfl | hS
    · exact h.2.2.1 i hi
    · exact Chain.arrs h.2.2.2.2 S hS i (List.mem_append_left _ hi)

theorem Shape.not_arrs {S : Shape} {a i : ℕ} (h : i ∉ S.scratch ∧ i ∉ S.giveA) :
    ¬ S.arrs a (a + i) := by
  rintro ⟨j, hj, e⟩
  obtain rfl : i = j := Nat.add_left_cancel e
  exact hj.elim h.1 h.2

/-- **The contract of a chain of stages.** Started with the facts at the offsets `FA`, `FV`,
with all arrays of the stages dead and `capOf Ss` free cells, the chain declines when some stage
declines (the arrays allocated before are then still live) and otherwise establishes the facts
of all its stages; it spends at most `runCost Ss` operations: the costs of the stages up to
the first that declines. When it declines, the arrays allocated so far are arrays of its
stages. -/
theorem runAll_runs (t a : ℕ) (FL : List (ℕ × (List ℕ → Prop))) (VL : List (ℕ × ℕ)) :
    ∀ (Ss : List Stage) (FA FV : List ℕ), Specs w t a FL VL Ss →
    Chain FA FV (Ss.map Stage.toShape) →
    Runs2 w (runAll Ss)
      (fun σ => Holds t a FL VL FA FV σ ∧ (∀ S ∈ Ss, ∀ B, S.arrs a B → B ∉ σ.live) ∧
        σ.used + capOf Ss < 2 ^ w ∧ Quiet σ)
      (fun _ => decOf Ss)
      (fun σ τ => Holds t a FL VL (FA ++ allA (Ss.map Stage.toShape))
          (FV ++ allV (Ss.map Stage.toShape)) τ ∧ τ.inp = σ.inp ∧
        Ext (fun x => ∃ S ∈ Ss, win t S.vlo S.vhi x) (fun B => ∃ S ∈ Ss, S.arrs a B)
          (newOf a (Ss.map Stage.toShape)) (keepOf Ss) σ τ)
      (fun σ τ => τ.inp = σ.inp ∧ ∃ new e, e ≤ keepOf Ss ∧ (∀ B ∈ new, ∃ S ∈ Ss, S.arrs a B) ∧
        Ext (fun x => ∃ S ∈ Ss, win t S.vlo S.vhi x) (fun B => ∃ S ∈ Ss, S.arrs a B) new e σ τ)
      (fun _ => runCost Ss)
  | [], FA, FV, _, _ => by
    intro k kN Q σ hQ hp _ hk
    have h := hk (by simp [decOf]) σ ⟨by simpa [allA, allV] using hp.1, rfl, Ext.refl σ⟩
    exact h.mono fun c τ' hq => by simpa [runCost] using hq
  | S :: Ss, FA, FV, hS, hC => by
    obtain ⟨c1, c2, c3, c4, c5⟩ : Chain FA FV (S.toShape :: Ss.map Stage.toShape) := hC
    obtain ⟨hS, hrest⟩ := hS
    intro k kN Q σ hQ hp hN hk
    obtain ⟨p1, p2, p3, p4⟩ := hp
    have hkeep : keepOf (S :: Ss) = S.keep + keepOf Ss := by simp [keepOf]
    have hV : ∀ x, win t S.vlo S.vhi x → ∃ T ∈ S :: Ss, win t T.vlo T.vhi x :=
      fun x h => ⟨S, List.mem_cons_self .., h⟩
    have hB : ∀ B, S.arrs a B → ∃ T ∈ S :: Ss, T.arrs a B :=
      fun B h => ⟨S, List.mem_cons_self .., h⟩
    have hV' : ∀ x, (∃ T ∈ Ss, win t T.vlo T.vhi x) → ∃ T ∈ S :: Ss, win t T.vlo T.vhi x :=
      fun x ⟨T, hT, h⟩ => ⟨T, List.mem_cons_of_mem _ hT, h⟩
    have hB' : ∀ B, (∃ T ∈ Ss, T.arrs a B) → ∃ T ∈ S :: Ss, T.arrs a B :=
      fun B ⟨T, hT, h⟩ => ⟨T, List.mem_cons_of_mem _ hT, h⟩
    refine hS (runAll Ss k kN) kN Q σ hQ ⟨p1.mono c1 c2, p2 S (List.mem_cons_self ..), ?_, p4⟩
      (fun hd τ hτ => ?_) fun hnd τ hτ => ?_
    · have : S.peak ≤ capOf (S :: Ss) := le_max_left _ _
      omega
    · refine (hN ⟨S, List.mem_cons_self .., hd⟩ τ
        ⟨hτ.1, [], 0, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
          hτ.2.mono hV hB⟩).mono fun c τ' hq => hQ _ _ _ ?_ hq
      beta_reduce
      rw [runCost_cons_of_dec Ss hd]
    · obtain ⟨t1, t2, t3⟩ := hτ
      have hcost := runCost_cons_of_not_dec Ss hnd
      have ih := runAll_runs t a FL VL Ss (FA ++ S.giveA) (FV ++ S.giveV) (hrest hnd) c5
      refine ih k kN (fun c o => Q (S.cost + c) o) τ (hQ.shift _)
        ⟨(p1.ext t3 (fun i hi => Shape.not_arrs (c3 i hi))
          (fun x hx hw => c4 x hx (by simp only [win] at hw; omega))).append t1,
          fun T hT B hB => ?_, ?_, t3.tape.trans p4.1, t3.head.trans p4.2⟩
        (fun hd ρ hρ => ?_) fun hnd' ρ hρ => ?_
      · rw [t3.live, List.mem_append]
        rintro (hn | hl)
        · rw [Shape.new, List.mem_reverse, List.mem_map] at hn
          obtain ⟨i, hi, rfl⟩ := hn
          exact Shape.not_arrs (Chain.arrs c5 T.toShape (List.mem_map_of_mem hT) i
            (List.mem_append_right _ hi)) hB
        · exact p2 T (List.mem_cons_of_mem _ hT) B hB hl
      · have : S.keep + capOf Ss ≤ capOf (S :: Ss) := le_max_right _ _
        rw [t3.used]
        omega
      · obtain ⟨T, hT, hd⟩ := hd
        obtain ⟨r1, new, e, he, hnew, r2⟩ := hρ
        refine (hN ⟨T, List.mem_cons_of_mem _ hT, hd⟩ ρ ⟨r1.trans t2, new ++ S.new a,
          S.keep + e, by omega, fun B hB'' => ?_, ((t3.trans r2).mono ?_ ?_)⟩).mono
            fun c τ' hq => hQ _ _ _ ?_ hq
        · rcases List.mem_append.1 hB'' with h | h
          · exact hB' B (hnew B h)
          · rw [Shape.new, List.mem_reverse, List.mem_map] at h
            obtain ⟨i, hi, rfl⟩ := h
            exact hB _ ⟨i, Or.inr hi, rfl⟩
        · exact fun x hx => hx.elim (hV x) (hV' x)
        · exact fun B hx => hx.elim (hB B) (hB' B)
        · beta_reduce
          omega
      · obtain ⟨r1, r2, r3⟩ := hρ
        have hnd'' : ¬ decOf (S :: Ss) := by
          rintro ⟨T, hT, hd⟩
          rcases List.mem_cons.1 hT with rfl | hT
          · exact hnd hd
          · exact hnd' ⟨T, hT, hd⟩
        have h := t3.trans r3
        rw [← hkeep] at h
        refine (hk hnd'' ρ ⟨by simpa [allA, allV, List.append_assoc] using r1, r2.trans t2,
          h.mono (fun x hx => hx.elim (hV x) (hV' x))
            (fun B hx => hx.elim (hB B) (hB' B))⟩).mono fun c τ' hq => hQ _ _ _ ?_ hq
        beta_reduce
        omega

/-- The arrays and the variables of a stage lie in given windows: the variable offsets
`V₀, …, V₁ - 1` and the array offsets `A₀, …, A₁ - 1`. -/
def Shape.InRange (V₀ V₁ A₀ A₁ : ℕ) (S : Shape) : Prop :=
  (S.vlo < S.vhi → V₀ ≤ S.vlo ∧ S.vhi ≤ V₁) ∧ ∀ i ∈ S.scratch ++ S.giveA, A₀ ≤ i ∧ i < A₁

instance (V₀ V₁ A₀ A₁ : ℕ) (S : Shape) : Decidable (S.InRange V₀ V₁ A₀ A₁) := by
  unfold Shape.InRange; infer_instance

/-- **The contract of a chain of stages inside fixed windows**: the variable offsets
`V₀, …, V₁ - 1` and the array offsets `A₀, …, A₁ - 1`. -/
theorem pipeline_runs {t a V₀ V₁ A₀ A₁ : ℕ} {FL : List (ℕ × (List ℕ → Prop))}
    {VL : List (ℕ × ℕ)} (Ss : List Stage) (shapes : List Shape)
    (hsh : Ss.map Stage.toShape = shapes) (FA FV : List ℕ) (hC : Chain FA FV shapes)
    (hR : ∀ S ∈ shapes, S.InRange V₀ V₁ A₀ A₁) (hSp : Specs w t a FL VL Ss) :
    Runs2 w (runAll Ss)
      (fun σ => Holds t a FL VL FA FV σ ∧ (∀ i, A₀ ≤ i → i < A₁ → a + i ∉ σ.live) ∧
        σ.used + capOf Ss < 2 ^ w ∧ Quiet σ)
      (fun _ => decOf Ss)
      (fun σ τ => Holds t a FL VL (FA ++ allA shapes) (FV ++ allV shapes) τ ∧ τ.inp = σ.inp ∧
        Ext (win t V₀ V₁) (fun B => a + A₀ ≤ B ∧ B < a + A₁) (newOf a shapes)
          (keepOf Ss) σ τ)
      (fun σ τ => τ.inp = σ.inp ∧ ∃ new e, e ≤ keepOf Ss ∧
        (∀ B ∈ new, a + A₀ ≤ B ∧ B < a + A₁) ∧
        Ext (win t V₀ V₁) (fun B => a + A₀ ≤ B ∧ B < a + A₁) new e σ τ)
      (fun _ => runCost Ss) := by
  subst hsh
  have hV : ∀ x, (∃ S ∈ Ss, win t S.vlo S.vhi x) → win t V₀ V₁ x := by
    rintro x ⟨S, hS, hx⟩
    have h := (hR S.toShape (List.mem_map_of_mem hS)).1
    simp only [win] at hx ⊢
    have := h (by omega)
    omega
  have hB : ∀ B, (∃ S ∈ Ss, S.arrs a B) → a + A₀ ≤ B ∧ B < a + A₁ := by
    rintro B ⟨S, hS, i, hi, rfl⟩
    have h := (hR S.toShape (List.mem_map_of_mem hS)).2 i (List.mem_append.2 hi)
    omega
  refine (runAll_runs t a FL VL Ss FA FV hSp hC).mono (fun σ hp => ⟨hp.1, ?_, hp.2.2⟩)
    (fun _ _ => Iff.rfl) (fun σ τ _ _ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.mono hV hB⟩)
    (fun σ τ _ _ hτ => ?_) (fun _ _ => le_rfl)
  · intro S hS B hB'
    obtain ⟨h1, h2⟩ := hB B ⟨S, hS, hB'⟩
    obtain ⟨i, rfl⟩ : ∃ i, B = a + i := ⟨B - a, by omega⟩
    exact hp.2.1 i (by omega) (by omega)
  · obtain ⟨h1, new, e, he, hnew, h2⟩ := hτ
    exact ⟨h1, new, e, he, fun B hB' => hB B (hnew B hB'), h2.mono hV hB⟩

end GraphLinear.Structured
