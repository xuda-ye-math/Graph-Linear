import GraphLinear.Linear.Cost

/-!
# The machine contract of the combined algorithm

The proof of the main theorem is cut into a machine half and a probability half through the
counted cost. The machine half is the contract `MachineContract Ker Sec fmt κ P A j K₀`: the
program `P` is exact, and on every graph its running time `T(G)`, the maximum over the second
graph, the numberings, the presentations and the initial memories, is at most `K₀` times the
counted cost of `G`. The contract holds for every order and every graph and contains no
probability.

Two reductions bring the contract to statements about single runs:

* exactness follows from the output through a canonical labelling relation (`OutputVia`,
  `ExactVia`, `exact_of_exactVia`): the program writes the sorted edge list of `π • G`, the
  numbering `π` and the decision, for some numbering `π` allowed by the relation on the
  presented graph; for the relation `algRel` of the combined algorithm the canonical copy is
  `canonForm` (`OutputVia.outputSpec`);
* the time clause follows from a bound on every single run by the counted cost of the presented
  first graph (`time_of_runs`), because the counted cost is an isomorphism invariant, and this
  bound splits by the branch taken on the working graph (`run_le_of_branches`).
-/

namespace GraphLinear.Linear

open Scales Input Machine

variable {n : ℕ} (Ker : KernelSide) (Sec : DenseSide)

/-! ### Exactness through a canonical labelling relation -/

/-- `out` is the sorted edge list of `π • G`, the images of `π` and the decision on `G, H`, for
a numbering `π` allowed by the relation `R` on `G`: the decision is `0` if `G` and `H` are not
isomorphic, and `1` followed by the images of an isomorphism otherwise. -/
def OutputVia (R : Graph n → Equiv.Perm (Fin n) → Prop) (G H : Graph n) (out : List ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), R G π ∧
    ((IsEmpty (G ≃g H) ∧ out = edgeWords (π • G) ++ permWords π ++ [0]) ∨
      ∃ σ : G ≃g H, out = edgeWords (π • G) ++ permWords π ++ 1 :: permWords σ)

/-- The sorted edge list of `π • G`, the images of an admissible numbering `π` and a decision
form an output through the relation. -/
theorem OutputVia.of_numbering {R : Graph n → Equiv.Perm (Fin n) → Prop} {G H : Graph n}
    {π : Equiv.Perm (Fin n)} (hπ : R G π) {d : List ℕ}
    (hd : (IsEmpty (G ≃g H) ∧ d = [0]) ∨ ∃ σ : G ≃g H, d = 1 :: permWords σ) :
    OutputVia R G H (edgeWords (π • G) ++ permWords π ++ d) := by
  refine ⟨π, hπ, ?_⟩
  rcases hd with ⟨he, rfl⟩ | ⟨σ, rfl⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨σ, rfl⟩

/-- An output through a canonical labelling relation is the required output for every canonical
copy `K` to which the admissible numberings carry the graph. -/
theorem OutputVia.outputSpec_of {R : Graph n → Equiv.Perm (Fin n) → Prop} {G H K : Graph n}
    {out : List ℕ} (h : OutputVia R G H out) (hK : ∀ π, R G π → π • G = K) :
    OutputSpec K G H out := by
  obtain ⟨π, hπ, hout⟩ := h
  have hπK := hK π hπ
  rw [hπK] at hout
  exact ⟨isoOfSmulEq hπK, hout⟩

variable {Ker Sec} in
/-- An output through the numberings of the combined algorithm is the required output for the
canonical form of the combined algorithm. -/
theorem OutputVia.outputSpec (C : ℕ → Relations.GraphCanonizer) {G H : Graph n}
    {out : List ℕ} (h : OutputVia (algRel Ker Sec (C n)) G H out) :
    OutputSpec (canonForm Ker Sec C n G) G H out :=
  h.outputSpec_of fun _ hπ => canonForm_eq Ker Sec C hπ

/-- The program halts on every input, and its output is the sorted edge list of `π • G`, the
images of `π` and the decision, for a numbering `π` allowed by the relation `R n` on the
presented first graph. -/
def ExactVia (fmt : Format) (κ : ℕ) (P : Program)
    (R : ∀ n : ℕ, Graph n → Equiv.Perm (Fin n) → Prop) : Prop :=
  ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
    ∀ g : Garbage (wordSize κ n), ∃ t s, HaltsIn (wordSize κ n) P (init _ (x ++ y) g) t s ∧
      OutputVia (R n) G H s.out

/-- A program that is exact through a canonical labelling relation is exact: the canonical
copy of `G` is `π • G` for any admissible `π`. -/
theorem exact_of_exactVia {fmt : Format} {κ : ℕ} {P : Program}
    {R : ∀ n : ℕ, Graph n → Equiv.Perm (Fin n) → Prop} (hR : ∀ n, IsCanonicalRel (R n))
    (h : ExactVia fmt κ P R) : Exact fmt κ P := by
  have hex : ∀ n (G : Graph n), ∃ π, R n G π := fun n G => by
    obtain ⟨x, hx⟩ := exists_presents fmt G
    obtain ⟨t, s, -, π, hπ, -⟩ := h n G G x x hx hx (Classical.arbitrary _)
    exact ⟨π, hπ⟩
  refine ⟨fun n G => (hex n G).choose • G, ?_, fun n G H x y hx hy g => ?_⟩
  · intro n G G' hGG'
    obtain ⟨σ, rfl⟩ := (nonempty_iso_iff G G').1 hGG'
    exact (hR n σ _ _ G (hex n G).choose_spec (hex n _).choose_spec).symm
  · obtain ⟨t, s, hhalt, hout⟩ := h n G H x y hx hy g
    exact ⟨t, s, hhalt, hout.outputSpec_of fun π hπ =>
      (hR n).smul_eq (hex n G).choose_spec hπ⟩

/-! ### The contract -/

/-- **The machine contract.** The program `P`, on words of `wordSize κ n` bits and for the
grammar `fmt`, is exact, and its running time on `G` and any second graph, over all numberings,
presentations and initial memories, is at most `K₀` times the counted cost of `G` for the
constants `A`, `j`. The bound holds for every `n` and every graph; no probability occurs. -/
structure MachineContract (fmt : Format) (κ : ℕ) (P : Program) (A j K₀ : ℕ) : Prop where
  /-- Exactness (`linear lem::exact`, first sentence). -/
  exact : Exact fmt κ P
  /-- The running time is at most `K₀` times the counted cost. -/
  time : ∀ (n : ℕ) (G : Graph n),
    TimeSup fmt κ P G ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)

/-- The time clause of the contract follows from a bound on every single run by the counted
cost of the presented first graph: the counted cost is an isomorphism invariant, so the
maximum over the numberings is covered. -/
theorem time_of_runs {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ : ℕ}
    (h : ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∀ g : Garbage (wordSize κ n), runTime (wordSize κ n) P (init _ (x ++ y) g) ≤
        ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)) (n : ℕ) (G : Graph n) :
    TimeSup fmt κ P G ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞) :=
  timeSup_le fun H => time_le fun G' H' hG _ x y hx hy g => by
    obtain ⟨φ⟩ := hG
    rw [← countedCost_iso Ker Sec A j φ]
    exact h n G' H' x y hx hy g

/-- The bound on a single run, split by the branch: `K₀ (n + m + 1 + f A j u)` when the kernel
procedure accepts the working graph, `K₀ (n + m + 1 + c)` with the counted cost `c` of the
second procedure on the working graph when it declines. -/
theorem run_le_of_branches {A j K₀ : ℕ} {G : Graph n} {t : ℕ∞}
    (hk : Ker.accepts (work G) →
      t ≤ ((K₀ * (n + edgeCount G + 1 + f A j (Ker.ambig (work G))) : ℕ) : ℕ∞))
    (hs : ¬ Ker.accepts (work G) →
      t ≤ ((K₀ * (n + edgeCount G + 1 + Sec.count A j (work G)) : ℕ) : ℕ∞)) :
    t ≤ ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞) := by
  unfold countedCost
  by_cases h : Ker.accepts (work G)
  · rw [branchCost_of_accepts Ker Sec A j h]
    exact hk h
  · rw [branchCost_of_not_accepts Ker Sec A j h]
    exact hs h

/-- The contract from its two machine statements: exactness through the numberings of the
combined algorithm, for a canonizer `C n` at each order, and the bound on every single run. -/
theorem MachineContract.of_runs {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ : ℕ}
    (C : ℕ → Relations.GraphCanonizer)
    (hexact : ExactVia fmt κ P fun n => algRel Ker Sec (C n))
    (h : ∀ n (G H : Graph n) (x y : List ℕ), Presents fmt n G x → Presents fmt n H y →
      ∀ g : Garbage (wordSize κ n), runTime (wordSize κ n) P (init _ (x ++ y) g) ≤
        ((K₀ * countedCost Ker Sec A j G : ℕ) : ℕ∞)) :
    MachineContract Ker Sec fmt κ P A j K₀ :=
  ⟨exact_of_exactVia (fun n => algRel_canonical Ker Sec (C n)) hexact,
    time_of_runs Ker Sec h⟩

variable {Ker Sec} in
/-- The contract is monotone in the factor `K₀`. -/
theorem MachineContract.mono {fmt : Format} {κ : ℕ} {P : Program} {A j K₀ K₁ : ℕ}
    (h : MachineContract Ker Sec fmt κ P A j K₀) (hK : K₀ ≤ K₁) :
    MachineContract Ker Sec fmt κ P A j K₁ :=
  ⟨h.exact, fun n G => (h.time n G).trans (by exact_mod_cast Nat.mul_le_mul_right _ hK)⟩

end GraphLinear.Linear
