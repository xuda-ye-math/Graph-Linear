import GraphLinear.Basic
import GraphLinear.Refine.Rank
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Card

/-!
# Colour refinement

A colouring of a graph on `[n]` is a map `c : Fin n → α` into a linear order. Its cells are its
colour classes; a vertex is a singleton when no other vertex has its colour, and the colouring is
discrete when every vertex is a singleton.

One full round of refinement (refinement def::select with `A = V`) gives every vertex the
signature consisting of its old colour and the sorted list of the old colours of its neighbours,
and replaces the signatures by their dense ranks in the lexicographic order. The new colours are
natural numbers below `n`. Round one from the constant colouring is the dense rank of the degree.
Every isomorphism `φ : G ≃g H` carries the refined colouring of `G` to that of `H`.
-/

namespace GraphLinear.Refine

open Finset

variable {n : ℕ} {α : Type*}

/-! ### Cells, singletons and discreteness -/

/-- The cell of the colour `a`: the vertices of colour `a`. -/
def cell [DecidableEq α] (c : Fin n → α) (a : α) : Finset (Fin n) := univ.filter (c · = a)

@[simp] theorem mem_cell [DecidableEq α] {c : Fin n → α} {a : α} {v : Fin n} :
    v ∈ cell c a ↔ c v = a := by
  simp [cell]

/-- A vertex is a singleton when no other vertex has its colour. -/
def IsSingleton (c : Fin n → α) (v : Fin n) : Prop := ∀ w, c w = c v → w = v

/-- A colouring is discrete when distinct vertices have distinct colours. -/
def IsDiscrete (c : Fin n → α) : Prop := Function.Injective c

/-- A colouring is discrete iff every vertex is a singleton. -/
theorem isDiscrete_iff_forall_isSingleton {c : Fin n → α} :
    IsDiscrete c ↔ ∀ v, IsSingleton c v :=
  ⟨fun h _ _ hw => h hw, fun h v w hvw => h w v hvw⟩

/-- A colouring is discrete iff every cell has at most one vertex. -/
theorem isDiscrete_iff_card_cell_le_one [DecidableEq α] {c : Fin n → α} :
    IsDiscrete c ↔ ∀ a, #(cell c a) ≤ 1 := by
  refine ⟨fun h a => card_le_one.mpr fun v hv w hw => h ?_, fun h v w hvw => ?_⟩
  · rw [mem_cell] at hv hw
    rw [hv, hw]
  · exact card_le_one.mp (h (c w)) v (mem_cell.mpr hvw) w (mem_cell.mpr rfl)

/-- A colouring is not discrete iff two distinct vertices have the same colour. -/
theorem not_isDiscrete_iff {c : Fin n → α} : ¬ IsDiscrete c ↔ ∃ x y, x ≠ y ∧ c x = c y := by
  simp only [IsDiscrete, Function.Injective, not_forall]
  exact ⟨fun ⟨x, y, h, hxy⟩ => ⟨x, y, hxy, h⟩, fun ⟨x, y, hxy, h⟩ => ⟨x, y, h, hxy⟩⟩

/-! ### Neighbours and degrees -/

open Classical in
/-- The neighbours of `v` in `G`. -/
noncomputable def nbrs (G : Graph n) (v : Fin n) : Finset (Fin n) := univ.filter (G.Adj v)

@[simp] theorem mem_nbrs {G : Graph n} {v u : Fin n} : u ∈ nbrs G v ↔ G.Adj v u := by
  simp [nbrs]

/-- The degree of `v` in `G`. -/
noncomputable def deg (G : Graph n) (v : Fin n) : ℕ := #(nbrs G v)

/-- The degree is the number of elements of the neighbour set. -/
theorem deg_eq_ncard (G : Graph n) (v : Fin n) : deg G v = (G.neighborSet v).ncard := by
  have h : (↑(nbrs G v) : Set (Fin n)) = G.neighborSet v := by
    ext u
    simp
  rw [deg, ← h, Set.ncard_coe_finset]

/-- The degree agrees with Mathlib's degree. -/
theorem deg_eq_degree (G : Graph n) (v : Fin n) [Fintype (G.neighborSet v)] :
    deg G v = G.degree v := by
  rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

variable {G H : Graph n}

/-- An isomorphism carries the neighbours of `v` to the neighbours of its image. -/
theorem nbrs_iso (φ : G ≃g H) (v : Fin n) :
    nbrs H (φ v) = (nbrs G v).map φ.toEquiv.toEmbedding := by
  ext u
  simp only [mem_nbrs, mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor
  · intro h
    refine ⟨φ.symm u, ?_, by simp⟩
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply]
    exact h
  · rintro ⟨w, hw, rfl⟩
    exact φ.map_adj_iff.mpr hw

/-- Isomorphisms preserve degrees. -/
theorem deg_iso (φ : G ≃g H) (v : Fin n) : deg H (φ v) = deg G v := by
  rw [deg, deg, nbrs_iso, card_map]

/-! ### Neighbour colours -/

/-- The multiset of the colours of the neighbours of `v`. -/
noncomputable def nbrColours (G : Graph n) (c : Fin n → α) (v : Fin n) : Multiset α :=
  (nbrs G v).val.map c

/-- The multiplicity of the colour `a` among the neighbours of `v` is the number of neighbours of
colour `a`. -/
theorem count_nbrColours [DecidableEq α] (G : Graph n) (c : Fin n → α) (v : Fin n) (a : α) :
    (nbrColours G c v).count a = #((nbrs G v).filter (c · = a)) := by
  rw [nbrColours, Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun u _ => eq_comm

/-- An isomorphism that preserves the colours preserves the neighbour colours. -/
theorem nbrColours_iso {c : Fin n → α} {c' : Fin n → α} (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v)
    (v : Fin n) : nbrColours H c' (φ v) = nbrColours G c v := by
  rw [nbrColours, nbrColours, nbrs_iso, map_val, Multiset.map_map]
  congr 1
  funext u
  exact hc u

/-- With a constant colouring the neighbour colours are `deg v` copies of the constant. -/
theorem nbrColours_const (G : Graph n) (a : α) (v : Fin n) :
    nbrColours G (fun _ => a) v = Multiset.replicate (deg G v) a := by
  rw [nbrColours, Multiset.map_const', card_val, deg]

/-! ### Signatures and one round of refinement -/

variable [LinearOrder α]

/-- The signature of `v`: its colour, then the sorted list of the colours of its neighbours,
compared lexicographically. -/
noncomputable def signature (G : Graph n) (c : Fin n → α) (v : Fin n) : α ×ₗ List α :=
  toLex (c v, (nbrColours G c v).sort (· ≤ ·))

/-- Two signatures agree iff the colours and the multisets of neighbour colours agree. -/
theorem signature_eq_iff (G : Graph n) (c : Fin n → α) (v w : Fin n) :
    signature G c v = signature G c w ↔ c v = c w ∧ nbrColours G c v = nbrColours G c w := by
  rw [signature, signature, toLex_inj, Prod.mk.injEq]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← Multiset.sort_eq (nbrColours G c v) (· ≤ ·), h, Multiset.sort_eq]

/-- One full round of refinement: the new colour of `v` is the dense rank of its signature. -/
noncomputable def refine (G : Graph n) (c : Fin n → α) : Fin n → ℕ :=
  Rank.denseRank (signature G c)

/-- Refined colours agree iff the old colours and the multisets of neighbour colours agree. -/
theorem refine_eq_iff (G : Graph n) (c : Fin n → α) (v w : Fin n) :
    refine G c v = refine G c w ↔ c v = c w ∧ nbrColours G c v = nbrColours G c w :=
  (Rank.denseRank_eq_iff _ v w).trans (signature_eq_iff G c v w)

/-- Refined colours compare as the signatures. -/
theorem refine_lt_iff (G : Graph n) (c : Fin n → α) (v w : Fin n) :
    refine G c v < refine G c w ↔ signature G c v < signature G c w :=
  Rank.denseRank_lt_iff _ v w

/-- The refined colours are natural numbers below `n`. -/
theorem refine_lt (G : Graph n) (c : Fin n → α) (v : Fin n) : refine G c v < n :=
  (Rank.denseRank_lt_card _ v).trans_eq (Fintype.card_fin n)

/-- Refinement only splits cells: equal new colours have equal old colours. -/
theorem eq_of_refine_eq {c : Fin n → α} {v w : Fin n} (h : refine G c v = refine G c w) :
    c v = c w :=
  ((refine_eq_iff G c v w).mp h).1

/-- Refinement keeps the order of the old cells. -/
theorem refine_lt_refine_of_lt {c : Fin n → α} {v w : Fin n} (h : c v < c w) :
    refine G c v < refine G c w := by
  rw [refine_lt_iff, signature, signature, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- Equal refined colours give the same number of neighbours in every old cell. -/
theorem card_filter_eq_of_refine_eq {c : Fin n → α} {v w : Fin n}
    (h : refine G c v = refine G c w) (a : α) :
    #((nbrs G v).filter (c · = a)) = #((nbrs G w).filter (c · = a)) := by
  rw [← count_nbrColours, ← count_nbrColours, ((refine_eq_iff G c v w).mp h).2]

/-- The refinement of a discrete colouring is discrete. -/
theorem IsDiscrete.refine {c : Fin n → α} (hc : IsDiscrete c) : IsDiscrete (refine G c) :=
  fun _ _ h => hc (eq_of_refine_eq h)

/-! ### Equivariance -/

section Iso

variable {c c' : Fin n → α}

/-- An isomorphism that preserves the colours preserves the signatures. -/
theorem signature_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) (v : Fin n) :
    signature H c' (φ v) = signature G c v := by
  rw [signature, signature, nbrColours_iso φ hc, hc]

/-- Equivariance of refinement: if the isomorphism `φ : G ≃g H` carries the colouring `c` to
`c'`, it carries the refined colouring of `G` to the refined colouring of `H`. -/
theorem refine_iso (φ : G ≃g H) (hc : ∀ v, c' (φ v) = c v) (v : Fin n) :
    refine H c' (φ v) = refine G c v := by
  have h := Rank.denseRank_comp_equiv (signature H c') φ.toEquiv v
  simp only [RelIso.coe_fn_toEquiv] at h
  rw [refine, ← h, refine]
  congr 1
  funext u
  exact signature_iso φ hc u

end Iso

/-! ### Rounds from the constant colouring -/

/-- The colouring after `k` full rounds of refinement from the constant colouring `0`. -/
noncomputable def rounds (G : Graph n) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | k + 1 => refine G (rounds G k)

@[simp] theorem rounds_zero (G : Graph n) : rounds G 0 = fun _ => 0 := rfl

theorem rounds_succ (G : Graph n) (k : ℕ) : rounds G (k + 1) = refine G (rounds G k) := rfl

/-- Every isomorphism carries the colouring after `k` rounds of `G` to that of `H`. -/
theorem rounds_iso (φ : G ≃g H) : ∀ (k : ℕ) (v : Fin n), rounds H k (φ v) = rounds G k v
  | 0, _ => rfl
  | k + 1, v => refine_iso φ (fun u => rounds_iso φ k u) v

/-- After at least one round the colours are natural numbers below `n`. -/
theorem rounds_succ_lt (G : Graph n) (k : ℕ) (v : Fin n) : rounds G (k + 1) v < n :=
  refine_lt G _ v

/-- Each round refines the previous colouring. -/
theorem eq_of_rounds_succ_eq {k : ℕ} {v w : Fin n} (h : rounds G (k + 1) v = rounds G (k + 1) w) :
    rounds G k v = rounds G k w :=
  eq_of_refine_eq h

/-! ### Round one is the degree colouring -/

/-- The sorted list of `k` copies of `a`. -/
theorem sort_replicate (k : ℕ) (a : α) :
    (Multiset.replicate k a).sort (· ≤ ·) = List.replicate k a := by
  rw [List.eq_replicate_iff, Multiset.length_sort, Multiset.card_replicate]
  exact ⟨rfl, fun b hb => Multiset.eq_of_mem_replicate ((Multiset.mem_sort _).mp hb)⟩

/-- Longer constant lists are larger in the lexicographic order. -/
theorem replicate_lt_replicate {k m : ℕ} (a : α) (h : k < m) :
    List.replicate k a < List.replicate m a := by
  induction k generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact List.Lex.nil
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact List.Lex.cons (ih (by omega))

/-- Round one from a constant colouring is the dense rank of the degree. -/
theorem refine_const (G : Graph n) (a : α) :
    refine G (fun _ => a) = Rank.denseRank (deg G) := by
  funext v
  have hsig : signature G (fun _ => a) = fun w => (fun k : ℕ =>
      toLex (a, List.replicate k a)) (deg G w) := by
    funext w
    rw [signature, nbrColours_const, sort_replicate]
  have hmono : StrictMono fun k : ℕ => toLex (a, List.replicate k a) := by
    intro k m hkm
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, replicate_lt_replicate a hkm⟩
  rw [refine, hsig, Rank.denseRank_comp_strictMono _ hmono]

/-- After one round two vertices have the same colour iff they have the same degree. -/
theorem rounds_one_eq_iff (G : Graph n) (v w : Fin n) :
    rounds G 1 v = rounds G 1 w ↔ deg G v = deg G w := by
  rw [rounds_succ, rounds_zero, refine_const, Rank.denseRank_eq_iff]

/-- After one round colours compare as the degrees. -/
theorem rounds_one_lt_iff (G : Graph n) (v w : Fin n) :
    rounds G 1 v < rounds G 1 w ↔ deg G v < deg G w := by
  rw [rounds_succ, rounds_zero, refine_const, Rank.denseRank_lt_iff]

end GraphLinear.Refine
