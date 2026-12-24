import GraphLinear.Forest.Ancestors
import GraphLinear.Forest.Rooting
import GraphLinear.KernelMachine.SeedForest

/-!
# The codes and the size of the forest of the unfoldings

The forest of the unfoldings (`SeedForest.Model.full`) as a rooted forest on `N` nodes, from the
tables of its parents and marks (`KernelMachine.forestOf`; the cells after the nodes hold the
empty node, which is a root). It is acyclic, its roots of the list `xs` lie at depth `0`, and
the code (`records lem::forest`) of the subtree at a node is the code `codeT` of the unfolding
of the remaining depth below its walk (`Model.code_eq`); at the root of a vertex `x` this is
`codeT r x 0`. With at most `Δ` arcs at every vertex the forest has at most
`|xs| (1 + Δ) ^ r` nodes, and `(1 + Δ)` times as many still fit into `|xs| (1 + Δ) ^ (r + 1)`
(`Model.length_full_mul_le`).
-/

namespace GraphLinear.KernelMachine.SeedForest

open Finset

namespace Model

variable (M : Model)

/-- The code of the unfolding of depth `k` at the vertex `v` that does not take the arc
`e - 1` first, in the format of `Forest.node`. -/
def codeT : ℕ → ℕ → ℕ → List ℕ
  | 0, v, _ => Forest.node (M.mark v) 0
  | k + 1, v, e => Forest.node (M.mark v)
      ((((M.out v).filter fun j => j + 1 ≠ e).map fun j => codeT k (M.hd j) (M.op j + 1) :
        List (List ℕ)) : Multiset (List ℕ))

/-- The forest of the tables of the parents and marks of the nodes, on `N` cells. -/
def forest (xs : List ℕ) (N : ℕ) : Forest.RForest N :=
  forestOf N (fun i => ((M.full xs).getD i z).par) (fun i => ((M.full xs).getD i z).mark)

/-! ### The size -/

theorem length_flatMap_le {α : Type*} {f : ℕ → List α} {Δ : ℕ} (hf : ∀ q, (f q).length ≤ Δ) :
    ∀ l : List ℕ, (l.flatMap f).length ≤ l.length * Δ
  | [] => by simp
  | q :: l => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := length_flatMap_le hf l
    have := hf q
    omega

theorem lvl_size {Δ : ℕ} (hΔ : ∀ v, (M.out v).length ≤ Δ) (xs : List ℕ) : ∀ k,
    (M.lvl xs k).1.length - (M.lvl xs k).2 ≤ xs.length * Δ ^ k ∧
      (M.lvl xs k).1.length * (1 + Δ) ≤ xs.length * (1 + Δ) ^ (k + 1)
  | 0 => by simp [lvl]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := lvl_size hΔ xs k
    have hle := (M.lvlInv xs k).le
    set L := (M.lvl xs k).1
    set s := (M.lvl xs k).2
    set B := (List.range' s (L.length - s)).flatMap fun q => M.kids q (L.getD q z) with hB
    have hlvl : M.lvl xs (k + 1) = (L ++ B, L.length) := rfl
    have hBl : B.length ≤ xs.length * Δ ^ (k + 1) := by
      have := length_flatMap_le (f := fun q => M.kids q (L.getD q z))
        (fun q => M.length_kids_le hΔ q _) (List.range' s (L.length - s))
      rw [List.length_range'] at this
      calc B.length ≤ (L.length - s) * Δ := this
        _ ≤ xs.length * Δ ^ k * Δ := Nat.mul_le_mul_right _ h1
        _ = xs.length * Δ ^ (k + 1) := by rw [pow_succ, mul_assoc]
    rw [hlvl]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    have hp : Δ ^ (k + 1) * (1 + Δ) ≤ Δ * (1 + Δ) ^ (k + 1) :=
      calc Δ ^ (k + 1) * (1 + Δ) = Δ * (Δ ^ k * (1 + Δ)) := by ring
        _ ≤ Δ * ((1 + Δ) ^ k * (1 + Δ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
        _ = Δ * (1 + Δ) ^ (k + 1) := by ring
    calc (L ++ B).length * (1 + Δ) = L.length * (1 + Δ) + B.length * (1 + Δ) := by
          rw [List.length_append, Nat.add_mul]
      _ ≤ xs.length * (1 + Δ) ^ (k + 1) + xs.length * Δ ^ (k + 1) * (1 + Δ) :=
          Nat.add_le_add h2 (Nat.mul_le_mul_right _ hBl)
      _ ≤ xs.length * (1 + Δ) ^ (k + 1) + xs.length * (Δ * (1 + Δ) ^ (k + 1)) := by
          rw [mul_assoc]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _
      _ = xs.length * (1 + Δ) ^ (k + 1 + 1) := by ring

/-- **The size of the forest**: with at most `Δ` arcs at every vertex, `(1 + Δ)` times the
number of nodes is at most `|xs| (1 + Δ) ^ (r + 1)`. -/
theorem length_full_mul_le {Δ : ℕ} (hΔ : ∀ v, (M.out v).length ≤ Δ) (xs : List ℕ) :
    (M.full xs).length * (1 + Δ) ≤ xs.length * (1 + Δ) ^ (M.r + 1) :=
  (M.lvl_size hΔ xs M.r).2

/-! ### The forest of the tables -/

variable {M} {xs : List ℕ} {N : ℕ}

theorem par_lt {i : ℕ} (h : 0 < ((M.full xs).getD i z).par) : i < (M.full xs).length := by
  by_contra hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp [z] at h

theorem forest_parent_eq_some {c q : Fin N} :
    (M.forest xs N).parent c = some q ↔ ((M.full xs).getD c z).par = q.val + 1 := by
  simp only [forest, forestOf]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff]
    intro e
    exact h ⟨by omega, by omega⟩

/-- The forest of the tables is acyclic: the parent of a node comes before it. -/
theorem forest_acyclic : (M.forest xs N).Acyclic := by
  refine Forest.RForest.acyclic_of_lt (fun v => v.val) (fun v => v.2) fun v w h => ?_
  rw [forest_parent_eq_some] at h
  have hv := par_lt (M := M) (xs := xs) (i := v) (by omega)
  have := M.par_le xs hv
  omega

/-- The roots of the list `xs` lie at depth `0`. -/
theorem forest_depth_root {i : Fin N} (hi : i.val < xs.length) :
    (M.forest xs N).depth i = 0 := by
  refine Forest.RForest.depth_eq_of_anc forest_acyclic (Forest.RForest.anc_zero _ _) ?_
  cases e : (M.forest xs N).parent i with
  | none => rfl
  | some q =>
    rw [forest_parent_eq_some, M.getD_full_root xs hi] at e
    simp [root] at e

theorem ofFn_getD (hN : (M.full xs).length ≤ N) :
    List.ofFn (fun c : Fin N => (M.full xs).getD c z) =
      M.full xs ++ List.replicate (N - (M.full xs).length) z := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases hi : i < (M.full xs).length
  · rw [List.getElem_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate,
      List.getElem?_eq_none (by omega), Option.getD_none]

/-- The codes of the children of a node, read from the forest list. -/
theorem children_val_map (hN : (M.full xs).length ≤ N) (q : Fin N) (g : Nd → List ℕ) :
    ((M.forest xs N).children q).val.map (fun c : Fin N => g ((M.full xs).getD c z)) =
      (((M.full xs).filter (fun u => u.par = q.val + 1)).map g : List (List ℕ)) := by
  have hc : (M.forest xs N).children q =
      univ.filter (fun c : Fin N => ((M.full xs).getD c z).par = q.val + 1) := by
    ext c
    simp only [Forest.RForest.mem_children, mem_filter, mem_univ, true_and]
    exact forest_parent_eq_some
  rw [hc, Finset.filter_val]
  have e : (univ.val.map fun c : Fin N => (M.full xs).getD c z).filter
      (fun u => u.par = q.val + 1) = Multiset.map (fun c : Fin N => (M.full xs).getD c z)
        (univ.val.filter fun c : Fin N => ((M.full xs).getD c z).par = q.val + 1) :=
    Multiset.filter_map _ _ _
  have e2 : (univ.val.filter fun c : Fin N => ((M.full xs).getD c z).par = q.val + 1).map
      (fun c : Fin N => g ((M.full xs).getD c z)) =
      ((univ.val.filter fun c : Fin N => ((M.full xs).getD c z).par = q.val + 1).map
        (fun c : Fin N => (M.full xs).getD c z)).map g := by
    rw [Multiset.map_map]
    rfl
  rw [e2, ← e, Fin.univ_val_map, ofFn_getD hN, Multiset.filter_coe, Multiset.map_coe,
    List.filter_append]
  have : (List.replicate (N - (M.full xs).length) z).filter (fun u => u.par = q.val + 1) = [] :=
    List.filter_eq_nil_iff.2 fun u hu => by
      rw [List.eq_of_mem_replicate hu]
      simp [z]
  rw [this, List.append_nil]

/-- **The code of the subtree at a node** is the code of the unfolding of the remaining depth
below its walk. -/
theorem code_eq (hN : (M.full xs).length ≤ N) : ∀ k (q : Fin N), q.val < (M.full xs).length →
    M.r - ((M.full xs).getD q z).dep = k →
      (M.forest xs N).code q =
        M.codeT k ((M.full xs).getD q z).vx ((M.full xs).getD q z).ex := by
  have hF := forest_acyclic (M := M) (xs := xs) (N := N)
  have hmem : ∀ (q : Fin N) (c : Fin N), q.val < (M.full xs).length →
      c ∈ (M.forest xs N).children q → c.val < (M.full xs).length ∧
        (M.full xs).getD c z ∈ M.kids q ((M.full xs).getD q z) := by
    intro q c hq hc
    rw [Forest.RForest.mem_children, forest_parent_eq_some] at hc
    have hcl : c.val < (M.full xs).length := par_lt (by omega)
    refine ⟨hcl, ?_⟩
    rw [← M.filter_full xs hq, List.mem_filter]
    exact ⟨M.getD_mem_full xs hcl, by simpa using hc⟩
  intro k
  induction k with
  | zero =>
    intro q hq hk
    have hu := M.mem_full xs (M.getD_mem_full xs hq)
    have hkids : M.kids q ((M.full xs).getD q z) = [] := M.kids_of_le (by omega)
    have hch : (M.forest xs N).children q = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      have := (hmem q c hq hc).2
      rw [hkids] at this
      simp at this
    rw [Forest.RForest.code_eq_node hF, hch, codeT, Finset.empty_val, Multiset.map_zero]
    change Forest.node ((M.full xs).getD q z).mark 0 = _
    rw [hu.2]
  | succ k ih =>
    intro q hq hk
    have hu := M.mem_full xs (M.getD_mem_full xs hq)
    have hdep : ((M.full xs).getD q z).dep < M.r := by omega
    have hmap : ((M.forest xs N).children q).val.map (M.forest xs N).code =
        (((M.full xs).filter (fun u => u.par = q.val + 1)).map
          (fun v : Nd => M.codeT k v.vx v.ex) : List (List ℕ)) := by
      refine (Multiset.map_congr rfl fun c hc => ?_).trans
        (children_val_map hN q fun v : Nd => M.codeT k v.vx v.ex)
      obtain ⟨hcl, hck⟩ := hmem q c hq (by simpa using hc)
      have := (M.mem_kids hck).2.1
      exact ih c hcl (by omega)
    rw [Forest.RForest.code_eq_node hF, hmap, M.filter_full xs hq, codeT]
    change Forest.node ((M.full xs).getD q z).mark _ = _
    rw [hu.2]
    congr 1
    simp only [kids, hdep, ↓reduceIte, List.map_map]
    rfl

/-- The code of the subtree at the root of the vertex `xs[i]` is `codeT r xs[i] 0`. -/
theorem code_root (hN : (M.full xs).length ≤ N) {i : Fin N} (hi : i.val < xs.length) :
    (M.forest xs N).code i = M.codeT M.r xs[i] 0 := by
  have hl : i.val < (M.full xs).length := by
    rw [M.full_eq xs, List.length_append, List.length_map]
    omega
  rw [code_eq hN _ i hl rfl, M.getD_full_root xs hi]
  simp [root]

end Model

end GraphLinear.KernelMachine.SeedForest
