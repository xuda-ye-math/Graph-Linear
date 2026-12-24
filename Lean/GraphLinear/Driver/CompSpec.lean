import GraphLinear.Routines.LocalGadget
import GraphLinear.Structured.Parse.Basic

/-!
# The edge list of the complement

The driver of the combined algorithm works with the complement of a graph that has more edges
than nonedges. On the machine the complement is produced from an adjacency matrix:
`adjMat n es` is the matrix of the edges `es` on `[n]`, stored row by row, and
`scanPairs n mat N` lists the pairs `u < v` whose cell is empty among the first `N` cells, in
the order of the cells. For an edge list of `G`, the scan of the whole matrix is an edge list of
the complement of `G` (`exists_isEdgeList_compl`).
-/

namespace GraphLinear.Driver

open Input Structured Structured.Incidence Routines.Local

/-- The adjacency matrix of the edges `es` on `[n]`, row by row: the cell `u n + v` holds `1`
when `(u, v)` or `(v, u)` is in `es`, and `0` otherwise. -/
def adjMat (n : ℕ) (es : List (ℕ × ℕ)) (q : ℕ) : ℕ :=
  if ∃ e ∈ es, q = e.1 * n + e.2 ∨ q = e.2 * n + e.1 then 1 else 0

theorem adjMat_nil (n q : ℕ) : adjMat n [] q = 0 := by simp [adjMat]

/-- One more edge sets two cells of the matrix. -/
theorem adjMat_concat (n : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    adjMat n (es ++ [e]) =
      Function.update (Function.update (adjMat n es) (e.1 * n + e.2) 1) (e.2 * n + e.1) 1 := by
  funext q
  simp only [adjMat, Function.update_apply]
  by_cases h2 : q = e.2 * n + e.1
  · rw [ite_eq_left h2, ite_eq_left]
    exact ⟨e, by simp, Or.inr h2⟩
  · rw [ite_eq_right h2]
    by_cases h1 : q = e.1 * n + e.2
    · rw [ite_eq_left h1, ite_eq_left]
      exact ⟨e, by simp, Or.inl h1⟩
    · rw [ite_eq_right h1]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨e', he', h⟩
        rcases List.mem_append.1 he' with he' | he'
        · exact ⟨e', he', h⟩
        · rw [List.mem_singleton.1 he'] at h
          exact absurd h (by tauto)
      · rintro ⟨e', he', h⟩
        exact ⟨e', List.mem_append_left _ he', h⟩

/-- The pairs `u < v` whose cell `u n + v` of the matrix `mat` is empty, among the first `N`
cells, in the order of the cells. -/
def scanPairs (n : ℕ) (mat : ℕ → ℕ) (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).filter fun q => q / n < q % n ∧ mat q = 0).map fun q => (q / n, q % n)

theorem scanPairs_zero (n : ℕ) (mat : ℕ → ℕ) : scanPairs n mat 0 = [] := rfl

/-- The scan of one more cell. -/
theorem scanPairs_succ (n : ℕ) (mat : ℕ → ℕ) (N : ℕ) :
    scanPairs n mat (N + 1) =
      scanPairs n mat N ++ if N / n < N % n ∧ mat N = 0 then [(N / n, N % n)] else [] := by
  unfold scanPairs
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : N / n < N % n ∧ mat N = 0
  · simp [h]
  · simp [h]

/-- The digits of a number in base `n` determine it. -/
theorem mul_add_inj {n a b c d : ℕ} (hb : b < n) (hd : d < n) :
    a * n + b = c * n + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hac : a = c := by
      rcases lt_trichotomy a c with hlt | heq | hgt
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        omega
      · exact heq
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        omega
    subst hac
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The pairs of the scan of the whole matrix. -/
theorem mem_scanPairs {n : ℕ} {mat : ℕ → ℕ} {a b : ℕ} :
    (a, b) ∈ scanPairs n mat (n * n) ↔ a < b ∧ b < n ∧ mat (a * n + b) = 0 := by
  simp only [scanPairs, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq, hlt, hm⟩, rfl, rfl⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hq
      · exact h
    refine ⟨hlt, Nat.mod_lt _ hn, ?_⟩
    rwa [Nat.div_add_mod' q n]
  · rintro ⟨hab, hb, hm⟩
    have hn : 0 < n := by omega
    have h1 : (a * n + b) / n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    have h2 : (a * n + b) % n = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    refine ⟨a * n + b, ⟨?_, by rw [h1, h2]; exact hab, hm⟩, h1, h2⟩
    have := Nat.mul_le_mul_right n (show a + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this
    omega

/-- The scan lists every pair at most once. -/
theorem nodup_scanPairs (n : ℕ) (mat : ℕ → ℕ) (N : ℕ) : (scanPairs n mat N).Nodup := by
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ List.nodup_range)
  intro q _ q' _ h
  rw [Prod.mk.injEq] at h
  rw [← Nat.div_add_mod' q n, ← Nat.div_add_mod' q' n, h.1, h.2]

/-- Adjacency in terms of the pairs of an edge list. -/
theorem adj_iff_mem_vals {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) (a b : Fin n) :
    G.Adj a b ↔ ((a : ℕ), (b : ℕ)) ∈ vals es ∨ ((b : ℕ), (a : ℕ)) ∈ vals es := by
  rw [← SimpleGraph.mem_edgeSet, ← hes.2]
  simp only [List.mem_map, vals, Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, d⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨(c, d), h, rfl, rfl⟩
    · exact Or.inr ⟨(c, d), h, rfl, rfl⟩
  · rintro (⟨⟨c, d⟩, h, h1, h2⟩ | ⟨⟨c, d⟩, h, h1, h2⟩)
    · exact ⟨(c, d), h, Or.inl ⟨Fin.ext h1, Fin.ext h2⟩⟩
    · exact ⟨(c, d), h, Or.inr ⟨Fin.ext h1, Fin.ext h2⟩⟩

/-- The cell of two vertices in the matrix of an edge list is empty exactly when they are not
adjacent. -/
theorem adjMat_eq_zero_iff {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) (a b : Fin n) :
    adjMat n (vals es) ((a : ℕ) * n + b) = 0 ↔ ¬ G.Adj a b := by
  rw [adj_iff_mem_vals hes, adjMat]
  have key : (∃ e ∈ vals es, (a : ℕ) * n + b = e.1 * n + e.2 ∨ (a : ℕ) * n + b = e.2 * n + e.1) ↔
      ((a : ℕ), (b : ℕ)) ∈ vals es ∨ ((b : ℕ), (a : ℕ)) ∈ vals es := by
    constructor
    · rintro ⟨e, he, h | h⟩
      · obtain ⟨h1, h2⟩ := (mul_add_inj b.2 (Parse.vals_lt es e he).2).1 h
        exact Or.inl (by rw [h1, h2]; exact he)
      · obtain ⟨h1, h2⟩ := (mul_add_inj b.2 (Parse.vals_lt es e he).1).1 h
        exact Or.inr (by rw [h1, h2]; exact he)
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  rw [if_congr key rfl rfl]
  by_cases h : ((a : ℕ), (b : ℕ)) ∈ vals es ∨ ((b : ℕ), (a : ℕ)) ∈ vals es <;> simp [h]

/-- **The edge list of the complement.** The scan of the adjacency matrix of an edge list of
`G` is an edge list of the complement of `G`. -/
theorem exists_isEdgeList_compl {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) :
    ∃ es' : List (Fin n × Fin n), IsEdgeList Gᶜ es' ∧
      vals es' = scanPairs n (adjMat n (vals es)) (n * n) := by
  have hlt : ∀ e ∈ scanPairs n (adjMat n (vals es)) (n * n), e.1 < n ∧ e.2 < n := by
    rintro ⟨a, b⟩ he
    obtain ⟨h1, h2, -⟩ := mem_scanPairs.1 he
    exact ⟨h1.trans h2, h2⟩
  refine ⟨finPairs _ hlt, isEdgeList_of_vals ?_ ?_ ?_, vals_finPairs _ _⟩
  · rw [vals_finPairs]
    exact nodup_scanPairs _ _ _
  · rw [vals_finPairs]
    rintro ⟨a, b⟩ he
    exact (mem_scanPairs.1 he).1
  · intro a b
    rw [vals_finPairs, mem_scanPairs, mem_scanPairs, SimpleGraph.compl_adj,
      adjMat_eq_zero_iff hes, adjMat_eq_zero_iff hes, G.adj_comm b a]
    have ha := a.2
    have hb := b.2
    constructor
    · rintro ⟨hne, hadj⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (a : ℕ) ≠ b) with h | h
      · exact Or.inl ⟨h, hb, hadj⟩
      · exact Or.inr ⟨h, ha, hadj⟩
    · rintro (⟨h, -, hadj⟩ | ⟨h, -, hadj⟩)
      · exact ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, hadj⟩
      · exact ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, hadj⟩

end GraphLinear.Driver
