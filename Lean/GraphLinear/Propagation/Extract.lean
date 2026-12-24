import GraphLinear.Propagation.Active
import GraphLinear.Propagation.High

/-!
# Vertex-disjoint pairs inside the cells of the active sets

propagation lem::high and lem::half, the deterministic extractions of pairs. The cells of
`S_{i+1}` are the classes of the colouring of state `i + 1` on `S_{i+1}`; each has at least two
vertices (`two_le_card_filter_nonsingletonsIn`). For a vertex set `B`, inside each cell the
points of `B` are paired consecutively in index order (the last one of an odd count greater than
one is dropped), and a single point of `B` in a cell is paired with another vertex of the cell;
the cells are taken in increasing order of colour. With `a = |B ∩ S_{i+1}|` this gives between
`a / 3` and `a` vertex-disjoint pairs of vertices of the same colour with first ends in `B`
(`half_pairs`). For `B` the whole vertex set these are at least `|S_{i+1}| / 3` pairs inside
`S_i` whose rows agree outside `S_i` (`high_extract`).
-/

namespace GraphLinear.Propagation

open Finset GraphLinear.Refine
open scoped Classical

/-! ### Pairs inside one cell -/

/-- Inside a set `C` that is empty or has at least two vertices, there are between `m / 3` and
`m` vertex-disjoint pairs of vertices of `C` whose first ends lie in `B`, where `m = |B ∩ C|`:
consecutive points of `B ∩ C` if `m ≥ 2`, the point of `B ∩ C` with another vertex of `C` if
`m = 1`, no pair if `m = 0`. -/
theorem exists_pairs_cell {n : ℕ} (B C : Finset (Fin n)) (hC : C.Nonempty → 2 ≤ #C) :
    ∃ prs : List (Fin n × Fin n), IsPairing prs ∧ (∀ xy ∈ prs, xy.1 ∈ B ∩ C ∧ xy.2 ∈ C) ∧
      #(B ∩ C) ≤ 3 * prs.length ∧ prs.length ≤ #(B ∩ C) := by
  rcases Nat.lt_or_ge (#(B ∩ C)) 2 with hm | hm
  · rcases Nat.lt_or_ge (#(B ∩ C)) 1 with h0 | h1
    · exact ⟨[], by simp [IsPairing], by simp, by omega, by simp⟩
    · have hm1 : #(B ∩ C) = 1 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.1 hm1
      have hxB : x ∈ B ∩ C := hx ▸ mem_singleton_self x
      have hxC : x ∈ C := (mem_inter.1 hxB).2
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := C) (by have := hC ⟨x, hxC⟩; omega) x
      refine ⟨[(x, y)], ?_, ?_, ?_, ?_⟩
      · simp [IsPairing, Ne.symm hyx]
      · intro xy hxy
        rw [List.mem_singleton] at hxy
        subst hxy
        exact ⟨hxB, hy⟩
      · rw [hm1, List.length_singleton]
        omega
      · rw [hm1, List.length_singleton]
  · refine ⟨consecPairs (B ∩ C).sort, ?_, ?_, ?_, ?_⟩
    · exact (sort_nodup _ _).sublist (consecPairs_flatMap_sublist _)
    · intro xy hxy
      obtain ⟨h1, h2⟩ := mem_of_mem_consecPairs hxy
      rw [mem_sort] at h1 h2
      exact ⟨h1, (mem_inter.1 h2).2⟩
    · rw [length_consecPairs, length_sort]
      omega
    · rw [length_consecPairs, length_sort]
      omega

/-! ### Pairs inside all cells -/

/-- Pairs listed colour by colour over distinct colours, each list a pairing of vertices of its
colour, concatenate to a pairing. -/
theorem isPairing_flatMap {n : ℕ} {col : Fin n → ℕ} {ks : List ℕ} (hks : ks.Nodup)
    {g : ℕ → List (Fin n × Fin n)} (hg : ∀ k ∈ ks, IsPairing (g k))
    (hcol : ∀ k ∈ ks, ∀ xy ∈ g k, col xy.1 = k ∧ col xy.2 = k) :
    IsPairing (ks.flatMap g) := by
  unfold IsPairing
  rw [List.flatMap_assoc, List.nodup_flatMap]
  refine ⟨hg, List.Pairwise.imp_of_mem (fun {k k'} hk hk' hne => ?_) hks⟩
  have hv : ∀ {k}, k ∈ ks → ∀ {v}, v ∈ (g k).flatMap (fun xy => [xy.1, xy.2]) → col v = k := by
    intro k hk v hv
    obtain ⟨xy, hxy, hvxy⟩ := List.mem_flatMap.1 hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvxy
    rcases hvxy with rfl | rfl
    · exact (hcol k hk xy hxy).1
    · exact (hcol k hk xy hxy).2
  intro v h h'
  exact hne ((hv hk h).symm.trans (hv hk' h'))

/-- Inside the cells of a colouring `col` on a set `S` whose cells have at least two vertices,
there are between `a / 3` and `a` vertex-disjoint pairs of vertices of the same colour with first
ends in `B ∩ S` and second ends in `S`, where `a = |B ∩ S|`. The pairs of the cells are listed
in increasing order of colour. -/
theorem exists_pairs_cells {n : ℕ} (B S : Finset (Fin n)) (col : Fin n → ℕ)
    (hS : ∀ v ∈ S, 2 ≤ #(S.filter fun w => col w = col v)) :
    ∃ prs : List (Fin n × Fin n), IsPairing prs ∧
      (∀ xy ∈ prs, xy.1 ∈ B ∩ S ∧ xy.2 ∈ S ∧ col xy.1 = col xy.2) ∧
      #(B ∩ S) ≤ 3 * prs.length ∧ prs.length ≤ #(B ∩ S) := by
  have hcell : ∀ k, ∃ prs : List (Fin n × Fin n), IsPairing prs ∧
      (∀ xy ∈ prs, xy.1 ∈ B ∩ S.filter (fun w => col w = k) ∧
        xy.2 ∈ S.filter (fun w => col w = k)) ∧
      #(B ∩ S.filter (fun w => col w = k)) ≤ 3 * prs.length ∧
      prs.length ≤ #(B ∩ S.filter (fun w => col w = k)) := by
    intro k
    refine exists_pairs_cell B _ fun ⟨v, hv⟩ => ?_
    obtain ⟨hvS, rfl⟩ := mem_filter.1 hv
    exact hS v hvS
  choose g hg using hcell
  set ks := (S.image col).sort (· ≤ ·) with hks_def
  have hks : ks.Nodup := sort_nodup _ _
  have hsum : ∀ f : ℕ → ℕ, (ks.map f).sum = ∑ k ∈ S.image col, f k := by
    intro f
    rw [← List.sum_toFinset f hks, hks_def, sort_toFinset]
  have hcard : #(B ∩ S) = ∑ k ∈ S.image col, #(B ∩ S.filter fun w => col w = k) := by
    rw [card_eq_sum_card_fiberwise (f := col) (t := S.image col)
      fun x hx => mem_image_of_mem col (mem_inter.1 hx).2]
    refine sum_congr rfl fun k _ => ?_
    rw [inter_filter]
  have hlen : (ks.flatMap g).length = ∑ k ∈ S.image col, (g k).length := by
    rw [List.length_flatMap, hsum]
  refine ⟨ks.flatMap g, isPairing_flatMap (col := col) hks (fun k _ => (hg k).1)
    fun k _ xy hxy => ?_, ?_, ?_, ?_⟩
  · have h := (hg k).2.1 xy hxy
    exact ⟨(mem_filter.1 (mem_inter.1 h.1).2).2, (mem_filter.1 h.2).2⟩
  · intro xy hxy
    obtain ⟨k, -, hxy⟩ := List.mem_flatMap.1 hxy
    obtain ⟨h1, h2⟩ := (hg k).2.1 xy hxy
    rw [mem_inter, mem_filter] at h1
    rw [mem_filter] at h2
    exact ⟨mem_inter.2 ⟨h1.1, h1.2.1⟩, h2.1, h1.2.2.trans h2.2.symm⟩
  · rw [hcard, hlen, mul_sum]
    exact sum_le_sum fun k _ => (hg k).2.2.1
  · rw [hcard, hlen]
    exact sum_le_sum fun k _ => (hg k).2.2.2

/-! ### The cells of the active sets -/

/-- In `nonsingletonsIn S c`, the cell of one of its vertices is its whole cell in `S`. -/
theorem filter_nonsingletonsIn {n : ℕ} {S : Finset (Fin n)} {c : Fin n → ℕ} {v : Fin n}
    (hv : v ∈ nonsingletonsIn S c) :
    (nonsingletonsIn S c).filter (fun w => c w = c v) = S.filter fun w => c w = c v := by
  ext w
  simp only [nonsingletonsIn, mem_filter]
  constructor
  · rintro ⟨⟨hw, -⟩, h⟩
    exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    refine ⟨⟨hw, ?_⟩, h⟩
    rw [h]
    exact (mem_filter.1 hv).2

/-- Every cell of `nonsingletonsIn S c` has at least two vertices. -/
theorem two_le_card_filter_nonsingletonsIn {n : ℕ} {S : Finset (Fin n)} {c : Fin n → ℕ}
    {v : Fin n} (hv : v ∈ nonsingletonsIn S c) :
    2 ≤ #((nonsingletonsIn S c).filter fun w => c w = c v) := by
  rw [filter_nonsingletonsIn hv]
  exact (mem_filter.1 hv).2

/-! ### The extractions -/

/-- propagation lem::half, step 1. For any vertex set `B`, with `a = |B ∩ S_{i+1}|`, there are
between `a / 3` and `a` vertex-disjoint pairs `(x, y)` with `x ∈ B ∩ S_{i+1}`, `y ∈ S_{i+1}` and
`x, y` of the same colour in state `i + 1` (here `S_{i+1} = Sset G c (i + 2)`). -/
theorem half_pairs {n : ℕ} {G : Graph n} {c : Fin n → ℕ} (B : Finset (Fin n)) (i : ℕ) :
    ∃ prs : List (Fin n × Fin n), IsPairing prs ∧
      (∀ xy ∈ prs, xy.1 ∈ B ∩ Sset G c (i + 2) ∧ xy.2 ∈ Sset G c (i + 2) ∧
        colAt G c (i + 1) xy.1 = colAt G c (i + 1) xy.2) ∧
      #(B ∩ Sset G c (i + 2)) ≤ 3 * prs.length ∧ prs.length ≤ #(B ∩ Sset G c (i + 2)) := by
  have hS : Sset G c (i + 2) = nonsingletonsIn (Sset G c (i + 1)) (colAt G c (i + 1)) :=
    Sset_succ G c (i + 1)
  refine exists_pairs_cells B _ _ fun v hv => ?_
  rw [hS] at hv ⊢
  exact two_le_card_filter_nonsingletonsIn hv

/-- propagation lem::high, step 1. On successful selection, if `a = |S_{i+1}|` and `|S_i| < 2a`,
there are at least `a / 3` vertex-disjoint pairs inside `I = S_i`, whose rows agree outside `I`,
and `10¹⁰ |I| ≤ n` (here `S_i = Sset G c (i + 1)`). -/
theorem high_extract {n : ℕ} {G : Graph n} {c : Fin n → ℕ} (hc : selection G = some c) {i : ℕ}
    (hlt : #(Sset G c (i + 1)) < 2 * #(Sset G c (i + 2))) :
    ∃ prs, HighRecord n (#(Sset G c (i + 2))) (Sset G c (i + 1)) prs ∧
      AgreeOutside G (Sset G c (i + 1)) prs := by
  obtain ⟨prs, hprs, hmem, h3, -⟩ := half_pairs (G := G) (c := c) univ i
  rw [univ_inter] at h3
  have hsub : Sset G c (i + 2) ⊆ Sset G c (i + 1) := Sset_succ_subset G c (i + 1)
  refine ⟨prs, ⟨hlt, card_Sset_le hc (by omega), hprs, fun xy hxy => ?_, h3⟩,
    fun xy hxy w hw => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hmem xy hxy
    exact ⟨hsub (mem_inter.1 h1).2, hsub h2⟩
  · obtain ⟨h1, h2, h3⟩ := hmem xy hxy
    exact rows_agree_step G c i (mem_inter.1 h1).2 h2 h3 w hw

end GraphLinear.Propagation
