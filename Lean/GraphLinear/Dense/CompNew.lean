import GraphLinear.Dense.CompBfs
import GraphLinear.Dense.CompSearchSpec

/-!
# A new component of the search

`comp_of_bfs`: when the breadth-first search started at a remaining vertex `s` that was not
reached yet ends, the vertices appended after the earlier components form the component of `s`,
and the components found so far grow by it (`Found.add`). `toFin` reads a list of numbers below
`n` as a list of vertices.
-/

namespace GraphLinear.Dense.Comp

open Finset Input Structured Routines
open scoped Classical

variable {n : ℕ} {X : Graph n} {I : Residual.Input n}

/-- A list of numbers below `n` as a list of vertices. -/
def toFin (n : ℕ) (L : List ℕ) : List (Fin n) :=
  L.filterMap fun u => if hu : u < n then some ⟨u, hu⟩ else none

theorem map_val_toFin {L : List ℕ} (hL : ∀ u ∈ L, u < n) : (toFin n L).map Fin.val = L :=
  Incidence.map_val_filterMap hL

theorem mem_toFin {L : List ℕ} {y : Fin n} : y ∈ toFin n L ↔ y.val ∈ L := by
  simp only [toFin, List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, e⟩
    split_ifs at e with h
    · cases e; exact hu
  · intro h
    exact ⟨y.val, h, by simp [y.2]⟩

/-- The vertices reachable from `s` in the remaining graph, as numbers. -/
def ReachN (X : Graph n) (I : Residual.Input n) (s : Fin n) (z : ℕ) : Prop :=
  ∃ hz : z < n, (Residual.restGraph X I).Reachable s ⟨z, hz⟩

/-- Reachability passes to the marked entries of the rows. -/
theorem reachN_step {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {s : Fin n}
    (hs : s ∈ Residual.rest I) {y : ℕ} (hy : ReachN X I s y) {z : ℕ} (hz : z ∈ rowsN es y)
    (hm : markFn I z ≠ 0) : ReachN X I s z := by
  obtain ⟨hy', hr⟩ := hy
  have hyr : (⟨y, hy'⟩ : Fin n) ∈ Residual.rest I := Residual.mem_rest_of_reachable hs hr
  obtain ⟨hz', hadj⟩ := (mem_row_mark_iff hes hyr z).1 ⟨hz, hm⟩
  exact ⟨hz', hr.trans hadj.reachable⟩

/-- **The component found by the search.** -/
theorem comp_of_bfs {es : List (Fin n × Fin n)} (hes : IsEdgeList X es) {x : ℕ}
    {Ts : List (List (Fin n))} (hF : Found X I x Ts) (hx : x < n)
    (hs : (⟨x, hx⟩ : Fin n) ∈ Residual.rest I) (hsF : (⟨x, hx⟩ : Fin n) ∉ Ts.flatten)
    {Q : List ℕ} (hpre : Ts.flatten.map Fin.val ++ [x] <+: Q) (hnd : Q.Nodup)
    (hlt : ∀ z ∈ Q, z < n)
    (hP : ∀ z ∈ Q.drop (Ts.flatten.map Fin.val).length, ReachN X I ⟨x, hx⟩ z)
    (hcl : ∀ k, (Ts.flatten.map Fin.val).length ≤ k → (hk : k < Q.length) →
      ∀ z ∈ rowsN es Q[k], markFn I z ≠ 0 → z ∈ Q) :
    (Ts ++ [toFin n (Q.drop (Ts.flatten.map Fin.val).length)]).flatten.map Fin.val = Q ∧
      Found X I (x + 1) (Ts ++ [toFin n (Q.drop (Ts.flatten.map Fin.val).length)]) := by
  set F := Ts.flatten.map Fin.val with hFdef
  set cur := toFin n (Q.drop F.length) with hcur
  have hFQ : F <+: Q := (List.prefix_append F [x]).trans hpre
  have hQeq : Q = F ++ Q.drop F.length := by
    obtain ⟨t, rfl⟩ := hFQ
    simp
  have hdlt : ∀ u ∈ Q.drop F.length, u < n := fun u hu => hlt u (List.mem_of_mem_drop hu)
  have hcurv : cur.map Fin.val = Q.drop F.length := map_val_toFin hdlt
  have hflat : (Ts ++ [cur]).flatten.map Fin.val = Q := by
    rw [List.flatten_append, List.flatten_singleton, List.map_append, hcurv, ← hFdef, ← hQeq]
  refine ⟨hflat, hF.add hx hs ?_ ?_⟩
  · have e : Ts.flatten ++ cur = (Ts ++ [cur]).flatten := by simp
    rw [e]
    exact List.Nodup.of_map Fin.val (by rw [hflat]; exact hnd)
  · -- the vertices of `cur` are numbers of positions after `F`
    have hpos : ∀ u ∈ Q.drop F.length, ∃ k, F.length ≤ k ∧ ∃ hk : k < Q.length, Q[k] = u := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨F.length + i, by omega, by simp at hi; omega, by simp⟩
    have hxd : x ∈ Q.drop F.length := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.drop_append_of_le_length (by simp)]
      simp
    refine eq_compOf_of_closed (mem_toFin.2 hxd) (fun y hy => ?_) (fun y hy z hyz => ?_)
    · obtain ⟨_, hr⟩ := hP y.val (mem_toFin.1 hy)
      exact hr
    · have hyr : (Residual.restGraph X I).Reachable ⟨x, hx⟩ y := by
        obtain ⟨_, hr⟩ := hP y.val (mem_toFin.1 hy)
        exact hr
      have hyrest : y ∈ Residual.rest I := Residual.mem_rest_of_reachable hs hyr
      obtain ⟨hz1, hz2⟩ := (mem_row_mark_iff hes hyrest z.val).2 ⟨z.2, hyz⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := hpos y.val (mem_toFin.1 hy)
      have hzQ : z.val ∈ Q := hcl k hk1 hk2 z.val (by rw [hk3]; exact hz1) hz2
      have hzF : z.val ∉ F := by
        intro hzF
        obtain ⟨z', hz', e⟩ := List.mem_map.1 hzF
        obtain rfl : z' = z := Fin.ext e
        exact hsF (hF.closed hz' (hyr.trans hyz.reachable).symm)
      rw [hQeq, List.mem_append] at hzQ
      exact mem_toFin.2 (hzQ.resolve_left hzF)

end GraphLinear.Dense.Comp
