import GraphLinear.Routines.PeelSpec
import GraphLinear.Core.Exterior

/-!
# Peeling to the `2`-core: the attachments describe the exterior forest

For the threshold two (`kernel def::decomposition`, `kernel prop::completion` steps 1–2), the
attachments recorded by the peeling routine describe the forest outside the `2`-core. Let `d` be
a maximal peeling list for the threshold two on the rows of a graph `G` and `par` attachments for
it (`ParOK`). Write `Parent par v u` for `par v = u + 1`. Then:

* a removed vertex has at most one neighbour that remains at its removal, and it is its parent
  (`parent_of_adj`); parents are removed later or lie in the core (`Parent.spec`);
* the decoration forest (all edges not inside the core) consists exactly of the parent edges
  (`decoGraph_adj_iff`); a parent edge into the core attaches the exterior vertex to that core
  vertex (`Parent.isAttachedAt`), and every other parent edge is an edge of the exterior `G - C`
  (`Parent.extGraph_adj`);
* an exterior vertex without parent lies in a free tree (`isFreeVertex_of_par_eq_zero`), and an
  exterior tree has at most one vertex without parent (`eq_of_par_eq_zero`);
* following parents from a vertex leads to the core vertex `c` exactly when the vertex is `c` or
  hangs from `c` (`reaches_iff`), and an exterior vertex is in a free tree exactly when following
  parents leads to an exterior vertex without parent (`isFreeVertex_iff`).

So the parent pointers form the rooted trees at the core vertices (each core vertex with the
trees attached to it) and one rooted tree per free tree, rooted at its last removed vertex.
-/

namespace GraphLinear.Routines.Peel

open Finset Decomp

variable {n : ℕ} {R : ℕ → List ℕ} {d : List ℕ} {par : ℕ → ℕ}

theorem mem_take_idxOf_iff {x y : ℕ} : y ∈ d.take (d.idxOf x) ↔ d.idxOf y < d.idxOf x := by
  by_cases hy : y ∈ d
  · exact List.mem_take_iff_idxOf_lt hy
  · have h1 := List.idxOf_eq_length hy
    have h2 := List.idxOf_le_length (l := d) (a := x)
    exact ⟨fun h => absurd (List.mem_of_mem_take h) hy, fun h => by omega⟩

/-- **The attachment of a removed vertex.** For the threshold two, a removed vertex `x` with a
neighbour `u` that remains at its removal has the attachment `u + 1`: it has at most one such
neighbour. -/
theorem par_eq_of_alive (hd : IsMaxPeel n R 2 d) (hp : ParOK R d par) {x u : ℕ} (hx : x ∈ d)
    (hu : u ∈ R x) (hal : d.idxOf x ≤ d.idxOf u) : par x = u + 1 := by
  have hi : d.idxOf x < d.length := List.idxOf_lt_length_of_mem hx
  have hdx : d[d.idxOf x] = x := List.getElem_idxOf hi
  have hut : u ∉ d.take (d.idxOf x) := fun h => by rw [mem_take_idxOf_iff] at h; omega
  have hlow := hd.peel _ hi
  obtain ⟨h0, h1⟩ := hp.2 _ hi
  rw [hdx] at hlow h0 h1
  cases hpx : par x with
  | zero => exact absurd (h0 hpx u hu) hut
  | succ u' =>
    obtain ⟨hu', hut'⟩ := h1 u' hpx
    by_contra hne
    have := two_le_countP (p := fun z => decide (z ∉ d.take (d.idxOf x))) (fun e => hne (by
      rw [e])) hu hu' (by simpa using hut) (by simpa using hut')
    exact absurd hlow (by rw [rdeg]; omega)

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- `v` has the parent `u`: the attachment of `v` is `u + 1`. -/
def Parent (par : ℕ → ℕ) (v u : Fin n) : Prop := par v.val = u.val + 1

variable (hG : IsRowsOf G R) (hd : IsMaxPeel n R 2 d)
include hG hd

/-- The core consists of the vertices that are not removed. -/
theorem mem_core_iff {v : Fin n} : v ∈ core G ↔ v.val ∉ d := mem_kCore_iff hG hd

variable (hp : ParOK R d par)
include hp

/-- Core vertices have no parent. -/
theorem par_eq_zero_of_mem_core {v : Fin n} (hv : v ∈ core G) : par v.val = 0 :=
  hp.1 _ ((mem_core_iff hG hd).1 hv)

/-- **Parents.** A parent is a neighbour, the child lies outside the core, and the parent is
removed later than the child or lies in the core. -/
theorem Parent.spec {v u : Fin n} (h : Parent par v u) :
    G.Adj v u ∧ v ∉ core G ∧ d.idxOf v.val < d.idxOf u.val := by
  have hv : v.val ∈ d := by
    by_contra hv
    have := hp.1 _ hv
    rw [Parent] at h; omega
  have hi : d.idxOf v.val < d.length := List.idxOf_lt_length_of_mem hv
  obtain ⟨-, h1⟩ := hp.2 _ hi
  rw [List.getElem_idxOf hi] at h1
  obtain ⟨huR, hut⟩ := h1 u.val h
  obtain ⟨hu', hadj⟩ := ((hG v).2 u.val).1 huR
  have hadj' : G.Adj v u := hadj
  refine ⟨hadj', fun hc => (mem_core_iff hG hd).1 hc hv, ?_⟩
  rw [mem_take_idxOf_iff] at hut
  rcases Nat.lt_or_ge (d.idxOf v.val) (d.idxOf u.val) with hlt | hge
  · exact hlt
  · have heq : d.idxOf v.val = d.idxOf u.val := by omega
    exact absurd (Fin.ext ((List.idxOf_inj hv).1 heq)) hadj'.ne

/-- A neighbour of a removed vertex `v` that is removed after `v` or lies in the core is the
parent of `v`. -/
theorem parent_of_adj {v u : Fin n} (hadj : G.Adj v u) (hv : v ∉ core G)
    (hlt : d.idxOf v.val ≤ d.idxOf u.val) : Parent par v u := by
  have hv' : v.val ∈ d := by simpa [mem_core_iff hG hd] using hv
  exact par_eq_of_alive hd hp hv' (((hG v).2 u.val).2 ⟨u.2, hadj⟩) hlt

/-- **The decoration forest consists of the parent edges.** -/
theorem decoGraph_adj_iff {v u : Fin n} :
    (decoGraph G).Adj v u ↔ Parent par v u ∨ Parent par u v := by
  constructor
  · rintro ⟨hadj, hnc⟩
    have hne : d.idxOf v.val ≠ d.idxOf u.val := by
      intro heq
      by_cases hv : v ∈ core G
      · have hu : u.val ∈ d := by
          by_contra hu; exact hnc ⟨hv, (mem_core_iff hG hd).2 hu⟩
        exact hadj.ne (Fin.ext ((List.idxOf_inj hu).1 heq.symm)).symm
      · have hv' : v.val ∈ d := by simpa [mem_core_iff hG hd] using hv
        exact hadj.ne (Fin.ext ((List.idxOf_inj hv').1 heq))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hv : v ∉ core G := fun hv => by
        have := List.idxOf_lt_length_iff.1 (hlt.trans_le List.idxOf_le_length)
        exact (mem_core_iff hG hd).1 hv this
      exact Or.inl (parent_of_adj hG hd hp hadj hv hlt.le)
    · have hu : u ∉ core G := fun hu => by
        have := List.idxOf_lt_length_iff.1 (hlt.trans_le List.idxOf_le_length)
        exact (mem_core_iff hG hd).1 hu this
      exact Or.inr (parent_of_adj hG hd hp hadj.symm hu hlt.le)
  · rintro (h | h)
    · obtain ⟨hadj, hv, -⟩ := h.spec hG hd hp
      exact ⟨hadj, fun h' => hv h'.1⟩
    · obtain ⟨hadj, hu, -⟩ := h.spec hG hd hp
      exact ⟨hadj.symm, fun h' => hu h'.2⟩

/-- A parent edge into the core attaches the child to its parent. -/
theorem Parent.isAttachedAt {v c : Fin n} (h : Parent par v c) (hc : c ∈ core G) :
    IsAttachedAt G v c := by
  obtain ⟨hadj, hv, -⟩ := h.spec hG hd hp
  exact ⟨hv, hc, v, SimpleGraph.Reachable.refl v, hadj⟩

/-- A parent edge outside the core is an edge of the exterior `G - C`. -/
theorem Parent.extGraph_adj {v u : Fin n} (h : Parent par v u) (hu : u ∉ core G) :
    (extGraph G).Adj v u := by
  obtain ⟨hadj, hv, -⟩ := h.spec hG hd hp
  exact ⟨hadj, hv, hu⟩

omit hp in
/-- Core vertices are removed after every vertex. -/
theorem idxOf_le_of_mem_core {c : Fin n} (hc : c ∈ core G) (x : ℕ) :
    d.idxOf x ≤ d.idxOf c.val := by
  rw [List.idxOf_eq_length ((mem_core_iff hG hd).1 hc)]
  exact List.idxOf_le_length

omit hG hd hp in
/-- Hanging from a core vertex passes along exterior edges. -/
theorem IsAttachedAt.of_extGraph_adj {x y c : Fin n} (h : IsAttachedAt G x c)
    (hxy : (extGraph G).Adj x y) : IsAttachedAt G y c := by
  obtain ⟨-, hc, z, hxz, hzc⟩ := h
  exact ⟨hxy.2.2, hc, z, hxy.symm.reachable.trans hxz, hzc⟩

omit hd [DecidableRel G.Adj] in
/-- A vertex with a nonzero attachment has a parent. -/
theorem exists_parent {v : Fin n} (h : par v.val ≠ 0) : ∃ u, Parent par v u := by
  have hv : v.val ∈ d := by
    by_contra hv; exact h (hp.1 _ hv)
  have hi : d.idxOf v.val < d.length := List.idxOf_lt_length_of_mem hv
  obtain ⟨-, h1⟩ := hp.2 _ hi
  rw [List.getElem_idxOf hi] at h1
  obtain ⟨u, hu⟩ : ∃ u, par v.val = u + 1 := ⟨par v.val - 1, by omega⟩
  obtain ⟨huR, -⟩ := h1 u hu
  exact ⟨⟨u, (((hG v).2 u).1 huR).1⟩, hu⟩

/-- Two exterior neighbours: the one removed first has the other as parent. -/
theorem parent_or_parent {x y : Fin n} (h : (extGraph G).Adj x y) :
    (Parent par x y ∧ d.idxOf x.val < d.idxOf y.val) ∨
      (Parent par y x ∧ d.idxOf y.val < d.idxOf x.val) := by
  obtain ⟨hadj, hx, hy⟩ := h
  have hx' : x.val ∈ d := by simpa [mem_core_iff hG hd] using hx
  have hne : d.idxOf x.val ≠ d.idxOf y.val := fun heq =>
    hadj.ne (Fin.ext ((List.idxOf_inj hx').1 heq))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl ⟨parent_of_adj hG hd hp hadj hx hlt.le, hlt⟩
  · exact Or.inr ⟨parent_of_adj hG hd hp hadj.symm hy hlt.le, hlt⟩

/-- Along an exterior path whose first vertex has a parent `z` off the path and outside the core,
every vertex has its predecessor as parent; so the last vertex has a parent outside the core. -/
theorem parent_along_path {x b : Fin n} (q : (extGraph G).Walk x b) (hq : q.IsPath) {z : Fin n}
    (hz : z ∉ q.support) (hzc : z ∉ core G) (hxz : Parent par x z) :
    ∃ z', z' ∉ core G ∧ Parent par b z' := by
  induction q generalizing z with
  | nil => exact ⟨z, hzc, hxz⟩
  | @cons x y b hxy q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hz
    rcases parent_or_parent hG hd hp hxy with ⟨hxy', -⟩ | ⟨hyx, -⟩
    · have hyz : y = z := Fin.ext (by unfold Parent at hxy' hxz; omega)
      exact absurd (hyz ▸ q.start_mem_support) hz.2
    · exact ih hq.1 hq.2 hxy.2.1 hyx

/-- **Roots of free trees.** An exterior vertex without parent lies in a free tree. -/
theorem isFreeVertex_of_par_eq_zero {v : Fin n} (hv : v ∉ core G) (h0 : par v.val = 0) :
    IsFreeVertex G v := by
  refine ⟨hv, fun c ⟨_, hc, y, hvy, hyc⟩ => ?_⟩
  obtain ⟨p⟩ := hvy
  have key : ∀ q : (extGraph G).Walk v y, q.IsPath → False := by
    intro q hq
    cases q with
    | nil =>
      have := parent_of_adj hG hd hp hyc hv (idxOf_le_of_mem_core hG hd hc _)
      unfold Parent at this; omega
    | cons hvx q' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      rcases parent_or_parent hG hd hp hvx with ⟨hvx', -⟩ | ⟨hxv, -⟩
      · unfold Parent at hvx'; omega
      · obtain ⟨z', hz'c, hyz'⟩ := parent_along_path hG hd hp q' hq.1 hq.2 hv hxv
        have hy : y ∉ core G := (hyz'.spec hG hd hp).2.1
        have := parent_of_adj hG hd hp hyc hy (idxOf_le_of_mem_core hG hd hc _)
        have hcz : c = z' := Fin.ext (by unfold Parent at this hyz'; omega)
        exact hz'c (hcz ▸ hc)
  exact key p.bypass p.bypass_isPath

/-- An exterior tree has at most one vertex without parent. -/
theorem eq_of_par_eq_zero {v v' : Fin n} (hv : v ∉ core G) (hr : (extGraph G).Reachable v v')
    (h0 : par v.val = 0) (h0' : par v'.val = 0) : v = v' := by
  obtain ⟨p⟩ := hr
  have key : ∀ q : (extGraph G).Walk v v', q.IsPath → v = v' := by
    intro q hq
    cases q with
    | nil => rfl
    | cons hvx q' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      rcases parent_or_parent hG hd hp hvx with ⟨hvx', -⟩ | ⟨hxv, -⟩
      · unfold Parent at hvx'; omega
      · obtain ⟨z', -, hz'⟩ := parent_along_path hG hd hp q' hq.1 hq.2 hv hxv
        unfold Parent at hz'; omega
  exact key p.bypass p.bypass_isPath

/-! ### Following parents -/

omit hG hd hp in
/-- Following parents from a vertex without parent goes nowhere. -/
theorem eq_of_reaches_of_par_eq_zero {y c : Fin n} (h : Relation.ReflTransGen (Parent par) y c)
    (h0 : par y.val = 0) : y = c := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hyz, -⟩
  · rfl
  · unfold Parent at hyz; omega

omit hG hd hp in
/-- Following parents is deterministic: it reaches at most one vertex without parent. -/
theorem eq_of_reaches_of_reaches {v r c : Fin n} (hr : Relation.ReflTransGen (Parent par) v r)
    (hc : Relation.ReflTransGen (Parent par) v c) (h0 : par r.val = 0) (h0' : par c.val = 0) :
    r = c := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact eq_of_reaches_of_par_eq_zero hc h0
  | @head v y hvy _ ih =>
    rcases Relation.ReflTransGen.cases_head hc with rfl | ⟨z, hvz, hzc⟩
    · unfold Parent at hvy; omega
    · have : z = y := Fin.ext (by unfold Parent at hvy hvz; omega)
      subst this
      exact ih hzc

/-- Following parents from an exterior vertex that reaches a core vertex `c` shows that it hangs
from `c`. -/
theorem isAttachedAt_of_reaches {v c : Fin n} (h : Relation.ReflTransGen (Parent par) v c)
    (hc : c ∈ core G) (hv : v ∉ core G) : IsAttachedAt G v c := by
  revert hv
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hv => absurd hc hv
  | @head v y hvy hyc ih =>
    intro hv
    by_cases hy : y ∈ core G
    · obtain rfl := eq_of_reaches_of_par_eq_zero hyc (par_eq_zero_of_mem_core hG hd hp hy)
      exact hvy.isAttachedAt hG hd hp hc
    · exact IsAttachedAt.of_extGraph_adj (ih hy) (hvy.extGraph_adj hG hd hp hy).symm

/-- Following parents from a vertex that hangs from `c` reaches `c`. -/
theorem reaches_of_isAttachedAt {v c : Fin n} (h : IsAttachedAt G v c) :
    Relation.ReflTransGen (Parent par) v c := by
  suffices H : ∀ m, ∀ v : Fin n, d.length - d.idxOf v.val = m → IsAttachedAt G v c →
      Relation.ReflTransGen (Parent par) v c from H _ v rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hm hv
    have hv0 : par v.val ≠ 0 := fun h0 =>
      (isFreeVertex_of_par_eq_zero hG hd hp hv.1 h0).2 c hv
    obtain ⟨u, hu⟩ := exists_parent hG hp hv0
    obtain ⟨-, -, hlt⟩ := hu.spec hG hd hp
    by_cases huc : u ∈ core G
    · obtain rfl := isAttachedAt_unique G (hu.isAttachedAt hG hd hp huc) hv
      exact Relation.ReflTransGen.single hu
    · have hud : u.val ∈ d := by simpa [mem_core_iff hG hd] using huc
      have := List.idxOf_lt_length_of_mem hud
      exact Relation.ReflTransGen.head hu (ih _ (by omega) u rfl
        (IsAttachedAt.of_extGraph_adj hv (hu.extGraph_adj hG hd hp huc)))

/-- **The rooted tree at a core vertex.** Following parents from `v` reaches the core vertex `c`
exactly when `v` is `c` or hangs from `c`. -/
theorem reaches_iff {v c : Fin n} (hc : c ∈ core G) :
    Relation.ReflTransGen (Parent par) v c ↔ v = c ∨ IsAttachedAt G v c := by
  constructor
  · intro h
    by_cases hv : v ∈ core G
    · exact Or.inl (eq_of_reaches_of_par_eq_zero h (par_eq_zero_of_mem_core hG hd hp hv))
    · exact Or.inr (isAttachedAt_of_reaches hG hd hp h hc hv)
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · exact reaches_of_isAttachedAt hG hd hp h

/-- **Free trees.** An exterior vertex lies in a free tree exactly when following parents from
it reaches an exterior vertex without parent. -/
theorem isFreeVertex_iff {v : Fin n} (hv : v ∉ core G) :
    IsFreeVertex G v ↔
      ∃ r, r ∉ core G ∧ par r.val = 0 ∧ Relation.ReflTransGen (Parent par) v r := by
  constructor
  · intro hf
    suffices H : ∀ m, ∀ v : Fin n, d.length - d.idxOf v.val = m → IsFreeVertex G v →
        ∃ r, r ∉ core G ∧ par r.val = 0 ∧ Relation.ReflTransGen (Parent par) v r from
      H _ v rfl hf
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hm hv
      by_cases h0 : par v.val = 0
      · exact ⟨v, hv.1, h0, Relation.ReflTransGen.refl⟩
      obtain ⟨u, hu⟩ := exists_parent hG hp h0
      obtain ⟨-, -, hlt⟩ := hu.spec hG hd hp
      by_cases huc : u ∈ core G
      · exact absurd (hu.isAttachedAt hG hd hp huc) (hv.2 u)
      · have hud : u.val ∈ d := by simpa [mem_core_iff hG hd] using huc
        have := List.idxOf_lt_length_of_mem hud
        have hext := hu.extGraph_adj hG hd hp huc
        obtain ⟨r, hr, hr0, hur⟩ := ih _ (by omega) u rfl
          ⟨huc, fun c hc => hv.2 c (IsAttachedAt.of_extGraph_adj hc hext.symm)⟩
        exact ⟨r, hr, hr0, Relation.ReflTransGen.head hu hur⟩
  · rintro ⟨r, hr, hr0, hvr⟩
    refine ⟨hv, fun c hc => ?_⟩
    have hvc := reaches_of_isAttachedAt hG hd hp hc
    have := eq_of_reaches_of_reaches hvr hvc hr0 (par_eq_zero_of_mem_core hG hd hp hc.2.1)
    exact hr (this ▸ hc.2.1)

end GraphLinear.Routines.Peel
