import GraphLinear.KernelMachine.Functional

/-!
# The forest of the unfoldings of the candidates

The stage `seedNames` copies the unfoldings of depth `r` of a list `xs` of vertices into one
rooted forest. The multigraph is given by numbers: the arcs `out v` leaving a vertex `v`, the
head `hd j` and the opposite arc `op j` of an arc `j`, and the mark `mark v` of a vertex. A node
of the forest (`Nd`) is a nonbacktracking walk of length at most `r` from a vertex of `xs`; it
records its parent plus one, its mark, its depth, its end vertex and the opposite arc plus one
of its last arc, which its children must not take.

* `Model.bfs`: the lists of nodes built by the queue of the machine, node by node;
* `Model.lvl`, `Model.full`: the same forest built level by level;
* `Model.full_eq`, `Model.par_le`: the fixpoint equation of the forest (every node is a root or
  a child of an earlier node), and the children of a node in order (`Model.filter_full`);
* `Model.bfs_eq`, `Model.lt_length_bfs`, `Model.bfs_full`: the queue builds exactly this
  forest, and it stops when it has processed all nodes.
-/

namespace GraphLinear.KernelMachine.SeedForest

open Finset

/-- A node of the forest of unfoldings: its parent plus one (`0` at a root), its mark, its
depth, the vertex at which its walk ends and the index plus one of the arc that its children
must not take (`0` at a root). -/
@[ext] structure Nd where
  /-- The parent plus one, `0` at a root. -/
  par : ℕ
  /-- The mark of the end vertex. -/
  mark : ℕ
  /-- The depth: the length of the walk. -/
  dep : ℕ
  /-- The end vertex of the walk. -/
  vx : ℕ
  /-- The opposite arc of the last arc plus one, `0` at a root. -/
  ex : ℕ

/-- The node with all fields zero: the content of the free cells. -/
def z : Nd := ⟨0, 0, 0, 0, 0⟩

/-- A multigraph given by numbers, with marks, and the depth `r` of the unfoldings. -/
structure Model where
  /-- The arcs leaving a vertex. -/
  out : ℕ → List ℕ
  /-- The head of an arc. -/
  hd : ℕ → ℕ
  /-- The opposite arc of an arc. -/
  op : ℕ → ℕ
  /-- The mark of a vertex. -/
  mark : ℕ → ℕ
  /-- The depth of the unfoldings. -/
  r : ℕ

namespace Model

variable (M : Model)

/-- The root node at the vertex `x`. -/
def root (x : ℕ) : Nd := ⟨0, M.mark x, 0, x, 0⟩

/-- The child of the node `q` of depth `d` along the arc `j`. -/
def child (q d j : ℕ) : Nd := ⟨q + 1, M.mark (M.hd j), d + 1, M.hd j, M.op j + 1⟩

/-- The children of the node `u` with index `q`: one along every arc leaving its end vertex
except the excluded one, when its depth is below `r`. -/
def kids (q : ℕ) (u : Nd) : List Nd :=
  if u.dep < M.r then ((M.out u.vx).filter fun j => j + 1 ≠ u.ex).map (M.child q u.dep)
  else []

/-- The nodes after `p` rounds of the queue: the roots, then the children of the nodes
`0, …, p - 1`. -/
def bfs (xs : List ℕ) : ℕ → List Nd
  | 0 => xs.map M.root
  | p + 1 => bfs xs p ++ M.kids p ((bfs xs p).getD p z)

/-- The forest built level by level: the nodes of depth at most `k` and the index of the first
node of depth `k`. -/
def lvl (xs : List ℕ) : ℕ → List Nd × ℕ
  | 0 => (xs.map M.root, 0)
  | k + 1 => ((lvl xs k).1 ++
      (List.range' (lvl xs k).2 ((lvl xs k).1.length - (lvl xs k).2)).flatMap
        (fun q => M.kids q ((lvl xs k).1.getD q z)), (lvl xs k).1.length)

/-- The forest of the unfoldings of depth `r` of the vertices `xs`. -/
def full (xs : List ℕ) : List Nd := (M.lvl xs M.r).1

/-! ### Elementary facts -/

theorem mem_kids {q : ℕ} {u c : Nd} (h : c ∈ M.kids q u) :
    c.par = q + 1 ∧ c.dep = u.dep + 1 ∧ c.mark = M.mark c.vx ∧ u.dep < M.r := by
  unfold kids at h
  split_ifs at h with hd
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, rfl, rfl, hd⟩
  · simp at h

theorem kids_of_le {q : ℕ} {u : Nd} (h : M.r ≤ u.dep) : M.kids q u = [] := by
  simp [kids, not_lt.2 h]

theorem length_kids_le {Δ : ℕ} (hΔ : ∀ v, (M.out v).length ≤ Δ) (q : ℕ) (u : Nd) :
    (M.kids q u).length ≤ Δ := by
  unfold kids
  split_ifs
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (hΔ _)
  · simp

theorem flatMap_range_congr {α : Type*} {f g : ℕ → List α} {m : ℕ}
    (h : ∀ q < m, f q = g q) : (List.range m).flatMap f = (List.range m).flatMap g := by
  simp only [List.flatMap]
  congr 1
  exact List.map_congr_left fun q hq => h q (List.mem_range.1 hq)

theorem flatMap_range'_congr {α : Type*} {f g : ℕ → List α} {s m : ℕ}
    (h : ∀ q, s ≤ q → q < s + m → f q = g q) :
    (List.range' s m).flatMap f = (List.range' s m).flatMap g := by
  simp only [List.flatMap]
  congr 1
  exact List.map_congr_left fun q hq => by
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hq
    exact h q h1 h2

theorem range_eq_append {s m : ℕ} (h : s ≤ m) :
    List.range m = List.range s ++ List.range' s (m - s) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = s + d := ⟨m - s, by omega⟩
  rw [List.range_add, List.range'_eq_map_range, Nat.add_sub_cancel_left]

theorem getD_append_left {L L' : List Nd} {q : ℕ} (hq : q < L.length) :
    (L ++ L').getD q z = L.getD q z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]

/-! ### The forest level by level -/

/-- The invariant of the construction level by level. -/
structure LvlInv (xs : List ℕ) (k : ℕ) (L : List Nd) (s : ℕ) : Prop where
  eq : L = xs.map M.root ++ (List.range s).flatMap fun q => M.kids q (L.getD q z)
  le : s ≤ L.length
  par : ∀ i < L.length, (L.getD i z).par ≤ i
  top : ∀ i, s ≤ i → i < L.length → (L.getD i z).dep = k
  mem : ∀ u ∈ L, u.dep ≤ k ∧ u.mark = M.mark u.vx

theorem lvlInv (xs : List ℕ) : ∀ k, M.LvlInv xs k (M.lvl xs k).1 (M.lvl xs k).2
  | 0 => by
    refine ⟨by simp [lvl], by simp [lvl], fun i hi => ?_, fun i _ hi => ?_, fun u hu => ?_⟩
    · simp only [lvl, List.length_map] at hi
      simp [lvl, List.getD_eq_getElem?_getD, hi, root]
    · simp only [lvl, List.length_map] at hi
      simp [lvl, List.getD_eq_getElem?_getD, hi, root]
    · simp only [lvl, List.mem_map] at hu
      obtain ⟨x, -, rfl⟩ := hu
      exact ⟨le_rfl, rfl⟩
  | k + 1 => by
    obtain ⟨heq, hle, hpar, htop, hmem⟩ := lvlInv xs k
    set L := (M.lvl xs k).1 with hL
    set s := (M.lvl xs k).2 with hs
    set B := (List.range' s (L.length - s)).flatMap fun q => M.kids q (L.getD q z) with hB
    have hlvl : M.lvl xs (k + 1) = (L ++ B, L.length) := rfl
    have hBmem : ∀ u ∈ B, u.par ≤ L.length ∧ u.dep = k + 1 ∧ u.mark = M.mark u.vx := by
      intro u hu
      obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hq
      obtain ⟨e1, e2, e3, -⟩ := M.mem_kids hu
      exact ⟨by omega, by rw [e2, htop q h1 (by omega)], e3⟩
    rw [hlvl]
    refine ⟨?_, by simp, fun i hi => ?_, fun i hi hi' => ?_, fun u hu => ?_⟩
    · have hcongr : ((List.range L.length).flatMap fun q => M.kids q ((L ++ B).getD q z)) =
          (List.range L.length).flatMap fun q => M.kids q (L.getD q z) :=
        flatMap_range_congr fun q hq => by rw [getD_append_left hq]
      rw [hcongr, range_eq_append hle, List.flatMap_append, ← List.append_assoc, ← heq]
    · by_cases hiL : i < L.length
      · rw [getD_append_left hiL]
        exact hpar i hiL
      · have hi' : i - L.length < B.length := by simp at hi; omega
        have : (L ++ B).getD i z = B[i - L.length] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            List.getElem?_eq_getElem hi', Option.getD_some]
        rw [this]
        have := (hBmem _ (List.getElem_mem hi')).1
        omega
    · simp only [List.length_append] at hi'
      have hi'' : i - L.length < B.length := by omega
      have : (L ++ B).getD i z = B[i - L.length] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem hi'', Option.getD_some]
      rw [this]
      exact (hBmem _ (List.getElem_mem hi'')).2.1
    · rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨h1, h2⟩ := hmem u hu
        exact ⟨by omega, h2⟩
      · obtain ⟨-, h1, h2⟩ := hBmem u hu
        exact ⟨h1.le, h2⟩

/-- **The fixpoint equation**: the forest is its roots followed by the children of its nodes,
in the order of the nodes. -/
theorem full_eq (xs : List ℕ) :
    M.full xs = xs.map M.root ++
      (List.range (M.full xs).length).flatMap fun q => M.kids q ((M.full xs).getD q z) := by
  obtain ⟨heq, hle, -, htop, -⟩ := M.lvlInv xs M.r
  unfold full
  set L := (M.lvl xs M.r).1
  set s := (M.lvl xs M.r).2
  rw [range_eq_append hle, List.flatMap_append]
  have : ((List.range' s (L.length - s)).flatMap fun q => M.kids q (L.getD q z)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hq
    exact M.kids_of_le (htop q h1 (by omega)).ge
  rw [this, List.append_nil]
  exact heq

/-- The parent of a node comes before it. -/
theorem par_le (xs : List ℕ) {i : ℕ} (hi : i < (M.full xs).length) :
    ((M.full xs).getD i z).par ≤ i :=
  (M.lvlInv xs M.r).par i hi

/-- The nodes have depth at most `r` and the marks of their end vertices. -/
theorem mem_full (xs : List ℕ) {u : Nd} (hu : u ∈ M.full xs) : u.dep ≤ M.r ∧ u.mark = M.mark u.vx :=
  (M.lvlInv xs M.r).mem u hu

/-- The roots come first. -/
theorem getD_full_root (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (M.full xs).getD i z = M.root xs[i] := by
  rw [M.full_eq xs, getD_append_left (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- Every node other than the empty node lies in the forest. -/
theorem getD_mem_full (xs : List ℕ) {i : ℕ} (hi : i < (M.full xs).length) :
    (M.full xs).getD i z ∈ M.full xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ### The children of a node -/

theorem filter_flatMap_range {f : ℕ → List Nd} {m q : ℕ} (hq : q < m)
    (hf : ∀ q', ∀ u ∈ f q', u.par = q' + 1) :
    ((List.range m).flatMap f).filter (fun u => u.par = q + 1) = f q := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.flatMap_singleton]
    by_cases hqm : q = m
    · subst hqm
      have h1 : ((List.range q).flatMap f).filter (fun u => u.par = q + 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        obtain ⟨q', hq', hu⟩ := List.mem_flatMap.1 hu
        rw [hf q' u hu]
        simp only [List.mem_range] at hq'
        simp only [decide_eq_true_eq]
        omega
      rw [h1, List.nil_append, List.filter_eq_self]
      intro u hu
      simp [hf q u hu]
    · rw [ih (by omega), List.filter_eq_nil_iff.2, List.append_nil]
      intro u hu
      rw [hf m u hu]
      simp only [decide_eq_true_eq]
      omega

/-- **The children of a node are its kids**: the nodes whose parent is the node `q` are, in
order, the children computed from its walk. -/
theorem filter_full (xs : List ℕ) {q : ℕ} (hq : q < (M.full xs).length) :
    (M.full xs).filter (fun u => u.par = q + 1) = M.kids q ((M.full xs).getD q z) := by
  conv_lhs => rw [M.full_eq xs]
  rw [List.filter_append, filter_flatMap_range hq fun q' u hu => (M.mem_kids hu).1]
  have : (xs.map M.root).filter (fun u => u.par = q + 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
    simp [root]
  rw [this, List.nil_append]

/-! ### The queue builds the forest -/

theorem getD_mem_of_le {L L' : List Nd} {p : ℕ} (h1 : L.length ≤ p) (h2 : p < (L ++ L').length) :
    (L ++ L').getD p z ∈ L' := by
  simp only [List.length_append] at h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

/-- A prefix of the forest followed by the children of the nodes from `p` on holds the node
`p`, since the parent of a node comes before it. -/
theorem lt_length_of_split (xs : List ℕ) {P : List Nd} {p : ℕ} (hp : p < (M.full xs).length)
    (hsplit : M.full xs = P ++ (List.range' p ((M.full xs).length - p)).flatMap
      fun q => M.kids q ((M.full xs).getD q z)) : p < P.length := by
  by_contra hcon
  push Not at hcon
  have hpar := M.par_le xs hp
  have hget := getD_mem_of_le (L' := (List.range' p ((M.full xs).length - p)).flatMap
    fun q => M.kids q ((M.full xs).getD q z)) hcon (by rw [← hsplit]; exact hp)
  rw [← hsplit] at hget
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hget
  obtain ⟨h1, -⟩ := List.mem_range'_1.1 hq
  have := (M.mem_kids hu).1
  omega

theorem split_full (xs : List ℕ) {p : ℕ} (hp : p ≤ (M.full xs).length) :
    M.full xs = (xs.map M.root ++
      (List.range p).flatMap fun q => M.kids q ((M.full xs).getD q z)) ++
      (List.range' p ((M.full xs).length - p)).flatMap
        fun q => M.kids q ((M.full xs).getD q z) := by
  conv_lhs => rw [M.full_eq xs]
  rw [range_eq_append hp, List.flatMap_append, ← List.append_assoc]

/-- **The queue builds the forest**: after `p` rounds it holds the roots and the children of
the first `p` nodes of the forest. -/
theorem bfs_eq (xs : List ℕ) : ∀ p, p ≤ (M.full xs).length →
    M.bfs xs p = xs.map M.root ++
      (List.range p).flatMap fun q => M.kids q ((M.full xs).getD q z)
  | 0, _ => by simp [bfs]
  | p + 1, hp => by
    have ih := bfs_eq xs p (by omega)
    have hlt := M.lt_length_of_split xs (by omega) (M.split_full xs (p := p) (by omega))
    rw [bfs, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← List.append_assoc]
    congr 2
    conv_rhs => rw [M.split_full xs (p := p) (by omega)]
    rw [getD_append_left hlt]

/-- Before the last round, the queue holds more nodes than it has processed. -/
theorem lt_length_bfs (xs : List ℕ) {p : ℕ} (hp : p < (M.full xs).length) :
    p < (M.bfs xs p).length := by
  rw [M.bfs_eq xs p hp.le]
  exact M.lt_length_of_split xs hp (M.split_full xs hp.le)

/-- After the last round the queue holds the forest. -/
theorem bfs_full (xs : List ℕ) : M.bfs xs (M.full xs).length = M.full xs := by
  rw [M.bfs_eq xs _ le_rfl]
  exact (M.full_eq xs).symm

/-- Before the last round the queue holds a prefix of the forest. -/
theorem bfs_prefix (xs : List ℕ) {p : ℕ} (hp : p ≤ (M.full xs).length) :
    M.bfs xs p <+: M.full xs := by
  rw [M.bfs_eq xs p hp]
  exact ⟨_, (M.split_full xs hp).symm⟩

end Model

end GraphLinear.KernelMachine.SeedForest
