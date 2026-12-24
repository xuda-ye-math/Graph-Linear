import GraphLinear.Forest.Desc
import GraphLinear.KernelMachine.Functional
import GraphLinear.Routines.SortSpec

/-!
# The breadth-first order of a rooted forest given by a table of parents

For the forest `forestOf N par mark` of a table of parents, the parent key `pk x` is `u + 1` for
the parent `u` of `x` and `0` at a root; `blk c` lists the vertices of parent key `c` in
increasing order, so `blk 0` lists the roots and `ch u = blk (u + 1)` the children of `u`. The
levels `lv d` are the roots and then the children of the previous level in order; they list
exactly the vertices of depth `d` (`mem_lv`). Their concatenation `bfs` is a breadth-first order
of the vertices: it lists every vertex once (`nodup_bfs`, `length_bfs`), its depths do not
decrease (`pairwise_dep`), and it is the roots followed by the children of its vertices in order
(`bfs_eq`). Hence a queue that appends the children of its `i`-th vertex holds the prefix of
length `tl i` (`take_tl`) and never runs empty (`lt_tl`), and the level `d` occupies the
positions from `lst d` on (`getD_lst`).
-/

namespace GraphLinear.KernelMachine.ForestRank

open Forest Routines Structured.Incidence

variable (N : ℕ) (par : ℕ → ℕ)

/-- The parent key: `u + 1` for the parent `u`, `0` at a root. -/
def pk (x : ℕ) : ℕ := if 0 < par x ∧ par x - 1 < N then par x else 0

/-- The vertices of parent key `c`, in increasing order. -/
def blk (c : ℕ) : List ℕ := (List.range N).filter fun x => pk N par x = c

/-- The children of `u`, in increasing order. -/
def ch (u : ℕ) : List ℕ := blk N par (u + 1)

/-- The levels: the roots, then the children of the vertices of the previous level in order. -/
def lv : ℕ → List ℕ
  | 0 => blk N par 0
  | d + 1 => (lv d).flatMap (ch N par)

/-- The breadth-first order: the concatenation of the levels. -/
def bfs : List ℕ := (List.range N).flatMap (lv N par)

/-- The length of the queue after the children of its first `i` vertices are appended. -/
def tl (i : ℕ) : ℕ :=
  (blk N par 0).length + (((bfs N par).take i).flatMap (ch N par)).length

/-- The position of the first vertex of level `d`. -/
def lst (d : ℕ) : ℕ := ((List.range d).flatMap (lv N par)).length

/-- The depth of a vertex of the forest of the tables, `0` from `N` on. -/
def dep (mark : ℕ → ℕ) : ℕ → ℕ := ext0 (forestOf N par mark).depth

theorem pk_lt (x : ℕ) : pk N par x < N + 1 := by
  unfold pk
  split_ifs <;> omega

variable {N par}

/-! ### Parents and depths -/

theorem parent_eq_some {mark : ℕ → ℕ} {x u : ℕ} (hx : x < N) (hu : u < N) :
    (forestOf N par mark).parent ⟨x, hx⟩ = some ⟨u, hu⟩ ↔ pk N par x = u + 1 := by
  simp only [forestOf, pk]
  split_ifs with h <;> simp; omega

theorem parent_eq_none {mark : ℕ → ℕ} {x : ℕ} (hx : x < N) :
    (forestOf N par mark).parent ⟨x, hx⟩ = none ↔ pk N par x = 0 := by
  simp only [forestOf, pk]
  split_ifs with h <;> simp; omega

theorem dep_of_lt {mark : ℕ → ℕ} {x : ℕ} (hx : x < N) :
    dep N par mark x = (forestOf N par mark).depth ⟨x, hx⟩ := by
  simp [dep, ext0, hx]

variable {mark : ℕ → ℕ}

theorem dep_lt (hac : (forestOf N par mark).Acyclic) {x : ℕ} (hx : x < N) :
    dep N par mark x < N := by
  rw [dep_of_lt hx]
  exact RForest.depth_lt hac _

/-- A child lies one level below its parent. -/
theorem dep_of_mem_ch (hac : (forestOf N par mark).Acyclic) {u x : ℕ} (hu : u < N)
    (hx : x ∈ ch N par u) : dep N par mark x = dep N par mark u + 1 := by
  simp only [ch, blk, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  rw [dep_of_lt hx.1, dep_of_lt hu]
  exact RForest.depth_of_parent hac ((parent_eq_some hx.1 hu).2 hx.2)

theorem mem_blk {c x : ℕ} : x ∈ blk N par c ↔ x < N ∧ pk N par x = c := by
  simp [blk]

theorem nodup_blk (c : ℕ) : (blk N par c).Nodup := List.nodup_range.filter _

/-! ### Levels -/

/-- The level `d` lists the vertices of depth `d`. -/
theorem mem_lv (hac : (forestOf N par mark).Acyclic) :
    ∀ (d x : ℕ), x ∈ lv N par d ↔ x < N ∧ dep N par mark x = d
  | 0, x => by
    rw [lv, mem_blk]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, by rw [dep_of_lt hx]; exact RForest.depth_eq_zero_iff.2 ((parent_eq_none hx).2 h)⟩
    · rintro ⟨hx, h⟩
      rw [dep_of_lt hx] at h
      exact ⟨hx, (parent_eq_none hx).1 (RForest.depth_eq_zero_iff.1 h)⟩
  | d + 1, x => by
    simp only [lv, List.mem_flatMap, mem_lv hac d]
    constructor
    · rintro ⟨u, ⟨hu, hud⟩, hx⟩
      refine ⟨(mem_blk.1 hx).1, ?_⟩
      rw [dep_of_mem_ch hac hu hx, hud]
    · rintro ⟨hx, hd⟩
      rw [dep_of_lt hx] at hd
      cases hp : (forestOf N par mark).parent ⟨x, hx⟩ with
      | none => rw [RForest.depth_eq_zero_iff.2 hp] at hd; omega
      | some p =>
        refine ⟨p.val, ⟨p.2, ?_⟩, mem_blk.2 ⟨hx, (parent_eq_some hx p.2).1 hp⟩⟩
        rw [dep_of_lt p.2, Fin.eta]
        have := RForest.depth_of_parent hac hp
        omega

theorem nodup_lv : ∀ d, (lv N par d).Nodup
  | 0 => nodup_blk 0
  | d + 1 => List.nodup_flatMap.2 ⟨fun _ _ => nodup_blk _, (nodup_lv d).imp fun {u u'} h => by
      refine List.disjoint_left.2 fun {x} hx hx' => h ?_
      have := (mem_blk.1 hx).2
      have := (mem_blk.1 hx').2
      omega⟩

theorem lv_eq_nil (hac : (forestOf N par mark).Acyclic) : lv N par N = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨hx, hd⟩ := (mem_lv hac N x).1 hx
    have := dep_lt hac hx
    omega

/-- The size of a level is the number of vertices of its depth. -/
theorem length_lv (hac : (forestOf N par mark).Acyclic) (d : ℕ) :
    (lv N par d).length = ((List.range N).filter fun x => dep N par mark x = d).length :=
  ((List.perm_ext_iff_of_nodup (nodup_lv d) (List.nodup_range.filter _)).2 fun x => by
    simp [mem_lv hac]).length_eq

/-! ### The breadth-first order -/

theorem mem_bfs (hac : (forestOf N par mark).Acyclic) {x : ℕ} : x ∈ bfs N par ↔ x < N := by
  simp only [bfs, List.mem_flatMap, List.mem_range, mem_lv hac]
  constructor
  · rintro ⟨_, _, hx, _⟩
    exact hx
  · intro hx
    exact ⟨_, dep_lt hac hx, hx, rfl⟩

theorem nodup_bfs (hac : (forestOf N par mark).Acyclic) : (bfs N par).Nodup :=
  List.nodup_flatMap.2 ⟨fun d _ => nodup_lv d, List.nodup_range.imp fun {d d'} h => by
    refine List.disjoint_left.2 fun {x} hx hx' => h ?_
    rw [← ((mem_lv hac d x).1 hx).2, ← ((mem_lv hac d' x).1 hx').2]⟩

theorem length_bfs (hac : (forestOf N par mark).Acyclic) : (bfs N par).length = N :=
  ((List.perm_ext_iff_of_nodup (nodup_bfs hac) List.nodup_range).2 fun x => by
    simp [mem_bfs hac]).length_eq.trans List.length_range

/-- The depths do not decrease along the breadth-first order. -/
theorem pairwise_dep (hac : (forestOf N par mark).Acyclic) :
    (bfs N par).Pairwise fun x y => dep N par mark x ≤ dep N par mark y := by
  refine List.pairwise_flatMap.2 ⟨fun d _ => List.pairwise_of_forall_mem_list fun x hx y hy => ?_,
    List.pairwise_lt_range.imp fun {d d'} h x hx y hy => ?_⟩
  · rw [((mem_lv hac d x).1 hx).2, ((mem_lv hac d y).1 hy).2]
  · rw [((mem_lv hac d x).1 hx).2, ((mem_lv hac d' y).1 hy).2]
    exact h.le

/-- **The breadth-first order is the roots followed by the children of its vertices.** -/
theorem bfs_eq (hac : (forestOf N par mark).Acyclic) :
    bfs N par = blk N par 0 ++ (bfs N par).flatMap (ch N par) := by
  have h1 : (List.range (N + 1)).flatMap (lv N par) = bfs N par := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, lv_eq_nil hac,
      List.append_nil, bfs]
  have h2 : (List.range (N + 1)).flatMap (lv N par) =
      blk N par 0 ++ (bfs N par).flatMap (ch N par) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, bfs, List.flatMap_assoc]
    rfl
  exact h1.symm.trans h2

/-! ### The queue -/

theorem take_tl (hac : (forestOf N par mark).Acyclic) (i : ℕ) :
    (bfs N par).take (tl N par i) =
      blk N par 0 ++ ((bfs N par).take i).flatMap (ch N par) := by
  have e : (bfs N par).flatMap (ch N par) = ((bfs N par).take i).flatMap (ch N par) ++
      ((bfs N par).drop i).flatMap (ch N par) := by
    rw [← List.flatMap_append, List.take_append_drop]
  calc (bfs N par).take (tl N par i)
      = (blk N par 0 ++ (((bfs N par).take i).flatMap (ch N par) ++
          ((bfs N par).drop i).flatMap (ch N par))).take (tl N par i) := by
        rw [← e, ← bfs_eq hac]
    _ = _ := by rw [← List.append_assoc, List.take_left' (by simp [tl])]

theorem tl_le (hac : (forestOf N par mark).Acyclic) (i : ℕ) : tl N par i ≤ N := by
  have h := congrArg List.length (take_tl hac i)
  rw [List.length_take, length_bfs hac, List.length_append] at h
  simp only [tl] at h ⊢
  omega

theorem tl_succ {i : ℕ} (hi : i < (bfs N par).length) :
    tl N par (i + 1) = tl N par i + (ch N par ((bfs N par).getD i 0)).length := by
  rw [tl, tl, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, List.length_append, List.getD_eq_getElem _ _ hi]
  omega

theorem tl_N (hac : (forestOf N par mark).Acyclic) : tl N par N = N := by
  have h := congrArg List.length (bfs_eq hac)
  rw [List.length_append, length_bfs hac] at h
  rw [tl, List.take_of_length_le (le_of_eq (length_bfs hac))]
  omega

/-- The children of the vertex at position `i` sit at the positions from `tl i` on. -/
theorem getD_tl (hac : (forestOf N par mark).Acyclic) {i j : ℕ} (hi : i < N)
    (hj : j < (ch N par ((bfs N par).getD i 0)).length) :
    (bfs N par).getD (tl N par i + j) 0 = (ch N par ((bfs N par).getD i 0)).getD j 0 := by
  have hi' : i < (bfs N par).length := by rw [length_bfs hac]; exact hi
  have hs := tl_succ hi'
  have h := congrArg (fun l => l.getD (tl N par i + j) 0) (take_tl hac (i + 1))
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)] at h
  rw [List.getD_eq_getElem?_getD, h, List.take_add_one, List.getElem?_eq_getElem hi',
    Option.toList_some, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [tl]),
    List.getD_eq_getElem?_getD]
  congr 2
  · simp [List.getElem?_eq_getElem hi']
  · simp only [List.length_append, tl]
    omega

/-- **The queue never runs empty**: the vertex at position `i` was appended before its turn. -/
theorem lt_tl (hac : (forestOf N par mark).Acyclic) {i : ℕ} (hi : i < N) : i < tl N par i := by
  have hi' : i < (bfs N par).length := by rw [length_bfs hac]; exact hi
  set x := (bfs N par)[i] with hxdef
  have hxN : x < N := (mem_bfs hac).1 (List.getElem_mem hi')
  have hmem : x ∈ (bfs N par).take (tl N par i) := by
    rw [take_tl hac]
    rcases Nat.eq_zero_or_pos (pk N par x) with h0 | hp
    · exact List.mem_append_left _ (mem_blk.2 ⟨hxN, h0⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨pk N par x - 1, ?_,
        mem_blk.2 ⟨hxN, by omega⟩⟩)
      have hu : pk N par x - 1 < N := by have := pk_lt N par x; omega
      have hch : x ∈ ch N par (pk N par x - 1) := mem_blk.2 ⟨hxN, by omega⟩
      have hd := dep_of_mem_ch hac hu hch
      obtain ⟨k, hk, hku⟩ := List.getElem_of_mem ((mem_bfs hac).2 hu)
      have hki : k < i := by
        by_contra hki
        rcases Nat.lt_or_eq_of_le (not_lt.1 hki) with h | h
        · have := List.pairwise_iff_getElem.1 (pairwise_dep hac) i k hi' hk h
          rw [hku, ← hxdef] at this
          omega
        · subst h
          rw [← hxdef] at hku
          rw [← hku] at hd
          omega
      rw [← hku]
      exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
  rw [List.getElem_take] at hkx
  have := (List.Nodup.getElem_inj_iff (nodup_bfs hac)).1 hkx
  simp only [List.length_take] at hk
  omega

/-! ### Blocks of a concatenation -/

/-- The entry `j` of the block `c` of a concatenation of blocks `f 0, f 1, …`. -/
theorem getD_flatMap_range (f : ℕ → List ℕ) {K c j : ℕ} (hc : c < K) (hj : j < (f c).length) :
    ((List.range K).flatMap f).getD (((List.range c).flatMap f).length + j) 0 =
      (f c).getD j 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, K = c + 1 + r := ⟨K - c - 1, by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

/-- The level `d` occupies the positions from `lst d` on. -/
theorem getD_lst {d i : ℕ} (hd : d < N) (hi : i < (lv N par d).length) :
    (bfs N par).getD (lst N par d + i) 0 = (lv N par d).getD i 0 :=
  getD_flatMap_range _ hd hi

theorem lst_succ (d : ℕ) : lst N par (d + 1) = lst N par d + (lv N par d).length := by
  simp [lst, List.range_succ, List.flatMap_append]

theorem lst_N : lst N par N = (bfs N par).length := rfl

/-- The vertices of level `d + 1` are the children of the vertices of level `d`, in order. -/
theorem lv_succ (d : ℕ) : lv N par (d + 1) = (lv N par d).flatMap (ch N par) := rfl

/-! ### The counting sort by parent keys -/

/-- The block ends of the counting sort by parent keys: the number of vertices of parent key
below `c`. -/
theorem off_keyed_pk (c : ℕ) :
    off (keyed (pk N par) (List.range N)) c = ((List.range c).flatMap (blk N par)).length := by
  induction c with
  | zero => simp [off]
  | succ c ih =>
    rw [off_succ, ih, List.range_succ, List.flatMap_append, List.length_append,
      List.flatMap_singleton, deg, row_keyed]
    rfl

/-- The counting sort by parent keys is the concatenation of the blocks. -/
theorem sortIdx_pk : sortIdx (pk N par) (N + 1) N = (List.range (N + 1)).flatMap (blk N par) :=
  rfl

end GraphLinear.KernelMachine.ForestRank
