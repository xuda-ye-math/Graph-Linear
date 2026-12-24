import GraphLinear.Forest.Ranks
import GraphLinear.KernelMachine.ForestOrder
import GraphLinear.Routines.ListFamily

/-!
# The level ranks of a rooted forest as ranks of pairs

At one level `d` of the forest of the tables, list the vertices in the breadth-first order
(`lv d`) and give each the list of the ranks of its children (`lvLists d R`, where `R` holds the
level ranks of the level `d + 1`). The level rank of the vertex `i` of the level is the dense rank,
among the vertices of the level, of the pair (a key of its mark, the shortlex rank of its sorted
list of child ranks) (`rankBy_level`), for every key that orders the marks of the level as the
marks: the length of a sorted list is the number of children, so the shortlex rank orders the
vertices of one mark as the pairs (number of children, sorted child ranks) of `records lem::forest`.

The key of the marks is a global dense rank `gr` of the pairs (depth, mark), shifted by its
minimum over the level: it orders the marks of one level as the marks (`gr_sub_lt_iff`) and stays
below the size of the level (`gr_sub_lt`), so that a counting sort per level costs the size of the
level.
-/

namespace GraphLinear.KernelMachine.ForestRank

open Finset Forest Routines

variable {N : ℕ} {par mark : ℕ → ℕ}

/-- The lists of the ranks `R` of the children of the vertices of the level `d`. -/
def lvLists (N : ℕ) (par : ℕ → ℕ) (d : ℕ) (R : ℕ → ℕ) : List (List ℕ) :=
  (lv N par d).map fun u => (ch N par u).map R

/-- The global dense rank of the pair (depth, mark). -/
noncomputable def gr (N : ℕ) (par mark : ℕ → ℕ) (x : ℕ) : ℕ :=
  rankBy (fun y => toLex (dep N par mark y, mark y)) (List.range N) x

/-- The code of a vertex as a function on the numbers. -/
noncomputable def cd (F : RForest N) (x : ℕ) : List ℕ := if h : x < N then F.code ⟨x, h⟩ else []

@[simp] theorem length_lvLists (d : ℕ) (R : ℕ → ℕ) :
    (lvLists N par d R).length = (lv N par d).length := by
  simp [lvLists]

theorem flatten_lvLists (d : ℕ) (R : ℕ → ℕ) :
    (lvLists N par d R).flatten = (lv N par (d + 1)).map R := by
  simp [lvLists, lv_succ, List.flatMap, List.map_flatten]
  rfl

theorem getD_lvLists {d i : ℕ} (R : ℕ → ℕ) (hi : i < (lv N par d).length) :
    (lvLists N par d R).getD i [] = (ch N par ((lv N par d).getD i 0)).map R := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp [lvLists]

/-- Lexicographic pairs of keys that order two items as two other pairs. -/
theorem toLex_lt_iff_of {α β α' β' : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder α']
    [LinearOrder β'] {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : α'} {e₁ e₂ : β'}
    (h₁ : a₁ < a₂ ↔ c₁ < c₂) (h₂ : a₂ < a₁ ↔ c₂ < c₁) (h₃ : b₁ < b₂ ↔ e₁ < e₂) :
    toLex (a₁, b₁) < toLex (a₂, b₂) ↔ toLex (c₁, e₁) < toLex (c₂, e₂) := by
  have he : a₁ = a₂ ↔ c₁ = c₂ := by
    constructor
    · intro h
      rcases lt_trichotomy c₁ c₂ with h' | h' | h'
      · exact absurd (h₁.2 h') (by rw [h]; exact lt_irrefl _)
      · exact h'
      · exact absurd (h₂.2 h') (by rw [h]; exact lt_irrefl _)
    · intro h
      rcases lt_trichotomy a₁ a₂ with h' | h' | h'
      · exact absurd (h₁.1 h') (by rw [h]; exact lt_irrefl _)
      · exact h'
      · exact absurd (h₂.1 h') (by rw [h]; exact lt_irrefl _)
  simp only [Prod.Lex.toLex_lt_toLex]
  rw [h₁, he, h₃]

/-- The sorted list of the ranks of the children of `u`. -/
theorem msetSort_ch (hac : (forestOf N par mark).Acyclic) {d u : ℕ} (hu : u < N)
    (hud : dep N par mark u = d) {R : ℕ → ℕ}
    (hR : ∀ x < N, dep N par mark x = d + 1 → R x = ext0 (forestOf N par mark).levelRank x) :
    Lists.msetSort ((ch N par u).map R) =
      (((forestOf N par mark).children ⟨u, hu⟩).val.map
        (forestOf N par mark).levelRank).sort (· ≤ ·) := by
  rw [Lists.msetSort]
  congr 1
  have hv : (↑(ch N par u) : Multiset ℕ) =
      ((forestOf N par mark).children ⟨u, hu⟩).val.map Fin.val := by
    refine Multiset.Nodup.ext (Multiset.coe_nodup.2 (nodup_blk _))
      (Multiset.Nodup.map Fin.val_injective (Finset.nodup _)) |>.2 fun x => ?_
    simp only [Multiset.mem_coe, mem_blk, Multiset.mem_map, Finset.mem_val,
      RForest.mem_children]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hx⟩, (parent_eq_some hx hu).2 hp, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.2, (parent_eq_some c.2 hu).1 hc⟩
  rw [← Multiset.map_coe, hv, Multiset.map_map]
  refine Multiset.map_congr rfl fun c hc => ?_
  have hc' : (forestOf N par mark).parent c = some ⟨u, hu⟩ :=
    RForest.mem_children.1 (by simpa using hc)
  have hd := RForest.depth_of_parent hac hc'
  rw [Function.comp_apply, hR c c.2 (by rw [dep_of_lt c.2, hd, ← dep_of_lt hu, hud]),
    ext0_val]

/-- **The level ranks of a level as ranks of pairs.** -/
theorem rankBy_level (hac : (forestOf N par mark).Acyclic) {d : ℕ} {R : ℕ → ℕ}
    (hR : ∀ x < N, dep N par mark x = d + 1 → R x = ext0 (forestOf N par mark).levelRank x)
    {k₁ : ℕ → ℕ}
    (hk₁ : ∀ i < (lv N par d).length, ∀ j < (lv N par d).length,
      k₁ i < k₁ j ↔ mark ((lv N par d).getD i 0) < mark ((lv N par d).getD j 0))
    {i : ℕ} (hi : i < (lv N par d).length) :
    rankBy (fun j => toLex (k₁ j, lsRank ((lvLists N par d R).map Lists.msetSort) j))
      (List.range (lv N par d).length) i =
        ext0 (forestOf N par mark).levelRank ((lv N par d).getD i 0) := by
  set F := forestOf N par mark with hF
  set ℓ := lv N par d with hℓ
  have hmem : ∀ j < ℓ.length, ℓ.getD j 0 < N ∧ dep N par mark (ℓ.getD j 0) = d := fun j hj =>
    (mem_lv hac d _).1 (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  -- the level rank as a rank of codes among the vertices of the level
  have hA : ext0 F.levelRank (ℓ.getD i 0) =
      rankBy (fun j => cd F (ℓ.getD j 0)) (List.range ℓ.length) i := by
    obtain ⟨hiN, hid⟩ := hmem i hi
    rw [ext0, dite_eq_left hiN, RForest.levelRank_eq_rankIn hac, rankBy, cd, dite_eq_left hiN]
    congr 1
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.val ∈ ℓ := (mem_lv hac d w.val).2 ⟨w.2, by
        rw [dep_of_lt w.2, hw, ← dep_of_lt hiN, hid]⟩
      obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw'
      refine ⟨j, hj, ?_⟩
      rw [cd, List.getD_eq_getElem _ _ hj, hjw, dite_eq_left w.2]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hjN, hjd⟩ := hmem j hj
      refine ⟨⟨_, hjN⟩, ?_, by rw [cd, dite_eq_left hjN]⟩
      rw [← dep_of_lt hjN, ← dep_of_lt hiN, hjd, hid]
  rw [hA]
  refine rankBy_eq_of_lt_iff (fun x hx y hy => ?_) (List.mem_range.2 hi)
  rw [List.mem_range] at hx hy
  obtain ⟨hxN, hxd⟩ := hmem x hx
  obtain ⟨hyN, hyd⟩ := hmem y hy
  -- the codes compare as the level keys
  have hS : ∀ a ∈ {c : Fin N | F.depth c = d + 1}, ∀ b ∈ {c : Fin N | F.depth c = d + 1},
      F.levelRank a < F.levelRank b ↔ F.code a < F.code b := fun a ha b hb =>
    RForest.levelRank_lt_iff hac (ha.trans hb.symm)
  have hch : ∀ u (hu : u < N), dep N par mark u = d →
      ∀ c ∈ F.children ⟨u, hu⟩, c ∈ {c : Fin N | F.depth c = d + 1} := fun u hu hud c hc => by
    show F.depth c = d + 1
    rw [RForest.depth_of_parent hac (RForest.mem_children.1 hc), ← dep_of_lt hu, hud]
  rw [cd, cd, dite_eq_left hxN, dite_eq_left hyN, ← RForest.levelKey_lt_iff hac hS (hch _ hxN hxd)
    (hch _ hyN hyd)]
  -- the shortlex ranks compare as the sorted lists of child ranks
  have hls : ∀ j < ℓ.length, ∀ (hj : ℓ.getD j 0 < N),
      ((lvLists N par d R).map Lists.msetSort).getD j [] =
        ((F.children ⟨_, hj⟩).val.map F.levelRank).sort (· ≤ ·) := fun j hj hjN => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← List.getD_eq_getElem,
      getD_lvLists R hj, msetSort_ch hac hjN (hmem j hj).2 hR]
  have hlen : ((lvLists N par d R).map Lists.msetSort).length = ℓ.length := by simp [hℓ]
  have hr : lsRank ((lvLists N par d R).map Lists.msetSort) x <
      lsRank ((lvLists N par d R).map Lists.msetSort) y ↔
        toLex (#(F.children ⟨_, hxN⟩), ((F.children ⟨_, hxN⟩).val.map F.levelRank).sort
          (· ≤ ·)) < toLex (#(F.children ⟨_, hyN⟩),
            ((F.children ⟨_, hyN⟩).val.map F.levelRank).sort (· ≤ ·)) := by
    rw [lsRank, lsRank, rankBy_lt_iff (List.mem_range.2 (by rw [hlen]; exact hx)), hls x hx hxN,
      hls y hy hyN, Lists.shortlexKey, Lists.shortlexKey, Multiset.length_sort,
      Multiset.length_sort, Multiset.card_map, Multiset.card_map, card_val, card_val]
  exact toLex_lt_iff_of (hk₁ x hx y hy) (hk₁ y hy x hx) hr

/-! ### The key of the marks -/

theorem gr_lt_iff {x y : ℕ} (hx : x < N) (hd : dep N par mark x = dep N par mark y) :
    gr N par mark x < gr N par mark y ↔ mark x < mark y := by
  rw [gr, gr, rankBy_lt_iff (List.mem_range.2 hx), Prod.Lex.toLex_lt_toLex, hd]
  simp

theorem gr_lt {x : ℕ} (hx : x < N) : gr N par mark x < N := by
  have := rankBy_lt_length (key := fun y => toLex (dep N par mark y, mark y))
    (List.mem_range.2 hx)
  simpa [gr] using this

/-- The shifted ranks order the marks of one level as the marks. -/
theorem gr_sub_lt_iff {x y base : ℕ} (hx : x < N) (hy : y < N)
    (hd : dep N par mark x = dep N par mark y) (hbx : base ≤ gr N par mark x)
    (hby : base ≤ gr N par mark y) :
    gr N par mark x - base < gr N par mark y - base ↔ mark x < mark y := by
  rw [← gr_lt_iff hx hd]
  have := hy
  omega

/-- The ranks of one level lie within the size of the level of the smallest one. -/
theorem gr_sub_lt {x v : ℕ} (hx : x < N) (hd : dep N par mark v = dep N par mark x)
    (hle : gr N par mark v ≤ gr N par mark x) :
    gr N par mark x - gr N par mark v <
      ((List.range N).filter fun y => dep N par mark y = dep N par mark x).length := by
  set key : ℕ → ℕ ×ₗ ℕ := fun y => toLex (dep N par mark y, mark y) with hkey
  set S := (List.range N).toFinset.image key with hS
  set T := (Finset.range N).filter fun y => dep N par mark y = dep N par mark x with hT
  have hTl : ((List.range N).filter fun y => dep N par mark y = dep N par mark x).length = #T := by
    rw [hT, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext y
    simp
  have e₁ : gr N par mark x = rankBy key (List.range N) x := rfl
  have e₂ : gr N par mark v = rankBy key (List.range N) v := rfl
  have hvx : key v ≤ key x := by
    by_contra h
    have := (rankBy_lt_iff (key := key) (List.mem_range.2 hx) (l := List.range N)
      (y := v)).2 (not_le.1 h)
    omega
  have hsub : S.filter (· < key x) ⊆ S.filter (· < key v) ∪ (T.image key).erase (key x) := by
    intro k hk
    rw [mem_filter] at hk
    rw [mem_union, mem_filter, mem_erase]
    by_cases hkv : k < key v
    · exact Or.inl ⟨hk.1, hkv⟩
    · right
      refine ⟨ne_of_lt hk.2, ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hk.1
      have hyN := List.mem_range.1 (List.mem_toFinset.1 hy)
      refine mem_image.2 ⟨y, mem_filter.2 ⟨Finset.mem_range.2 hyN, ?_⟩, rfl⟩
      have h₁ := not_lt.1 hkv
      have h₂ := hk.2
      simp only [hkey, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at h₁ h₂
      omega
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hxT : key x ∈ T.image key := mem_image.2 ⟨x, by simp [hT, hx], rfl⟩
  rw [card_erase_of_mem hxT] at hcard
  have hTi := card_image_le (s := T) (f := key)
  have hT1 : 0 < #T := card_pos.2 ⟨x, by simp [hT, hx]⟩
  have e₃ : gr N par mark x = #(S.filter (· < key x)) := rfl
  have e₄ : gr N par mark v = #(S.filter (· < key v)) := rfl
  rw [hTl]
  omega

/-! ### The slices of the breadth-first order -/

theorem lv_eq_nil_of_le (hac : (forestOf N par mark).Acyclic) {e : ℕ} (he : N ≤ e) :
    lv N par e = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨hx, hd⟩ := (mem_lv hac e x).1 hx
    have := dep_lt hac hx
    omega

theorem lst_le (hac : (forestOf N par mark).Acyclic) (e : ℕ) : lst N par e ≤ N := by
  have hnd : ((List.range e).flatMap (lv N par)).Nodup :=
    List.nodup_flatMap.2 ⟨fun d _ => nodup_lv d, List.nodup_range.imp fun {d d'} h => by
      refine List.disjoint_left.2 fun {x} hx hx' => h ?_
      rw [← ((mem_lv hac d x).1 hx).2, ← ((mem_lv hac d' x).1 hx').2]⟩
  have hsub : (List.range e).flatMap (lv N par) ⊆ List.range N := fun x hx => by
    obtain ⟨d, -, hx⟩ := List.mem_flatMap.1 hx
    exact List.mem_range.2 ((mem_lv hac d x).1 hx).1
  have := (hnd.subperm hsub).length_le
  rwa [List.length_range] at this

/-- The vertex at the position `i` of the level `d`. -/
theorem getD_lst_lt (hac : (forestOf N par mark).Acyclic) {d i : ℕ}
    (hi : i < (lv N par d).length) :
    lst N par d + i < N ∧ (bfs N par).getD (lst N par d + i) 0 = (lv N par d).getD i 0 ∧
      (lv N par d).getD i 0 < N ∧ dep N par mark ((lv N par d).getD i 0) = d := by
  have hd : d < N := by
    by_contra h
    rw [lv_eq_nil_of_le hac (by omega)] at hi
    simp at hi
  have hm : (lv N par d).getD i 0 < N ∧ dep N par mark ((lv N par d).getD i 0) = d :=
    (mem_lv hac d _).1 (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have := lst_le hac (d + 1)
  rw [lst_succ] at this
  exact ⟨by omega, getD_lst hd hi, hm⟩

/-- The table of a function on the vertices of a level, read through the breadth-first order. -/
theorem tab_lv (hac : (forestOf N par mark).Acyclic) (e : ℕ) (f : ℕ → ℕ) :
    Structured.tab (lv N par e).length (fun k => f ((bfs N par).getD (lst N par e + k) 0)) =
      (lv N par e).map f := by
  refine List.ext_getElem (by simp [Structured.tab]) fun k h₁ h₂ => ?_
  simp only [Structured.length_tab] at h₁
  simp only [Structured.tab, List.getElem_map, List.getElem_range]
  rw [(getD_lst_lt hac h₁).2.1, List.getD_eq_getElem _ _ h₁]

/-- The vertices written at a level are the vertices of the level. -/
theorem mem_map_lst (hac : (forestOf N par mark).Acyclic) (d v : ℕ) :
    v ∈ (List.range (lv N par d).length).map (fun i => (bfs N par).getD (lst N par d + i) 0) ↔
      v < N ∧ dep N par mark v = d := by
  rw [← mem_lv hac d v]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [(getD_lst_lt hac hi).2.1, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, by rw [(getD_lst_lt hac hi).2.1, List.getD_eq_getElem _ _ hi]⟩

/-- The number of vertices of a depth is the size of the level. -/
theorem card_level (hac : (forestOf N par mark).Acyclic) (e : ℕ) :
    #(univ.filter fun w : Fin N => (forestOf N par mark).depth w = e) = (lv N par e).length := by
  rw [← List.toFinset_card_of_nodup (nodup_lv e), ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
    List.mem_toFinset, mem_lv hac]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [dep_of_lt w.2]; exact hw⟩
  · rintro ⟨hx, hd⟩
    exact ⟨⟨x, hx⟩, by rw [← dep_of_lt hx]; exact hd, rfl⟩

/-- The level ranks are below the size of their level. -/
theorem levelRank_lt_length (hac : (forestOf N par mark).Acyclic) {x : ℕ} (hx : x < N) :
    ext0 (forestOf N par mark).levelRank x < (lv N par (dep N par mark x)).length := by
  rw [ext0, dite_eq_left hx, ← card_level hac, dep_of_lt hx]
  exact RForest.levelRank_lt_card _

/-- The entries of the lists of a level are ranks of the next level. -/
theorem lt_of_mem_lvLists (hac : (forestOf N par mark).Acyclic) {d : ℕ} {R : ℕ → ℕ}
    (hR : ∀ x < N, dep N par mark x = d + 1 → R x = ext0 (forestOf N par mark).levelRank x) :
    ∀ l ∈ lvLists N par d R, ∀ x ∈ l, x < (lv N par (d + 1)).length := by
  intro l hl x hx
  simp only [lvLists, List.mem_map] at hl
  obtain ⟨u, hu, rfl⟩ := hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  have hcN := (mem_blk.1 hc).1
  have hdc := dep_of_mem_ch hac ((mem_lv hac d u).1 hu).1 hc
  rw [((mem_lv hac d u).1 hu).2] at hdc
  rw [hR c hcN hdc, ← hdc]
  exact levelRank_lt_length hac hcN

theorem offs_map_msetSort (ls : List (List ℕ)) (i : ℕ) :
    offs (ls.map Lists.msetSort) i = offs ls i := by
  simp only [offs, List.map_map]
  congr 3
  funext l
  simp [Lists.msetSort]

/-- The prefix sums of the numbers of children are the offsets of the lists of the level. -/
theorem offs_lvLists (hac : (forestOf N par mark).Acyclic) {d : ℕ} (R : ℕ → ℕ) {i : ℕ}
    (hi : i ≤ (lv N par d).length) :
    offs (lvLists N par d R) i = ∑ j ∈ Finset.range i,
      (ch N par ((bfs N par).getD (lst N par d + j) 0)).length := by
  induction i with
  | zero => simp [offs]
  | succ i ih =>
    rw [offs_succ (by simp; omega), ih (by omega), Finset.sum_range_succ, len,
      getD_lvLists R (by omega), List.length_map, (getD_lst_lt hac (d := d) (by omega)).2.1]

end GraphLinear.KernelMachine.ForestRank
