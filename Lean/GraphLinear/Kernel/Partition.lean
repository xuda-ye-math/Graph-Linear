import GraphLinear.Kernel.Decomposition
import GraphLinear.Kernel.Restore

/-!
# The partition of the vertices by a restoration

`kernel lem::decomposition`: a restoration from an enumeration of the kernel vertices lists every
vertex exactly once (`IsRestoration.nodup_mem`). Its five blocks are the branch vertices, the
vertices attached at branch vertices, the internal path vertices with the vertices attached at
them, the part `cycPart` and the free vertices. The part `cycPart` (the components that contain a
pure cycle) consists of the vertices of the pure cycles and the vertices attached at them
(`mem_cycPart_iff`): no branch vertex, internal path vertex or free vertex reaches a pure cycle.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- A list of the concatenated lists `f i` for the indices of a duplicate-free list `L` has no
duplicates if every `f i` has none and two lists `f i`, `f j` share an element only for `i = j`. -/
theorem nodup_flatten_map {ι α : Type*} {L : List ι} {f : ι → List α} (hL : L.Nodup)
    (hf : ∀ i ∈ L, (f i).Nodup) (hd : ∀ i ∈ L, ∀ j ∈ L, ∀ a, a ∈ f i → a ∈ f j → i = j) :
    (L.map f).flatten.Nodup := by
  rw [List.nodup_flatten, List.pairwise_map]
  refine ⟨fun l hl => ?_, List.Pairwise.imp_of_mem (fun hi hj hne a ha hb =>
    hne (hd _ hi _ hj a ha hb)) hL⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  exact hf i hi

/-- The concatenation of two duplicate-free lists whose elements satisfy incompatible predicates
has no duplicates. -/
theorem nodup_append_of_forall {α : Type*} {l₁ l₂ : List α} {p q : α → Prop} (h₁ : l₁.Nodup)
    (h₂ : l₂.Nodup) (hp : ∀ a ∈ l₁, p a) (hq : ∀ a ∈ l₂, q a) (hpq : ∀ a, p a → q a → False) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.2 ⟨h₁, h₂, fun a ha b hb hab => hpq a (hp a ha) (hab ▸ hq b hb)⟩

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex `v` lies on a pure cycle or is attached at a vertex of a pure cycle. -/
def IsCycPartVertex (v : V) : Prop :=
  IsCycleVertex G v ∨ ∃ c, IsCycleVertex G c ∧ IsAttachedAt G v c

variable {G}

/-- The vertices of the pure cycles and the vertices attached at them are closed under
adjacency. -/
theorem IsCycPartVertex.of_adj {u w : V} (hu : IsCycPartVertex G u) (huw : G.Adj u w) :
    IsCycPartVertex G w := by
  rcases hu with hu | ⟨c, hc, hatt⟩
  · by_cases hw : w ∈ core G
    · left
      have hr : (coreGraph G).Reachable u w := (show (coreGraph G).Adj u w from
        ⟨huw, hu.1, hw⟩).reachable
      exact ⟨hw, fun x hx => hu.2 x (hr.trans hx)⟩
    · exact Or.inr ⟨u, hu, hw, hu.1, w, SimpleGraph.Reachable.refl w, huw.symm⟩
  · obtain ⟨hu, hcc, y, huy, hyc⟩ := hatt
    by_cases hw : w ∈ core G
    · have hatt' : IsAttachedAt G u w := ⟨hu, hw, u, SimpleGraph.Reachable.refl u, huw⟩
      obtain rfl := isAttachedAt_unique G ⟨hu, hcc, y, huy, hyc⟩ hatt'
      exact Or.inl hc
    · have hext : (extGraph G).Adj w u := ⟨huw.symm, hw, hu⟩
      exact Or.inr ⟨c, hc, hw, hcc, y, hext.reachable.trans huy, hyc⟩

/-- The vertices of the pure cycles and the vertices attached at them are closed under
reachability. -/
theorem IsCycPartVertex.of_reachable {u w : V} (hu : IsCycPartVertex G u)
    (h : G.Reachable u w) : IsCycPartVertex G w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hu.of_adj hadj)

/-- Two core vertices whose rooted trees (the vertex with the vertices attached at it) share a
vertex are equal. -/
theorem eq_of_eq_or_isAttachedAt {v c c' : V} (hc : c ∈ core G) (hc' : c' ∈ core G)
    (h : v = c ∨ IsAttachedAt G v c) (h' : v = c' ∨ IsAttachedAt G v c') : c = c' := by
  rcases h with rfl | h <;> rcases h' with rfl | h'
  · rfl
  · exact absurd hc h'.1
  · exact absurd hc' h.1
  · exact isAttachedAt_unique G h h'

end General

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj]

/-- The part `cycPart` consists of the vertices of the pure cycles and the vertices attached at
them. -/
theorem mem_cycPart_iff {v : Fin n} : v ∈ cycPart G ↔ IsCycPartVertex G v := by
  rw [mem_cycPart]
  constructor
  · rintro ⟨c, hc, hvc⟩
    exact IsCycPartVertex.of_reachable (Or.inl hc) hvc.symm
  · rintro (hv | ⟨c, hc, -, -, y, hvy, hyc⟩)
    · exact ⟨v, hv, SimpleGraph.Reachable.refl v⟩
    · have hle : extGraph G ≤ G := fun _ _ h => h.1
      exact ⟨c, hc, (hvy.mono hle).trans hyc.reachable⟩

/-- A canonical traversal of the rooted tree of a core vertex `u` in the decoration forest lists
`u` and the vertices attached at `u`. -/
theorem mem_of_isCanonTrav {u : Fin n} (hu : u ∈ core G) {t : List (Fin n)}
    (ht : (decoForest G).IsCanonTrav u t) (v : Fin n) :
    v ∈ t ↔ v = u ∨ IsAttachedAt G v u := by
  rw [(ht.nodup_mem (decoForest_acyclic G)).2.1, mem_desc_decoForest G hu]

/-- With the root removed, a canonical traversal of the rooted tree of a core vertex `u` lists the
vertices attached at `u`, each once. -/
theorem nodup_mem_tail_of_isCanonTrav {u : Fin n} (hu : u ∈ core G) {t : List (Fin n)}
    (ht : (decoForest G).IsCanonTrav u t) :
    t.tail.Nodup ∧ ∀ v, v ∈ t.tail ↔ IsAttachedAt G v u := by
  obtain ⟨hnd, -, hhead⟩ := ht.nodup_mem (decoForest_acyclic G)
  have key := mem_of_isCanonTrav hu ht
  obtain ⟨t', rfl⟩ : ∃ t', t = u :: t' := by
    cases t with
    | nil => simp at hhead
    | cons a t' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨t', by rw [hhead]⟩
  rw [List.nodup_cons] at hnd
  refine ⟨hnd.2, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rcases (key v).1 (List.mem_cons_of_mem u hv) with rfl | h
    · exact absurd hv hnd.1
    · exact h
  · rcases List.mem_cons.1 ((key v).2 (Or.inr hv)) with rfl | h
    · exact absurd hu hv.1
    · exact h

omit [DecidableRel G.Adj] in
/-- A block of the output lists its part exactly once. -/
theorem IsPartBlock.nodup_mem {rel : ∀ k : ℕ, Forest.MGraph k → Equiv.Perm (Fin k) → Prop}
    {S : Finset (Fin n)} {L : List (Fin n)} (h : IsPartBlock G rel S L) :
    L.Nodup ∧ ∀ v, v ∈ L ↔ v ∈ S := by
  obtain ⟨k, ι, lab, hι, hS, -, rfl⟩ := h
  refine ⟨List.nodup_ofFn.2 fun i j hij => lab⁻¹.injective (hι hij), fun v => ?_⟩
  rw [List.mem_ofFn, hS]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨lab a, by simp⟩

/-! ### The five blocks -/

/-- The first block: the branch vertices, each once. -/
theorem nodup_mem_branchBlock {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B) :
    (B.map Subtype.val).Nodup ∧ ∀ v, v ∈ B.map Subtype.val ↔ v ∈ branchSet G := by
  refine ⟨List.Nodup.map Subtype.val_injective hB.1, fun v => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact (kept_iff_mem_branchSet G x.1).1 x.2
  · intro hv
    exact ⟨⟨v, (kept_iff_mem_branchSet G v).2 hv⟩, hB.2 _, rfl⟩

/-- The second block: the vertices attached at branch vertices, each once. -/
theorem nodup_mem_branchTrees {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B)
    {tr : Fin n → List (Fin n)} (htr : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) :
    (B.map fun b => (tr b.1).tail).flatten.Nodup ∧
      ∀ v, v ∈ (B.map fun b => (tr b.1).tail).flatten ↔
        ∃ c ∈ branchSet G, IsAttachedAt G v c := by
  have hb : ∀ b : KVert G, (tr b.1).tail.Nodup ∧ ∀ v, v ∈ (tr b.1).tail ↔ IsAttachedAt G v b.1 :=
    fun b => nodup_mem_tail_of_isCanonTrav (kVert_mem_core G b) (htr _ (kVert_mem_core G b))
  refine ⟨nodup_flatten_map hB.1 (fun b _ => (hb b).1) fun b _ b' _ v hv hv' =>
    Subtype.ext (isAttachedAt_unique G (((hb b).2 v).1 hv) (((hb b').2 v).1 hv')), fun v => ?_⟩
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, -, rfl⟩, hv⟩
    exact ⟨b.1, (kept_iff_mem_branchSet G b.1).1 b.2, ((hb b).2 v).1 hv⟩
  · rintro ⟨c, hc, hv⟩
    let b : KVert G := ⟨c, (kept_iff_mem_branchSet G c).2 hc⟩
    exact ⟨_, ⟨b, hB.2 b, rfl⟩, ((hb b).2 v).2 hv⟩

/-- The internal vertices of the suppressed path of a kernel arc, each followed by its tree: every
internal vertex and every vertex attached at one, each once. -/
theorem nodup_mem_interiorTrees {tr : Fin n → List (Fin n)}
    (htr : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) (h : KHalf G) :
    ((interior G h).map tr).flatten.Nodup ∧
      ∀ v, v ∈ ((interior G h).map tr).flatten ↔
        ∃ u ∈ interior G h, v = u ∨ IsAttachedAt G v u := by
  obtain ⟨hnd, hpath⟩ := interior_spec G h
  have hc : ∀ u ∈ interior G h, u ∈ core G := fun u hu => (hpath u hu).1
  have hm : ∀ u ∈ interior G h, ∀ v, v ∈ tr u ↔ v = u ∨ IsAttachedAt G v u := fun u hu =>
    mem_of_isCanonTrav (hc u hu) (htr u (hc u hu))
  refine ⟨nodup_flatten_map hnd (fun u hu =>
    ((htr u (hc u hu)).nodup_mem (decoForest_acyclic G)).1) fun u hu u' hu' v hv hv' =>
      eq_of_eq_or_isAttachedAt (hc u hu) (hc u' hu') ((hm u hu v).1 hv) ((hm u' hu' v).1 hv'),
    fun v => ?_⟩
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hv⟩
    exact ⟨u, hu, (hm u hu v).1 hv⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (hm u hu v).2 hv⟩

/-- The third block: the internal path vertices and the vertices attached at them, each once. -/
theorem nodup_mem_pathTrees {B : List (KVert G)} {P : List (KHalf G)} (hP : IsPathList G B P)
    {tr : Fin n → List (Fin n)} (htr : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) :
    (P.map fun h => ((interior G h).map tr).flatten).flatten.Nodup ∧
      ∀ v, v ∈ (P.map fun h => ((interior G h).map tr).flatten).flatten ↔
        ∃ u, IsPathVertex G u ∧ (v = u ∨ IsAttachedAt G v u) := by
  have hI := nodup_mem_interiorTrees htr
  refine ⟨nodup_flatten_map hP.1 (fun h _ => (hI h).1) fun h hh h' hh' v hv hv' => ?_,
    fun v => ?_⟩
  · obtain ⟨u, hu, hvu⟩ := ((hI h).2 v).1 hv
    obtain ⟨u', hu', hvu'⟩ := ((hI h').2 v).1 hv'
    have hc : ∀ {g : KHalf G} {w}, w ∈ interior G g → w ∈ core G := fun hw =>
      ((interior_spec G _).2 _ hw).1
    obtain rfl := eq_of_eq_or_isAttachedAt (hc hu) (hc hu') hvu hvu'
    rcases interior_unique G hu hu' with rfl | rfl
    · rfl
    · exact absurd hh' ((hP.2.1 h).1 hh)
  · simp only [List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨h, -, rfl⟩, hv⟩
      obtain ⟨u, hu, hvu⟩ := ((hI h).2 v).1 hv
      exact ⟨u, (interior_spec G h).2 u hu, hvu⟩
    · rintro ⟨u, hu, hvu⟩
      obtain ⟨h, hh⟩ := exists_interior G hu
      by_cases hP' : h ∈ P
      · exact ⟨_, ⟨h, hP', rfl⟩, ((hI h).2 v).2 ⟨u, hh, hvu⟩⟩
      · have ho : (kernel G).opp h ∈ P := by
          by_contra ho
          exact hP' ((hP.2.1 h).2 ho)
        have hu' : u ∈ interior G ((kernel G).opp h) := by
          rw [interior_opp, List.mem_reverse]
          exact hh
        exact ⟨_, ⟨_, ho, rfl⟩, ((hI _).2 v).2 ⟨u, hu', hvu⟩⟩

/-! ### Disjointness and cover -/

/-- Every vertex is a branch vertex, attached at a branch vertex, an internal path vertex or
attached at one, a vertex of `cycPart`, or free. -/
theorem blocks_cover (v : Fin n) :
    v ∈ branchSet G ∨ (∃ c ∈ branchSet G, IsAttachedAt G v c) ∨
      (∃ u, IsPathVertex G u ∧ (v = u ∨ IsAttachedAt G v u)) ∨ IsCycPartVertex G v ∨
        IsFreeVertex G v := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_kind G v
  cases κ with
  | branch => exact Or.inl hκ
  | pathInterior => exact Or.inr (Or.inr (Or.inl ⟨v, hκ, Or.inl rfl⟩))
  | cycle => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hκ))))
  | free => exact Or.inr (Or.inr (Or.inr (Or.inr hκ)))
  | attached =>
    obtain ⟨c, hatt⟩ := hκ
    obtain ⟨κ', hκ', -⟩ := existsUnique_kind G c
    cases κ' with
    | branch => exact Or.inr (Or.inl ⟨c, hκ', hatt⟩)
    | pathInterior => exact Or.inr (Or.inr (Or.inl ⟨c, hκ', Or.inr hatt⟩))
    | cycle => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨c, hκ', hatt⟩))))
    | attached => exact absurd hatt.2.1 hκ'.choose_spec.1
    | free => exact absurd hatt.2.1 hκ'.1

/-- The five descriptions of the blocks are pairwise incompatible. -/
theorem blocks_disjoint (v : Fin n) :
    (v ∈ branchSet G → ¬ (∃ c ∈ branchSet G, IsAttachedAt G v c) ∧
      ¬ (∃ u, IsPathVertex G u ∧ (v = u ∨ IsAttachedAt G v u)) ∧ ¬ IsCycPartVertex G v ∧
        ¬ IsFreeVertex G v) ∧
    ((∃ c ∈ branchSet G, IsAttachedAt G v c) →
      ¬ (∃ u, IsPathVertex G u ∧ (v = u ∨ IsAttachedAt G v u)) ∧ ¬ IsCycPartVertex G v ∧
        ¬ IsFreeVertex G v) ∧
    ((∃ u, IsPathVertex G u ∧ (v = u ∨ IsAttachedAt G v u)) →
      ¬ IsCycPartVertex G v ∧ ¬ IsFreeVertex G v) ∧
    (IsCycPartVertex G v → ¬ IsFreeVertex G v) := by
  have hbr : ∀ {c : Fin n}, c ∈ branchSet G → c ∈ core G ∧ 3 ≤ coreDeg G c := fun hc =>
    ⟨(mem_filter.1 hc).1, (mem_branchSet_iff G).1 hc⟩
  refine ⟨fun hv => ⟨?_, ?_, ?_, ?_⟩, fun ⟨c, hc, hvc⟩ => ⟨?_, ?_, ?_⟩,
    fun ⟨u, hu, hvu⟩ => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, -, hvc⟩
    exact hvc.1 (hbr hv).1
  · rintro ⟨u, hu, rfl | hvu⟩
    · have := (hbr hv).2
      have := hu.2.1
      omega
    · exact hvu.1 (hbr hv).1
  · rintro (hc | ⟨c, -, hvc⟩)
    · have := (hbr hv).2
      have := hc.coreDeg_eq G
      omega
    · exact hvc.1 (hbr hv).1
  · exact fun hf => hf.1 (hbr hv).1
  · rintro ⟨u, hu, rfl | hvu⟩
    · exact hvc.1 hu.1
    · obtain rfl := isAttachedAt_unique G hvc hvu
      have := (hbr hc).2
      have := hu.2.1
      omega
  · rintro (hv | ⟨c', hc', hvc'⟩)
    · exact hvc.1 hv.1
    · obtain rfl := isAttachedAt_unique G hvc hvc'
      have := (hbr hc).2
      have := hc'.coreDeg_eq G
      omega
  · exact fun hf => hf.2 c hvc
  · rintro (hv | ⟨c, hc, hvc⟩)
    · rcases hvu with rfl | hvu
      · exact hu.2.2 hv
      · exact hvu.1 hv.1
    · rcases hvu with rfl | hvu
      · exact hvc.1 hu.1
      · obtain rfl := isAttachedAt_unique G hvu hvc
        exact hu.2.2 hc
  · intro hf
    rcases hvu with rfl | hvu
    · exact hf.1 hu.1
    · exact hf.2 u hvu
  · rintro (hv | ⟨c, -, hvc⟩) hf
    · exact hf.1 hv.1
    · exact hf.2 c hvc

/-! ### The partition -/

/-- The partition (`kernel lem::decomposition`): a restoration from an enumeration of the kernel
vertices lists every vertex exactly once. -/
theorem IsRestoration.nodup_mem {B : List (KVert G)} (hB : B.Nodup ∧ ∀ x, x ∈ B)
    {τ : List (Fin n)} (h : IsRestoration G B τ) : τ.Nodup ∧ ∀ v, v ∈ τ := by
  obtain ⟨tr, P, Lc, Lf, htr, hP, hLc, hLf, rfl⟩ := h
  obtain ⟨h1, m1⟩ := nodup_mem_branchBlock hB
  obtain ⟨h2, m2⟩ := nodup_mem_branchTrees hB htr
  obtain ⟨h3, m3⟩ := nodup_mem_pathTrees hP htr
  obtain ⟨h4, m4⟩ := hLc.nodup_mem
  obtain ⟨h5, m5⟩ := hLf.nodup_mem
  have m4' : ∀ a, a ∈ Lc ↔ IsCycPartVertex G a := fun a => (m4 a).trans mem_cycPart_iff
  have m5' : ∀ a, a ∈ Lf ↔ IsFreeVertex G a := fun a => (m5 a).trans (mem_freePart G)
  have hd := blocks_disjoint (G := G)
  refine ⟨?_, fun v => ?_⟩
  · -- the blocks are added one at a time, each disjoint from the union of the previous ones
    have n2 := nodup_append_of_forall h1 h2 (fun a ha => (m1 a).1 ha) (fun a ha => (m2 a).1 ha)
      fun a ha hb => ((hd a).1 ha).1 hb
    have n3 := nodup_append_of_forall n2 h3
      (fun a ha => (List.mem_append.1 ha).imp (m1 a).1 (m2 a).1) (fun a ha => (m3 a).1 ha)
      fun a ha hb => ha.elim (fun ha => ((hd a).1 ha).2.1 hb) fun ha => ((hd a).2.1 ha).1 hb
    have n4 := nodup_append_of_forall n3 h4
      (fun a ha => (List.mem_append.1 ha).imp
        (fun ha => (List.mem_append.1 ha).imp (m1 a).1 (m2 a).1) (m3 a).1)
      (fun a ha => (m4' a).1 ha)
      fun a ha hb => ha.elim (fun ha => ha.elim (fun ha => ((hd a).1 ha).2.2.1 hb)
        fun ha => ((hd a).2.1 ha).2.1 hb) fun ha => ((hd a).2.2.1 ha).1 hb
    exact nodup_append_of_forall n4 h5
      (fun a ha => (List.mem_append.1 ha).imp (fun ha => (List.mem_append.1 ha).imp
        (fun ha => (List.mem_append.1 ha).imp (m1 a).1 (m2 a).1) (m3 a).1) (m4' a).1)
      (fun a ha => (m5' a).1 ha)
      fun a ha hb => ha.elim (fun ha => ha.elim (fun ha => ha.elim
          (fun ha => ((hd a).1 ha).2.2.2 hb) fun ha => ((hd a).2.1 ha).2.2 hb)
        fun ha => ((hd a).2.2.1 ha).2 hb) fun ha => (hd a).2.2.2 ha hb
  · simp only [List.mem_append]
    rcases blocks_cover (G := G) v with hv | hv | hv | hv | hv
    · exact Or.inl (Or.inl (Or.inl (Or.inl ((m1 v).2 hv))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ((m2 v).2 hv))))
    · exact Or.inl (Or.inl (Or.inr ((m3 v).2 hv)))
    · exact Or.inl (Or.inr ((m4' v).2 hv))
    · exact Or.inr ((m5' v).2 hv)

end GraphLinear.Kernel
