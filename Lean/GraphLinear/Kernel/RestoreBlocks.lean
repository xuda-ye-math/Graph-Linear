import GraphLinear.Kernel.Restore

/-!
# Blocks of restorations

Tools for matching two restorations position by position. A map that carries a flattening of
blocks onto a flattening of blocks of the same lengths carries every block onto the corresponding
block (`forall₂_map_flatten`), and two lists that enumerate a finite type once each are related
by a permutation (`exists_perm_of_map_eq`). The codes of the decoration forest, the pure cycles with
their trees and the free trees are invariant; the two parts are closed under adjacency. A block of
a part lists exactly the part, and two blocks of corresponding parts, related position by
position, carry adjacency inside the part (relocation of a canonical labelling relation). Matched
canonical traversals with equal labelled lists carry parent pointers.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-! ### Lists matched block by block -/

section Lists

variable {α β γ ι κ : Type*}

/-- Lists with equal images are related elementwise by equality of the images. -/
theorem forall₂_of_map_eq {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, l.map f = l'.map g → List.Forall₂ (fun a b => f a = g b) l l'
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons h.1 (forall₂_of_map_eq h.2)

/-- A list related elementwise to images under `f` is mapped onto them. -/
theorem map_eq_of_forall₂ {f : α → β} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => f a = b) l l') : l.map f = l' := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, hab, ih]

/-- Every list is related to itself by equality. -/
theorem forall₂_eq_self : ∀ l : List α, List.Forall₂ (fun a b : α => a = b) l l
  | [] => List.Forall₂.nil
  | _ :: l => List.Forall₂.cons rfl (forall₂_eq_self l)

/-- An elementwise relation is strengthened by a property of related members. -/
theorem forall₂_imp_mem {R S : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (H : ∀ a ∈ l, ∀ b ∈ l', R a b → S a b) : List.Forall₂ S l l' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (H _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha b hb => H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- Related lists are related at every position. -/
theorem forall₂_getElem {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') :
    ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length), R l[i] l'[i] := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hab _ ih =>
    intro i hi hi'
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simpa using hi) (by simpa using hi')

/-- A list with first element `a` is `a` followed by its tail. -/
theorem eq_cons_tail_of_head? {l : List α} {a : α} (h : l.head? = some a) : l = a :: l.tail := by
  cases l with
  | nil => simp at h
  | cons b l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, List.tail_cons]

/-- Blocks of equal lengths have flattenings of equal lengths. -/
theorem length_flatten_eq_of_forall₂ {R : ι → κ → Prop} {g : ι → List α} {g' : κ → List β}
    (hlen : ∀ x y, R x y → (g x).length = (g' y).length) {xs : List ι} {ys : List κ}
    (h : List.Forall₂ R xs ys) : (xs.map g).flatten.length = (ys.map g').flatten.length := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hlen _ _ hxy, ih]

/-- A map that carries a flattening of blocks onto a flattening of blocks of the same lengths
carries every block onto the corresponding block. -/
theorem forall₂_map_flatten {R : ι → κ → Prop} {g : ι → List α} {g' : κ → List β} {f : α → β}
    (hlen : ∀ x y, R x y → (g x).length = (g' y).length) {xs : List ι} {ys : List κ}
    (h : List.Forall₂ R xs ys) (hf : (xs.map g).flatten.map f = (ys.map g').flatten) :
    List.Forall₂ (fun x y => R x y ∧ (g x).map f = g' y) xs ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append] at hf
    obtain ⟨h1, h2⟩ := List.append_inj hf (by rw [List.length_map, hlen _ _ hxy])
    exact List.Forall₂.cons ⟨hxy, h1⟩ (ih h2)

/-- Two lists that enumerate a finite type once each are related by a permutation. -/
theorem exists_perm_of_map_eq [Fintype α] [DecidableEq α] {l l' : List α}
    (h : l.Nodup ∧ ∀ x, x ∈ l) (h' : l'.Nodup ∧ ∀ x, x ∈ l') :
    ∃ f : Equiv.Perm α, l.map f = l' := by
  have hcard : ∀ {m : List α}, m.Nodup → (∀ x, x ∈ m) → m.length = Fintype.card α := by
    intro m hnd hall
    rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_of_forall fun x =>
      List.mem_toFinset.2 (hall x), Finset.card_univ]
  have hlen : l.length = l'.length := (hcard h.1 h.2).trans (hcard h'.1 h'.2).symm
  have hi : ∀ x, l.idxOf x < l'.length := fun x => hlen ▸ List.idxOf_lt_length_iff.2 (h.2 x)
  let g : α → α := fun x => l'[l.idxOf x]'(hi x)
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : l.idxOf x = l.idxOf y := (h'.1.getElem_inj_iff).1 hxy
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (h.2 x)),
      ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 (h.2 y))]
    simp only [hxy']
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg),
    List.ext_getElem (by rw [List.length_map, hlen]) fun i h1 h2 => ?_⟩
  simp [g, h.1.idxOf_getElem]

end Lists

/-! ### Invariance and closure of the parts -/

section Iso

variable {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G')

/-- The codes of the decoration forest are invariant. -/
theorem decoCode_iso (v : Fin n) : decoCode G' (φ v) = decoCode G v := by
  obtain ⟨σ, hG, he⟩ : ∃ σ : Equiv.Perm (Fin n), σ • G = G' ∧ ∀ v, φ v = σ v :=
    ⟨φ.toEquiv, φ.toEquiv_smul, fun _ => rfl⟩
  rw [he]
  subst hG
  rw [decoCode, decoCode, decoForest_smul, Forest.RForest.code_smul]

/-- The pure cycles with their trees are invariant. -/
theorem mem_cycPart_iso (v : Fin n) : φ v ∈ cycPart G' ↔ v ∈ cycPart G := by
  rw [mem_cycPart, mem_cycPart]
  constructor
  · rintro ⟨c, hc, hr⟩
    refine ⟨φ.symm c, ?_, ?_⟩
    · rw [← isCycleVertex_iso φ, φ.apply_symm_apply]
      exact hc
    · rw [← φ.reachable_iff, φ.apply_symm_apply]
      exact hr
  · rintro ⟨c, hc, hr⟩
    exact ⟨φ c, (isCycleVertex_iso φ c).2 hc, φ.reachable_iff.2 hr⟩

/-- The free trees are invariant. -/
theorem mem_freePart_iso (v : Fin n) : φ v ∈ freePart G' ↔ v ∈ freePart G := by
  rw [mem_freePart, mem_freePart]
  exact hasKind_iso φ v .free

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- Corresponding parts have the same size. -/
theorem card_eq_of_iso {S S' : Finset (Fin n)} (hS : ∀ v, φ v ∈ S' ↔ v ∈ S) : #S' = #S := by
  have hS' : S' = S.map φ.toEquiv.toEmbedding := by
    ext v
    obtain ⟨w, rfl⟩ := φ.surjective v
    rw [hS, mem_map_equiv]
    show w ∈ S ↔ φ.toEquiv.symm (φ.toEquiv w) ∈ S
    rw [Equiv.symm_apply_apply]
  rw [hS', card_map]

include φ in
/-- Core vertices with equal depth-`0` ranks have equal codes. -/
theorem decoCode_eq_of_coreRank_eq {u u' : Fin n} (hu : u ∈ core G) (hu' : u' ∈ core G')
    (h : coreRank G u = coreRank G' u') : decoCode G u = decoCode G' u' := by
  rw [← coreRank_iso φ u] at h
  rw [← decoCode_iso φ u]
  exact (Rank.rankIn_inj (mem_image_of_mem _ ((mem_core_iso φ u).2 hu))
    (mem_image_of_mem _ hu')).1 h

end Iso

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The pure cycles with their trees are closed under adjacency. -/
theorem cycPart_adj_closed {a b : Fin n} (h : G.Adj a b) (ha : a ∈ cycPart G) :
    b ∈ cycPart G := by
  obtain ⟨c, hc, hr⟩ := (mem_cycPart G).1 ha
  exact (mem_cycPart G).2 ⟨c, hc, h.symm.reachable.trans hr⟩

/-- The free trees are closed under adjacency. -/
theorem freePart_adj_closed {a b : Fin n} (h : G.Adj a b) (ha : a ∈ freePart G) :
    b ∈ freePart G := by
  obtain ⟨ha1, ha2⟩ := (mem_freePart G).1 ha
  have hb : b ∉ core G := fun hb => ha2 b ⟨ha1, hb, a, SimpleGraph.Reachable.refl a, h⟩
  refine (mem_freePart G).2 ⟨hb, fun c ⟨_, hc, y, hy, hyc⟩ => ha2 c ⟨ha1, hc, y, ?_, hyc⟩⟩
  have hab : (extGraph G).Adj a b := ⟨h, ha1, hb⟩
  exact hab.reachable.trans hy

/-- Core vertices are roots of the decoration forest. -/
theorem decoForest_parent_of_mem_core {u : Fin n} (hu : u ∈ core G) :
    (decoForest G).parent u = none := by
  cases hp : (decoForest G).parent u with
  | none => rfl
  | some w => exact absurd hu ((decoForest_parent_eq_some_iff G u w).1 hp).1

/-! ### Blocks of parts -/

variable {G} {rel : ∀ k : ℕ, Forest.MGraph k → Equiv.Perm (Fin k) → Prop}

omit [DecidableRel G.Adj] in
/-- A block of a part lists exactly the part. -/
theorem IsPartBlock.mem_iff {S : Finset (Fin n)} {L : List (Fin n)}
    (hL : IsPartBlock G rel S L) (v : Fin n) : v ∈ L ↔ v ∈ S := by
  obtain ⟨k, ι, lab, -, hmem, -, rfl⟩ := hL
  rw [hmem, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨lab a, by simp⟩

omit [DecidableRel G.Adj] in
/-- A block of a part has the size of the part. -/
theorem IsPartBlock.length_eq {S : Finset (Fin n)} {L : List (Fin n)}
    (hL : IsPartBlock G rel S L) : L.length = #S := by
  obtain ⟨k, ι, lab, hι, hmem, -, rfl⟩ := hL
  have hS : S = univ.map ⟨ι, hι⟩ := by
    ext v
    simp [hmem v]
  rw [List.length_ofFn, hS, card_map, card_univ, Fintype.card_fin]

omit [DecidableRel G.Adj] in
/-- A permutation that carries a block onto a block maps the part onto the other part. -/
theorem IsPartBlock.map_mem_iff {G' : Graph n} {S S' : Finset (Fin n)} {L L' : List (Fin n)}
    (hL : IsPartBlock G rel S L) (hL' : IsPartBlock G' rel S' L') {f : Equiv.Perm (Fin n)}
    (hf : L.map f = L') (v : Fin n) : f v ∈ S' ↔ v ∈ S := by
  rw [← hL'.mem_iff, ← hL.mem_iff, ← hf, List.mem_map_of_injective f.injective]

omit [DecidableRel G.Adj] in
/-- Relocation of blocks: if a map carries a block of a part `S` of `G` onto a block of the
corresponding part `S'` of an isomorphic graph `G'` (for a canonical labelling relation), it
carries adjacency inside `S`. Both blocks are labelled copies of the same labelled local
instance. -/
theorem IsPartBlock.adj_iff (hR : ∀ k, IsCanonicalRel (rel k)) {G' : Graph n} (φ : G ≃g G')
    {S S' : Finset (Fin n)} (hS : ∀ v, φ v ∈ S' ↔ v ∈ S)
    {L L' : List (Fin n)} (hL : IsPartBlock G rel S L) (hL' : IsPartBlock G' rel S' L')
    {f : Fin n → Fin n} (hf : L.map f = L') {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) :
    G'.Adj (f a) (f b) ↔ G.Adj a b := by
  obtain ⟨k, ι, lab, hι, hmem, hrel, rfl⟩ := hL
  obtain ⟨k', ι', lab', hι', hmem', hrel', rfl⟩ := hL'
  have hk : k = k' := by simpa using congrArg List.length hf
  subst hk
  rw [List.map_ofFn, List.ofFn_inj] at hf
  have hrange : Set.range ι' = φ.toEquiv '' Set.range ι := by
    ext v
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨c, rfl⟩
      have h1 : φ (φ.symm (ι' c)) ∈ S' := by
        rw [φ.apply_symm_apply]
        exact (hmem' _).2 ⟨c, rfl⟩
      obtain ⟨d, hd⟩ := (hmem _).1 ((hS _).1 h1)
      exact ⟨ι d, ⟨d, rfl⟩, by rw [hd]; exact φ.apply_symm_apply _⟩
    · rintro ⟨x, ⟨c, rfl⟩, rfl⟩
      exact (hmem' _).1 ((hS _).2 ((hmem _).2 ⟨c, rfl⟩))
  have hX : φ.toEquiv • (⟨G, fun _ => 0⟩ : Forest.MGraph n) = ⟨G', fun _ => 0⟩ :=
    Forest.MGraph.ext φ.toEquiv_smul rfl
  have key :=
    Forest.MGraph.smul_restrict_eq_of_smul (hR k) φ.toEquiv hX hι hι' hrange hrel hrel'
  obtain ⟨x, rfl⟩ := (hmem a).1 ha
  obtain ⟨y, rfl⟩ := (hmem b).1 hb
  have hfx : ∀ z, f (ι z) = ι' (lab'⁻¹ (lab z)) := fun z => by
    simpa using congrFun hf (lab z)
  have hadj := congrArg (fun Y : Forest.MGraph k => Y.graph.Adj (lab x) (lab y)) key
  simp only [Forest.MGraph.smul_graph, smul_adj, Forest.MGraph.restrict_adj] at hadj
  rw [hfx, hfx, hadj]
  simp

omit [DecidableRel G.Adj] in
/-- Relocation of blocks for parts closed under adjacency: adjacency from a vertex of the part to
any vertex is carried. -/
theorem IsPartBlock.adj_iff_of_closed (hR : ∀ k, IsCanonicalRel (rel k)) {G' : Graph n}
    (φ : G ≃g G') {S S' : Finset (Fin n)} (hS : ∀ v, φ v ∈ S' ↔ v ∈ S)
    {L L' : List (Fin n)} (hL : IsPartBlock G rel S L) (hL' : IsPartBlock G' rel S' L')
    {f : Equiv.Perm (Fin n)} (hf : L.map f = L') (hcl : ∀ a b, G.Adj a b → a ∈ S → b ∈ S)
    (hcl' : ∀ a b, G'.Adj a b → a ∈ S' → b ∈ S') {a : Fin n} (ha : a ∈ S) (b : Fin n) :
    G'.Adj (f a) (f b) ↔ G.Adj a b := by
  have hfS := hL.map_mem_iff hL' hf
  by_cases hb : b ∈ S
  · exact hL.adj_iff hR φ hS hL' hf ha hb
  · exact ⟨fun h => absurd ((hfS b).1 (hcl' _ _ h ((hfS a).2 ha))) hb,
      fun h => absurd (hcl _ _ h ha) hb⟩

/-! ### Matched traversals -/

/-- A canonical traversal of a subtree whose image under `f` has the same labelled list in a
second forest: `f` carries the parent pointers of the subtree, provided the roots are roots. -/
theorem parent_map_of_labelled_eq {N : ℕ} {F F' : Forest.RForest N} (hF : F.Acyclic) {u : Fin N}
    {t : List (Fin N)} (ht : F.IsCanonTrav u t) {f : Fin N → Fin N} (hnd' : (t.map f).Nodup)
    (hlab : F.labelled t = F'.labelled (t.map f)) (hu : F.parent u = none)
    (hu' : F'.parent (f u) = none) {v : Fin N} (hv : v ∈ t) :
    F'.parent (f v) = (F.parent v).map f := by
  obtain ⟨hnd, hmem, -⟩ := ht.nodup_mem hF
  by_cases hvu : v = u
  · subst hvu
    rw [hu, hu']
    rfl
  obtain ⟨p, hp, hpd⟩ := Forest.RForest.exists_parent_mem_desc hF ((hmem v).1 hv) hvu
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hmem p).2 hpd)
  have hl : (t.map f).length = t.length := List.length_map _
  have h := Forest.RForest.parent_eq_of_labelled_eq hnd hnd' hlab hi hj (hl ▸ hi) (hl ▸ hj) hp
  rw [hp]
  simpa using h

end GraphLinear.Kernel
