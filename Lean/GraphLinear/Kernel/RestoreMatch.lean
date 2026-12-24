import GraphLinear.Forest.FreeForestCanonical
import GraphLinear.Kernel.Decomposition
import GraphLinear.Kernel.RestoreBlocks
import GraphLinear.Necklace.Canonical

/-!
# The matching of restorations

`kernel prop::completion` step 4: if an isomorphism carries one branch list to another, every
restoration from the first is carried to every restoration from the second by some isomorphism
(`restore_match_of`). The isomorphism is the map of positions. Admissible path lists have the same
sequence of keys, so paths at equal positions have corresponding endpoints and equal words; ties
exchange paths with the same endpoints and the same word, and a palindromic loop read backwards
has the same sequence of tree types. Equal words give equal codes of the trees on the internal
vertices, and canonical traversals of trees with equal codes have equal labelled lists; the
blocks of the pure cycles and of the free trees are labelled copies of the same labelled local
instances. The edge partition (`PieceSteps.adj_iff_of_pieces`) then makes the map of positions an
isomorphism.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Two lists of arcs that each contain exactly one arc of every kernel edge, matched position by
position with corresponding tails, heads and internal vertices, extend to a bijection of the arcs
that commutes with reversal: an arc outside the first list is the reverse of an arc in it and is
sent to the reverse of the matched arc. -/
theorem exists_arcEquiv {P : List (KHalf G)} {P' : List (KHalf G')}
    (hPo : ∀ h, h ∈ P ↔ (kernel G).opp h ∉ P) (hnd' : P'.Nodup)
    (hPo' : ∀ h, h ∈ P' ↔ (kernel G').opp h ∉ P') (β : KVert G ≃ KVert G') (f : Fin n → Fin n)
    (hcard : Fintype.card (KHalf G) = Fintype.card (KHalf G'))
    (hm : List.Forall₂ (fun h h' => (kernel G').vtx h' = β ((kernel G).vtx h) ∧
      (kernel G').head h' = β ((kernel G).head h) ∧ interior G' h' = (interior G h).map f) P P') :
    ∃ α : KHalf G ≃ KHalf G', (∀ h, (kernel G').vtx (α h) = β ((kernel G).vtx h)) ∧
      (∀ h, α ((kernel G).opp h) = (kernel G').opp (α h)) ∧
      ∀ h, interior G' (α h) = (interior G h).map f := by
  classical
  have hlen : P.length = P'.length := hm.length_eq
  have hin : ∀ {h}, h ∉ P → (kernel G).opp h ∈ P := fun {h} hh => by
    by_contra h2
    exact hh ((hPo h).2 h2)
  have hlt : ∀ {h}, h ∈ P → P.idxOf h < P.length := fun hh => List.idxOf_lt_length_iff.2 hh
  have hi : ∀ {h}, h ∈ P → P.idxOf h < P'.length := fun hh => hlen ▸ hlt hh
  let a : KHalf G → KHalf G' := fun h =>
    if hh : h ∈ P then P'[P.idxOf h]'(hi hh)
    else (kernel G').opp (P'[P.idxOf ((kernel G).opp h)]'(hi (hin hh)))
  have hpos : ∀ h (hh : h ∈ P), a h = P'[P.idxOf h]'(hi hh) := fun h hh => dite_eq_left hh
  have hneg : ∀ h (hh : h ∉ P),
      a h = (kernel G').opp (P'[P.idxOf ((kernel G).opp h)]'(hi (hin hh))) :=
    fun h hh => dite_eq_right hh
  have hmP : ∀ h (hh : h ∈ P),
      (kernel G').vtx (P'[P.idxOf h]'(hi hh)) = β ((kernel G).vtx h) ∧
      (kernel G').head (P'[P.idxOf h]'(hi hh)) = β ((kernel G).head h) ∧
      interior G' (P'[P.idxOf h]'(hi hh)) = (interior G h).map f := fun h hh => by
    have := forall₂_getElem hm (P.idxOf h) (hlt hh) (hi hh)
    simp only [List.getElem_idxOf] at this
    exact this
  have hidx : ∀ x y (hx : x ∈ P) (hy : y ∈ P),
      P'[P.idxOf x]'(hi hx) = P'[P.idxOf y]'(hi hy) → x = y := by
    intro x y hx hy hxy
    have hxy' : P.idxOf x = P.idxOf y := (hnd'.getElem_inj_iff).1 hxy
    rw [← List.getElem_idxOf (hlt hx), ← List.getElem_idxOf (hlt hy)]
    simp only [hxy']
  have hnot : ∀ x y (hx : x ∈ P) (hy : y ∈ P),
      P'[P.idxOf x]'(hi hx) ≠ (kernel G').opp (P'[P.idxOf y]'(hi hy)) := by
    intro x y hx hy hxy
    have h1 := (hPo' _).1 (hxy ▸ List.getElem_mem (hi hx))
    rw [(kernel G').opp_opp] at h1
    exact h1 (List.getElem_mem _)
  have hinj : Function.Injective a := by
    intro h k hhk
    by_cases hh : h ∈ P <;> by_cases hk : k ∈ P
    · rw [hpos h hh, hpos k hk] at hhk
      exact hidx h k hh hk hhk
    · rw [hpos h hh, hneg k hk] at hhk
      exact absurd hhk (hnot _ _ hh (hin hk))
    · rw [hneg h hh, hpos k hk] at hhk
      exact absurd hhk.symm (hnot _ _ hk (hin hh))
    · rw [hneg h hh, hneg k hk] at hhk
      exact (kernel G).opp_injective (hidx _ _ (hin hh) (hin hk) ((kernel G').opp_injective hhk))
  have hopp : ∀ h, a ((kernel G).opp h) = (kernel G').opp (a h) := by
    intro h
    by_cases hh : h ∈ P
    · have hh' : (kernel G).opp h ∉ P := (hPo h).1 hh
      rw [hneg _ hh', hpos h hh]
      simp only [(kernel G).opp_opp]
    · rw [hpos _ (hin hh), hneg h hh, (kernel G').opp_opp]
  refine ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).2 ⟨hinj, hcard⟩),
    fun h => ?_, hopp, fun h => ?_⟩
  · show (kernel G').vtx (a h) = β ((kernel G).vtx h)
    by_cases hh : h ∈ P
    · rw [hpos h hh]
      exact (hmP h hh).1
    · rw [hneg h hh]
      show (kernel G').head _ = _
      rw [(hmP _ (hin hh)).2.1, head_opp]
  · show interior G' (a h) = (interior G h).map f
    by_cases hh : h ∈ P
    · rw [hpos h hh]
      exact (hmP h hh).2.2
    · rw [hneg h hh, interior_opp, (hmP _ (hin hh)).2.2, ← List.map_reverse, ← interior_opp,
        (kernel G).opp_opp]

/-- `RestoreSteps.restore_match` from the steps of the edge partition and of the keys of path lists
(`PieceSteps`) and from the partition of the vertices by a restoration (`RestoreSteps.nodup_mem`):
if an isomorphism `φ` carries the branch list `B` to `B'`, every restoration from `B` is carried
to every restoration from `B'` by some isomorphism. -/
theorem restore_match_of (hP : PieceSteps)
    (hC : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {B : List (KVert G)},
      (B.Nodup ∧ ∀ x, x ∈ B) → ∀ {τ : List (Fin n)}, IsRestoration G B τ →
        τ.Nodup ∧ ∀ v, v ∈ τ)
    (φ : G ≃g G') {B : List (KVert G)} {B' : List (KVert G')} (hB : B.Nodup ∧ ∀ x, x ∈ B)
    (hφ : B'.map Subtype.val = B.map (fun x => φ x.1)) {τ τ' : List (Fin n)}
    (h : IsRestoration G B τ) (h' : IsRestoration G' B' τ') : ∃ ψ : G ≃g G', τ' = τ.map ψ := by
  classical
  set β : KVert G ≃ KVert G' := (kernelIso φ).vmap with hβ
  have hβv : ∀ x, (β x).1 = φ x.1 := fun x => rfl
  have hBB : B' = B.map β :=
    List.map_injective_iff.2 Subtype.val_injective (by rw [hφ, List.map_map]; rfl)
  subst hBB
  have hB' : (B.map β).Nodup ∧ ∀ x, x ∈ B.map β := ⟨hB.1.map β.injective, fun x => by
    obtain ⟨y, rfl⟩ := β.surjective x
    exact List.mem_map_of_mem (hB.2 y)⟩
  obtain ⟨hnd, hall⟩ := hC hB h
  obtain ⟨hnd', hall'⟩ := hC hB' h'
  obtain ⟨f, hf⟩ := exists_perm_of_map_eq ⟨hnd, hall⟩ ⟨hnd', hall'⟩
  have hf0 := hf
  obtain ⟨tr, P, Lc, Lf, htr, hPl, hLc, hLf, rfl⟩ := h
  obtain ⟨tr', P', Lc', Lf', htr', hPl', hLc', hLf', rfl⟩ := h'
  have hFa := decoForest_acyclic G
  have hFa' := decoForest_acyclic G'
  -- trees with equal codes
  have hcode : ∀ {u u'}, u ∈ core G → u' ∈ core G' → decoCode G u = decoCode G' u' →
      (decoForest G).labelled (tr u) = (decoForest G').labelled (tr' u') := fun hu hu' hc =>
    (Forest.RForest.labelled_eq_iff hFa hFa' (htr _ hu) (htr' _ hu')).2 hc
  have hlenT : ∀ {u u'}, u ∈ core G → u' ∈ core G' → decoCode G u = decoCode G' u' →
      (tr u).length = (tr' u').length := fun hu hu' hc => by
    simpa [Forest.RForest.labelled] using congrArg List.length (hcode hu hu' hc)
  have hroot : ∀ {u u'}, u ∈ core G → u' ∈ core G' → (tr u).map f = tr' u' → f u = u' := by
    intro u u' hu hu' hm
    have h1 := ((htr u hu).nodup_mem hFa).2.2
    have h2 := ((htr' u' hu').nodup_mem hFa').2.2
    rw [← hm, List.head?_map, h1] at h2
    exact Option.some_injective _ h2
  -- keys of paths
  have hidxβ : ∀ x y, B.idxOf x = (B.map β).idxOf y → y = β x := by
    intro x y hxy
    have hx : B.idxOf x < B.length := List.idxOf_lt_length_iff.2 (hB.2 x)
    have hy : (B.map β).idxOf y < (B.map β).length := List.idxOf_lt_length_iff.2 (hB'.2 y)
    calc y = (B.map β)[(B.map β).idxOf y] := (List.getElem_idxOf hy).symm
      _ = (B.map β)[B.idxOf x]'(by simpa using hx) := by simp only [hxy]
      _ = β x := by rw [List.getElem_map, List.getElem_idxOf]
  have hkeyD : ∀ {h : KHalf G} {h' : KHalf G'}, pathKey G B h = pathKey G' (B.map β) h' →
      (kernel G').vtx h' = β ((kernel G).vtx h) ∧ (kernel G').head h' = β ((kernel G).head h) ∧
        List.Forall₂ (fun u u' => u ∈ core G ∧ u' ∈ core G' ∧ decoCode G u = decoCode G' u')
          (interior G h) (interior G' h') := by
    intro h h' hk
    simp only [pathKey, toLex_inj, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨hidxβ _ _ h1, hidxβ _ _ h2, ?_⟩
    have hw : word G h = word G' h' := Lists.shortlexKey_injective h3
    refine forall₂_imp_mem (forall₂_of_map_eq hw) fun u hu u' hu' hr => ?_
    have hu1 := ((interior_spec G h).2 u hu).1
    have hu1' := ((interior_spec G' h').2 u' hu').1
    exact ⟨hu1, hu1', decoCode_eq_of_coreRank_eq φ hu1 hu1' hr⟩
  have hPP : List.Forall₂ (fun h h' => pathKey G B h = pathKey G' (B.map β) h') P P' :=
    forall₂_of_map_eq (hP.pathList_map_pathKey φ hB hφ hPl hPl').symm
  have hlen3 : ∀ h h', pathKey G B h = pathKey G' (B.map β) h' →
      ((interior G h).map tr).flatten.length = ((interior G' h').map tr').flatten.length :=
    fun _ _ hk => length_flatten_eq_of_forall₂ (fun _ _ hc => hlenT hc.1 hc.2.1 hc.2.2)
      (hkeyD hk).2.2
  have hlen2 : ∀ x y : KVert G, x = y →
      (tr x.1).tail.length = (tr' (β y).1).tail.length := by
    rintro x _ rfl
    rw [List.length_tail, List.length_tail, hlenT (kVert_mem_core G x)
      ((mem_core_iso φ _).2 (kVert_mem_core G x)) (decoCode_iso φ x.1).symm]
    rfl
  -- splitting the restorations into blocks
  have l1 : (B.map Subtype.val).length = ((B.map β).map Subtype.val).length := by simp
  have l2 : (B.map fun b => (tr b.1).tail).flatten.length =
      ((B.map β).map fun b => (tr' b.1).tail).flatten.length := by
    rw [List.map_map]
    exact length_flatten_eq_of_forall₂ hlen2 (forall₂_eq_self B)
  have l3 := length_flatten_eq_of_forall₂ hlen3 hPP
  have l4 : Lc.length = Lc'.length := by
    rw [hLc.length_eq, hLc'.length_eq, card_eq_of_iso φ (mem_cycPart_iso φ)]
  simp only [List.append_assoc, List.map_append] at hf
  obtain ⟨e1, hf⟩ := List.append_inj hf (by rw [List.length_map, l1])
  obtain ⟨e2, hf⟩ := List.append_inj hf (by rw [List.length_map, l2])
  obtain ⟨e3, hf⟩ := List.append_inj hf (by rw [List.length_map, l3])
  obtain ⟨e4, e5⟩ := List.append_inj hf (by rw [List.length_map, l4])
  -- the branch vertices and their trees
  have hfB : ∀ x : KVert G, f x.1 = φ x.1 := by
    intro x
    rw [List.map_map, List.map_map] at e1
    exact List.map_inj_left.1 e1 x (hB.2 x)
  have hA2 : ∀ x : KVert G, (tr x.1).tail.map f = (tr' (φ x.1)).tail := by
    rw [List.map_map] at e2
    intro x
    obtain ⟨y, -, rfl, hy⟩ :=
      Forest.forall₂_exists_of_mem_left (forall₂_map_flatten hlen2 (forall₂_eq_self B) e2) (hB.2 x)
    exact hy
  have tmB : ∀ x : KVert G, x.1 ∈ core G ∧ f x.1 ∈ core G' ∧
      decoCode G x.1 = decoCode G' (f x.1) ∧ (tr x.1).map f = tr' (f x.1) := by
    intro x
    have hx := kVert_mem_core G x
    have hx' : φ x.1 ∈ core G' := (mem_core_iso φ _).2 hx
    rw [hfB x]
    refine ⟨hx, hx', (decoCode_iso φ x.1).symm, ?_⟩
    rw [eq_cons_tail_of_head? ((htr _ hx).nodup_mem hFa).2.2, List.map_cons, hfB x, hA2 x,
      ← eq_cons_tail_of_head? ((htr' _ hx').nodup_mem hFa').2.2]
  -- the paths and their trees
  have hPM : List.Forall₂ (fun h h' => ((kernel G').vtx h' = β ((kernel G).vtx h) ∧
      (kernel G').head h' = β ((kernel G).head h)) ∧
      List.Forall₂ (fun u u' => (u ∈ core G ∧ u' ∈ core G' ∧ decoCode G u = decoCode G' u') ∧
        (tr u).map f = tr' u') (interior G h) (interior G' h')) P P' := by
    refine List.Forall₂.imp (fun h h' hx => ?_) (forall₂_map_flatten hlen3 hPP e3)
    obtain ⟨h1, h2, h3⟩ := hkeyD hx.1
    exact ⟨⟨h1, h2⟩, forall₂_map_flatten (fun _ _ hc => hlenT hc.1 hc.2.1 hc.2.2) h3 hx.2⟩
  have tmP : ∀ h ∈ P, ∀ u ∈ interior G h, u ∈ core G ∧ f u ∈ core G' ∧
      decoCode G u = decoCode G' (f u) ∧ (tr u).map f = tr' (f u) := by
    intro h hh u hu
    obtain ⟨h', -, -, hin⟩ := Forest.forall₂_exists_of_mem_left hPM hh
    obtain ⟨u', -, hc, hm⟩ := Forest.forall₂_exists_of_mem_left hin hu
    obtain rfl := hroot hc.1 hc.2.1 hm
    exact ⟨hc.1, hc.2.1, hc.2.2, hm⟩
  have hm : List.Forall₂ (fun h h' => (kernel G').vtx h' = β ((kernel G).vtx h) ∧
      (kernel G').head h' = β ((kernel G).head h) ∧ interior G' h' = (interior G h).map f)
      P P' := by
    refine List.Forall₂.imp (fun h h' hx => ⟨hx.1.1, hx.1.2, ?_⟩) hPM
    exact (map_eq_of_forall₂
      (hx.2.imp fun u u' hu => hroot (u := u) (u' := u') hu.1.1 hu.1.2.1 hu.2)).symm
  obtain ⟨α, hvtx, hopp, hint⟩ := exists_arcEquiv hPl.2.1 hPl'.1 hPl'.2.1 β f
    (Fintype.card_congr (kernelIso φ).hmap) hm
  -- the parent pointers outside the pure cycles and the free trees
  have hpar : ∀ v, v ∉ cycPart G → v ∉ freePart G →
      (decoForest G').parent (f v) = ((decoForest G).parent v).map f := by
    intro v hvc hvf
    obtain ⟨u, ⟨huc, hfu, hcd, hmap⟩, hvu⟩ : ∃ u, (u ∈ core G ∧ f u ∈ core G' ∧
        decoCode G u = decoCode G' (f u) ∧ (tr u).map f = tr' (f u)) ∧ v ∈ tr u := by
      have hv := hall v
      simp only [List.mem_append] at hv
      rcases hv with (((hv | hv) | hv) | hv) | hv
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
        refine ⟨x.1, tmB x, ?_⟩
        rw [eq_cons_tail_of_head? ((htr _ (kVert_mem_core G x)).nodup_mem hFa).2.2]
        exact List.mem_cons_self
      · obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
        exact ⟨x.1, tmB x, List.mem_of_mem_tail hvl⟩
      · obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hl
        obtain ⟨l2, hl2, hvl2⟩ := List.mem_flatten.1 hvl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl2
        exact ⟨u, tmP h hh u hu, hvl2⟩
      · exact absurd ((hLc.mem_iff v).1 hv) hvc
      · exact absurd ((hLf.mem_iff v).1 hv) hvf
    have ht' := htr' (f u) hfu
    refine parent_map_of_labelled_eq hFa (htr u huc) ?_ ?_
      (decoForest_parent_of_mem_core G huc) (decoForest_parent_of_mem_core G' hfu) hvu
    · rw [hmap]
      exact (ht'.nodup_mem hFa').1
    · rw [hmap]
      exact hcode huc hfu hcd
  -- the pure cycles and the free trees
  have hcyc := hLc.map_mem_iff hLc' e4
  have hfree := hLf.map_mem_iff hLf' e5
  have hloc : ∀ a b, a ∈ cycPart G ∨ a ∈ freePart G → (G'.Adj (f a) (f b) ↔ G.Adj a b) := by
    rintro a b (ha | ha)
    · exact hLc.adj_iff_of_closed (fun _ => Necklace.Necklaces.canonRel_isCanonicalRel) φ
        (mem_cycPart_iso φ) hLc' e4 (fun _ _ h ha => cycPart_adj_closed G h ha)
        (fun _ _ h ha => cycPart_adj_closed G' h ha) ha b
    · exact hLf.adj_iff_of_closed (fun _ => Forest.freeForestCanonRel_isCanonicalRel) φ
        (mem_freePart_iso φ) hLf' e5 (fun _ _ h ha => freePart_adj_closed G h ha)
        (fun _ _ h ha => freePart_adj_closed G' h ha) ha b
  have hadj := hP.adj_iff_of_pieces f β (fun x => (hfB x).symm) α hvtx hopp hint hpar hcyc hfree
    hloc
  exact ⟨⟨f, fun {a b} => hadj a b⟩, hf0.symm⟩

/-- The steps of the restoration from the block of the pure cycles, the partition of the
vertices and the steps of the edge partition and of the keys of path lists. -/
theorem restoreSteps_of (hP : PieceSteps)
    (hcyc : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj],
      ∃ L, IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L)
    (hC : ∀ {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {B : List (KVert G)},
      (B.Nodup ∧ ∀ x, x ∈ B) → ∀ {τ : List (Fin n)}, IsRestoration G B τ →
        τ.Nodup ∧ ∀ v, v ∈ τ) : RestoreSteps :=
  ⟨hcyc, hC, restore_match_of hP hC⟩

end GraphLinear.Kernel
