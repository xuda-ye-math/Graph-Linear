import GraphLinear.Forest.RootPerm
import GraphLinear.Kernel.ArcMatch
import GraphLinear.Kernel.ExtendRecords
import GraphLinear.Kernel.Output
import GraphLinear.Kernel.Parts
import GraphLinear.Kernel.PathMap

/-!
# The extension argument

`kernel prop::completion`, the extension argument in two-graph form (`ExtendSteps`): a matching
of the vertices of `Q` that keeps the vertex colours and the pair colours of the small relation
extends to an isomorphism that agrees with a given isomorphism on the named vertices. Replacing
the second graph by the first along the given isomorphism, the matching becomes a permutation `β`
of the kernel vertices that fixes the named vertices and keeps the depth-`0` ranks and the records
of the ordered pairs `(x, y)` with `x ∈ Q` or `y ∉ Q` (`exists_recordPerm`). The arcs are matched
over `β` with equal words (`exists_arcMatch`), the internal vertices of the suppressed paths
position by position (`extMap`), the trees attached to the core by equal codes
(`exists_perm_extend_roots`), and the pure cycles and the free trees are fixed; by the edge
partition (`PieceSteps.adj_iff_of_pieces`) this is an automorphism.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-! ### One graph -/

section Aut

variable {G}

/-- The extension to an automorphism (`kernel prop::completion`, the extension argument, with the
edge partition `PieceSteps`): a permutation `β` of the kernel vertices that keeps the depth-`0`
ranks, together with a matching `α` of the arcs over `β` that commutes with the reversal and keeps
the words, extends to an automorphism of `G` that agrees with `β` on the kernel vertices. The
internal vertices of the suppressed paths are mapped position by position, the trees attached to
the core by equal codes, and the pure cycles and the free trees are fixed. -/
theorem exists_aut_of_arcMatch (hP : PieceSteps) (β : Equiv.Perm (KVert G))
    (hβ : ∀ x, coreRank G (β x).1 = coreRank G x.1) (α : Equiv.Perm (KHalf G))
    (hvtx : ∀ h, (kernel G).vtx (α h) = β ((kernel G).vtx h))
    (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) : ∃ ψ : G ≃g G, ∀ x, ψ x.1 = (β x).1 := by
  set ρ := extMap β α with hρdef
  have hroots := decoForest_roots G
  have hfixρ : ∀ v, v ∉ core G ∨ IsCycleVertex G v → ρ v = v := by
    intro v hv
    refine extMap_of_not (fun hk => ?_) fun h hh => ?_
    · rcases hv with hv | hv
      · exact hv (kVert_mem_core G ⟨v, hk⟩)
      · exact not_kept_of_isCycleVertex G hv hk
    · rcases hv with hv | hv
      · exact hv (mem_core_of_mem_interior G hh)
      · exact notMem_interior_of_isCycleVertex G hv h hh
  have hcases : ∀ v, (∃ x : KVert G, x.1 = v) ∨ (∃ h, v ∈ interior G h) ∨
      (¬ (coreHE G).Kept v ∧ ∀ h, v ∉ interior G h) := by
    intro v
    by_cases hk : (coreHE G).Kept v
    · exact Or.inl ⟨⟨v, hk⟩, rfl⟩
    · by_cases hi : ∃ h, v ∈ interior G h
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr ⟨hk, fun h hh => hi ⟨h, hh⟩⟩)
  have hρroot : ∀ r ∈ (decoForest G).roots, ρ r ∈ (decoForest G).roots := by
    intro r hr
    rw [hroots] at hr ⊢
    rcases hcases r with ⟨x, rfl⟩ | ⟨h, hh⟩ | ⟨hk, hi⟩
    · rw [hρdef, extMap_kept]
      exact mem_union_left _ (kVert_mem_core G _)
    · rw [hρdef, extMap_interior hopp hword hh]
      exact mem_union_left _ (mem_core_of_mem_interior G (pathImage_mem hword hh))
    · rw [hρdef, extMap_of_not hk hi]
      exact hr
  have hcode : ∀ r ∈ (decoForest G).roots, (decoForest G).code (ρ r) = (decoForest G).code r := by
    intro r _
    rcases hcases r with ⟨x, rfl⟩ | ⟨h, hh⟩ | ⟨hk, hi⟩
    · rw [hρdef, extMap_kept]
      exact code_eq_of_coreRank_eq G (kVert_mem_core G _) (kVert_mem_core G _) (hβ x)
    · have hm := pathImage_mem hword hh
      rw [hρdef, extMap_interior hopp hword hh]
      refine code_eq_of_coreRank_eq G (mem_core_of_mem_interior G hm)
        (mem_core_of_mem_interior G hh) ?_
      rw [← extMap_interior (β := β) hopp hword hh]
      exact coreRank_extMap hopp hword hh
    · rw [hρdef, extMap_of_not hk hi]
  obtain ⟨σ, hpar, hσroot, hσfix⟩ := Forest.RForest.exists_perm_extend_roots
    (decoForest_acyclic G) ρ hρroot (extMap_injective hopp hword).injOn hcode
  have hσcore : ∀ v ∈ core G, σ v = ρ v := fun v hv =>
    hσroot v (by rw [hroots]; exact mem_union_left _ hv)
  have hfix : ∀ v, v ∈ cycPart G ∨ v ∈ freePart G → σ v = v := by
    rintro v (hv | hv)
    · by_cases hc : v ∈ core G
      · have hcyc := isCycleVertex_of_mem_cycPart hc hv
        exact hσfix v (by rw [hroots]; exact mem_union_left _ hc) (hfixρ v (Or.inr hcyc)) v
          (Forest.RForest.mem_desc_self v)
      · obtain ⟨c, hcc, hatt⟩ := exists_isCycleVertex_of_mem_cycPart hc hv
        exact hσfix c (by rw [hroots]; exact mem_union_left _ hcc.1) (hfixρ c (Or.inr hcc)) v
          ((mem_desc_decoForest G hcc.1 v).2 (Or.inr hatt))
    · have hnc : v ∉ core G := ((mem_freePart G).1 hv).1
      exact hσfix v (by rw [hroots]; exact mem_union_right _ hv) (hfixρ v (Or.inl hnc)) v
        (Forest.RForest.mem_desc_self v)
  have hfix' : ∀ v, σ v ∈ cycPart G ∨ σ v ∈ freePart G → σ v = v := fun v hv =>
    σ.injective (hfix (σ v) hv)
  have hX : ∀ a b, a ∈ cycPart G ∨ a ∈ freePart G → G.Adj a b → b ∈ cycPart G ∨ b ∈ freePart G :=
    by
    rintro a b (ha | ha) hab
    · exact Or.inl (mem_cycPart_of_adj ha hab)
    · exact Or.inr (mem_freePart_of_adj ha hab)
  have hadj := hP.adj_iff_of_pieces σ β
    (fun x => by rw [hσcore x.1 (kVert_mem_core G x), hρdef, extMap_kept]) α hvtx hopp
    (fun h => by
      rw [← map_extMap_interior (β := β) hopp hword h]
      exact List.map_congr_left fun v hv => (hσcore v (mem_core_of_mem_interior G hv)).symm)
    (fun v _ _ => hpar v)
    (fun v => ⟨fun h => by rwa [hfix' v (Or.inl h)] at h, fun h => by rwa [hfix v (Or.inl h)]⟩)
    (fun v => ⟨fun h => by rwa [hfix' v (Or.inr h)] at h, fun h => by rwa [hfix v (Or.inr h)]⟩)
    (fun a b ha => by
      rw [hfix a ha]
      refine ⟨fun hab => ?_, fun hab => ?_⟩
      · rwa [hfix' b (hX a (σ b) ha hab)] at hab
      · rwa [hfix b (hX a b ha hab)])
  refine ⟨⟨σ, fun {a b} => hadj a b⟩, fun x => ?_⟩
  show σ x.1 = (β x).1
  rw [hσcore x.1 (kVert_mem_core G x), hρdef, extMap_kept]

/-- The extension argument on one graph: two enumerations of `Q` with the same data of the small
relation differ by an automorphism that fixes the named vertices. -/
theorem extend_auto (hP : PieceSteps) {ℓ : ℕ} {LQ LQ' : List (KVert G)}
    (hQ : LQ.Nodup ∧ ∀ x, x ∈ LQ ↔ x ∈ ambiguousSet G ℓ)
    (hQ' : LQ'.Nodup ∧ ∀ x, x ∈ LQ' ↔ x ∈ ambiguousSet G ℓ)
    (hq : qAlong G ℓ LQ = qAlong G ℓ LQ') :
    ∃ ψ : G ≃g G, (∀ x ∈ named G ℓ, ψ x.1 = x.1) ∧ LQ'.map Subtype.val = LQ.map fun x => ψ x.1 :=
  by
  obtain ⟨β, hβL, hβn, hβr, hβrec⟩ := exists_recordPerm G hQ hQ' hq
  let pri : KVert G → KVert G → Prop := fun x y =>
    (x ∈ ambiguousSet G ℓ ∧ y ∉ ambiguousSet G ℓ) ∨
      ((x ∈ ambiguousSet G ℓ ↔ y ∈ ambiguousSet G ℓ) ∧ x.1 < y.1)
  have hpri : ∀ x y, x ≠ y → (pri y x ↔ ¬ pri x y) := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    simp only [pri]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hnlt := not_lt.2 hlt.le
      tauto
    · have hnlt := not_lt.2 hlt.le
      tauto
  have hrec : ∀ x y, x = y ∨ pri x y → recordList G (β x) (β y) = recordList G x y := by
    rintro x y (rfl | hp)
    · exact hβrec x x (em _)
    · refine hβrec x y ?_
      rcases hp with ⟨hx, -⟩ | ⟨hxy, -⟩
      · exact Or.inl hx
      · by_cases hx : x ∈ ambiguousSet G ℓ
        · exact Or.inl hx
        · exact Or.inr fun hy => hx (hxy.2 hy)
  obtain ⟨α, hvtx, hopp, hword⟩ := exists_arcMatch G β pri hpri hrec
  obtain ⟨ψ, hψ⟩ := exists_aut_of_arcMatch hP β hβr α hvtx hopp hword
  refine ⟨ψ, fun x hx => by rw [hψ, hβn x hx], ?_⟩
  rw [hβL, List.map_map]
  exact List.map_congr_left fun x _ => (hψ x).symm

end Aut

/-! ### Two graphs -/

/-- The extension argument of `kernel prop::completion` in two-graph form, from the edge
partition: a matching of the vertices of `Q` of two isomorphic graphs that keeps the vertex
colours and the pair colours of the small relation extends to an isomorphism that agrees with the
given isomorphism `e` on the named vertices. -/
theorem extend_match_of (hP : PieceSteps) {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') {ℓ : ℕ} {LQ : List (KVert G)} {LQ' : List (KVert G')}
    (hQ : LQ.Nodup ∧ ∀ x, x ∈ LQ ↔ x ∈ ambiguousSet G ℓ)
    (hQ' : LQ'.Nodup ∧ ∀ x, x ∈ LQ' ↔ x ∈ ambiguousSet G' ℓ)
    (hq : qAlong G ℓ LQ = qAlong G' ℓ LQ') :
    ∃ φ : G ≃g G', (∀ x ∈ named G ℓ, φ x.1 = e x.1) ∧
      LQ'.map Subtype.val = LQ.map fun x => φ x.1 := by
  set κ := (kernelIso e.symm).vmap with hκ
  have hQ'' : (LQ'.map κ).Nodup ∧ ∀ x, x ∈ LQ'.map κ ↔ x ∈ ambiguousSet G ℓ := by
    refine ⟨hQ'.1.map κ.injective, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := κ.surjective x
    rw [List.mem_map_of_injective κ.injective, hQ'.2, hκ, mem_ambiguousSet_iso]
  have hq'' : qAlong G ℓ LQ = qAlong G ℓ (LQ'.map κ) := by
    rw [hq]
    refine Prod.ext ?_ ?_
    · show LQ'.map (qRank G' ℓ) = (LQ'.map κ).map (qRank G ℓ)
      rw [List.map_map]
      exact List.map_congr_left fun y _ => (qRank_iso e.symm ℓ y).symm
    · show LQ'.map (fun x => LQ'.map (recordRank G' x)) =
        (LQ'.map κ).map fun x => (LQ'.map κ).map (recordRank G x)
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      rw [Function.comp_apply, List.map_map]
      exact List.map_congr_left fun z _ => (recordRank_iso e.symm y z).symm
  obtain ⟨ψ, hψn, hψL⟩ := extend_auto hP hQ hQ'' hq''
  refine ⟨ψ.trans e, fun x hx => ?_, ?_⟩
  · show e (ψ x.1) = e x.1
    rw [hψn x hx]
  · have h1 : LQ'.map Subtype.val = ((LQ'.map κ).map Subtype.val).map e := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      simp [hκ]
    rw [h1, hψL, List.map_map]
    rfl

/-- The extension steps hold given the edge partition. -/
theorem extendSteps_of (hP : PieceSteps) : ExtendSteps :=
  ⟨extend_match_of hP⟩

end GraphLinear.Kernel
