import GraphLinear.Kernel.Restore

/-!
# The keys of admissible path lists

Two admissible path lists for one branch list have the same sequence of keys
(`IsPathList.map_pathKey_eq`): both contain one arc of every kernel edge, an arc between distinct
branch vertices is oriented by the branch list, and when both arcs of an edge are admissibly
oriented the edge is a loop whose two words have the same key, so that both arcs have the same
key. The keys therefore form the same multiset, and both lists are sorted. An isomorphism of
graphs carries admissible path lists to admissible path lists of the image branch list with the
same keys, hence two admissible path lists for branch lists matched by an isomorphism have the
same keys (`pathList_map_pathKey`, the field `PieceSteps.pathList_map_pathKey`).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- The position of an element in the image of a list under an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases hba : b = a
    · rw [hba, beq_self_eq_true, beq_self_eq_true]
    · rw [beq_false_of_ne (hf.ne hba), beq_false_of_ne hba]

variable {n : ℕ}

section OneGraph

variable (G : Graph n) [DecidableRel G.Adj]

variable {G} in
/-- When an arc lies in one admissible path list and its reverse in another, both arcs have the
same key: the edge is a loop (an edge between distinct vertices is read from the endpoint listed
first in both lists) and its two words have the same key. -/
theorem IsPathList.pathKey_opp {B : List (KVert G)} {P Q : List (KHalf G)}
    (hP : IsPathList G B P) (hQ : IsPathList G B Q) {h : KHalf G} (hh : h ∈ P)
    (ho : (kernel G).opp h ∈ Q) : pathKey G B ((kernel G).opp h) = pathKey G B h := by
  have hvo : (kernel G).vtx ((kernel G).opp h) = (kernel G).head h := rfl
  have hho : (kernel G).head ((kernel G).opp h) = (kernel G).vtx h := head_opp _ h
  have h1 := hP.2.2.1 h hh
  have h2 := hQ.2.2.1 _ ho
  rw [hvo, hho, (kernel G).opp_opp] at h2
  by_cases hl : (kernel G).vtx h = (kernel G).head h
  · have hw : wordKey G ((kernel G).opp h) = wordKey G h :=
      le_antisymm (h2.2 hl.symm) (h1.2 hl)
    simp only [pathKey, hvo, hho, hw, ← hl]
  · have a := h1.1 hl
    have b := h2.1 (Ne.symm hl)
    omega

variable {G} in
/-- Two admissible path lists for one branch list have the same sequence of keys. -/
theorem IsPathList.map_pathKey_eq {B : List (KVert G)} {P Q : List (KHalf G)}
    (hP : IsPathList G B P) (hQ : IsPathList G B Q) :
    P.map (pathKey G B) = Q.map (pathKey G B) := by
  classical
  let σ : KHalf G → KHalf G := fun h => if h ∈ Q then h else (kernel G).opp h
  have hoppQ : ∀ h, h ∉ Q → (kernel G).opp h ∈ Q := fun h hq => by
    by_contra hc
    exact hq ((hQ.2.1 h).2 hc)
  have hσQ : ∀ h, σ h ∈ Q := fun h => by
    by_cases hq : h ∈ Q
    · simp only [σ, hq, ↓reduceIte]
    · simp only [σ, hq, ↓reduceIte]
      exact hoppQ h hq
  have hkey : ∀ h ∈ P, pathKey G B (σ h) = pathKey G B h := fun h hh => by
    by_cases hq : h ∈ Q
    · simp only [σ, hq, ↓reduceIte]
    · simp only [σ, hq, ↓reduceIte]
      exact hP.pathKey_opp hQ hh (hoppQ h hq)
  have hinj : ∀ a ∈ P, ∀ b ∈ P, σ a = σ b → a = b := by
    intro a ha b hb hab
    have hna : (kernel G).opp a ∉ P := (hP.2.1 a).1 ha
    have hnb : (kernel G).opp b ∉ P := (hP.2.1 b).1 hb
    by_cases hqa : a ∈ Q <;> by_cases hqb : b ∈ Q <;> simp only [σ, hqa, hqb, ↓reduceIte] at hab
    · exact hab
    · exact absurd (hab ▸ ha) hnb
    · exact absurd (hab.symm ▸ hb) hna
    · exact (kernel G).opp_injective hab
  have hmem : ∀ k, k ∈ P.map σ ↔ k ∈ Q := fun k => by
    constructor
    · intro hk
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hk
      exact hσQ h
    · intro hk
      by_cases hp : k ∈ P
      · refine List.mem_map.2 ⟨k, hp, ?_⟩
        simp only [σ, hk, ↓reduceIte]
      · have hop : (kernel G).opp k ∈ P :=
          (hP.2.1 _).2 (by rw [(kernel G).opp_opp]; exact hp)
        refine List.mem_map.2 ⟨(kernel G).opp k, hop, ?_⟩
        have hnq : (kernel G).opp k ∉ Q := (hQ.2.1 k).1 hk
        simp only [σ, hnq, ↓reduceIte, (kernel G).opp_opp]
  have hperm : (P.map σ).Perm Q :=
    (List.perm_ext_iff_of_nodup (hP.1.map_on hinj) hQ.1).2 hmem
  have hPσ : P.map (pathKey G B) = (P.map σ).map (pathKey G B) := by
    rw [List.map_map]
    exact (List.map_congr_left fun h hh => hkey h hh).symm
  rw [hPσ]
  refine List.Perm.eq_of_pairwise' ?_ hQ.2.2.2 (hperm.map _)
  rw [← hPσ]
  exact hP.2.2.2

end OneGraph

section Iso

variable {G G' : Graph n} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G')

/-- A branch list of `G'` matched with a branch list of `G` by `φ` is its image under the
isomorphism of the kernels. -/
theorem eq_map_kernelIso_of_map_val {B : List (KVert G)} {B' : List (KVert G')}
    (hφ : B'.map Subtype.val = B.map (fun x => φ x.1)) : B' = B.map (kernelIso φ).vmap := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  rw [hφ, List.map_map]
  rfl

/-- The keys of the arcs are invariant. -/
theorem pathKey_iso (B : List (KVert G)) (h : KHalf G) :
    pathKey G' (B.map (kernelIso φ).vmap) ((kernelIso φ).hmap h) = pathKey G B h := by
  simp only [pathKey, (kernelIso φ).vtx_hmap, (kernelIso φ).head_hmap,
    idxOf_map_of_injective (kernelIso φ).vmap.injective, wordKey, word_iso]

/-- The isomorphism carries admissible path lists to admissible path lists. -/
theorem IsPathList.map_iso {B : List (KVert G)} {P : List (KHalf G)} (hP : IsPathList G B P) :
    IsPathList G' (B.map (kernelIso φ).vmap) (P.map (kernelIso φ).hmap) := by
  set ψ := kernelIso φ
  obtain ⟨hnd, hopp, hor, hsort⟩ := hP
  have hw : ∀ k, wordKey G' (ψ.hmap k) = wordKey G k := fun k => by
    rw [wordKey, wordKey, word_iso]
  refine ⟨hnd.map ψ.hmap.injective, fun k => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := ψ.hmap.surjective k
    rw [ψ.opp_hmap, List.mem_map_of_injective ψ.hmap.injective,
      List.mem_map_of_injective ψ.hmap.injective]
    exact hopp h
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hk
    rw [ψ.vtx_hmap, ψ.head_hmap, ψ.vmap.injective.ne_iff, ψ.vmap.apply_eq_iff_eq, ψ.opp_hmap,
      hw, hw, idxOf_map_of_injective ψ.vmap.injective, idxOf_map_of_injective ψ.vmap.injective]
    exact hor h hh
  · rw [List.map_map]
    convert hsort using 1
    exact List.map_congr_left fun h _ => pathKey_iso φ B h

end Iso

/-- `PieceSteps.pathList_map_pathKey`: along an isomorphism that matches the branch lists, two
admissible path lists have the same sequence of keys. -/
theorem pathList_map_pathKey {n : ℕ} {G G' : Graph n} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (φ : G ≃g G') {B : List (KVert G)} {B' : List (KVert G')}
    (_hB : B.Nodup ∧ ∀ x, x ∈ B) (hφ : B'.map Subtype.val = B.map (fun x => φ x.1))
    {P : List (KHalf G)} {P' : List (KHalf G')} (hP : IsPathList G B P)
    (hP' : IsPathList G' B' P') : P'.map (pathKey G' B') = P.map (pathKey G B) := by
  obtain rfl := eq_map_kernelIso_of_map_val φ hφ
  rw [hP'.map_pathKey_eq (hP.map_iso φ), List.map_map]
  exact List.map_congr_left fun h _ => pathKey_iso φ B h

end GraphLinear.Kernel
