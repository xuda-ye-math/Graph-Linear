import GraphLinear.Kernel.Decomposition
import GraphLinear.Kernel.Words
import Mathlib.Data.List.GetD

/-!
# The vertex map along matched suppressed paths

Let `α` be a permutation of the kernel arcs that commutes with the reversal and keeps the words
(`kernel prop::completion`, the extension argument), and `β` a permutation of the kernel vertices.
The vertex map `extMap β α` is `β` on the kernel vertices, sends the internal vertex at position
`i` of the suppressed path of `h` to the internal vertex at position `i` of the suppressed path of
`α h` (well defined, since a vertex lies on the paths of `h` and of its reverse only, read in
opposite directions), and fixes all other vertices. It is injective, carries every suppressed path
onto the matched one position by position, and keeps the depth-`0` ranks of the internal vertices.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-! ### Kinds of vertices -/

/-- Internal vertices of suppressed paths lie in the core. -/
theorem mem_core_of_mem_interior {v : Fin n} {h : KHalf G} (hv : v ∈ interior G h) :
    v ∈ core G :=
  ((interior_spec G h).2 v hv).1

/-- Internal vertices of suppressed paths are not kernel vertices. -/
theorem not_kept_of_mem_interior {v : Fin n} {h : KHalf G} (hv : v ∈ interior G h) :
    ¬ (coreHE G).Kept v := by
  intro hk
  have h3 := (mem_branchSet_iff G).1 ((kept_iff_mem_branchSet G v).1 hk)
  have h2 := ((interior_spec G h).2 v hv).2.1
  omega

/-- Vertices of pure cycles are not kernel vertices. -/
theorem not_kept_of_isCycleVertex {v : Fin n} (hv : IsCycleVertex G v) : ¬ (coreHE G).Kept v := by
  intro hk
  have h3 := (mem_branchSet_iff G).1 ((kept_iff_mem_branchSet G v).1 hk)
  have h2 := hv.coreDeg_eq G
  omega

/-- Vertices of pure cycles are not internal vertices of suppressed paths. -/
theorem notMem_interior_of_isCycleVertex {v : Fin n} (hv : IsCycleVertex G v) (h : KHalf G) :
    v ∉ interior G h := fun hi => ((interior_spec G h).2 v hi).2.2 hv

/-- Arcs with equal words have suppressed paths of equal lengths. -/
theorem length_interior_eq_of_word_eq {h h' : KHalf G} (hw : word G h' = word G h) :
    (interior G h').length = (interior G h).length := by
  have hl := congrArg List.length hw
  simpa only [word, List.length_map] using hl

/-- Core vertices with equal depth-`0` ranks have equal codes. -/
theorem code_eq_of_coreRank_eq {v w : Fin n} (hv : v ∈ core G) (hw : w ∈ core G)
    (h : coreRank G v = coreRank G w) : (decoForest G).code v = (decoForest G).code w :=
  (Rank.rankIn_inj (mem_image_of_mem (decoCode G) hv) (mem_image_of_mem (decoCode G) hw)).1 h

/-! ### The vertex map on the suppressed paths -/

section PathMap

variable {G}

/-- The image of a vertex of the suppressed path of `h` under a matching `α` of the arcs: the
vertex at the same position on the suppressed path of `α h`. -/
noncomputable def pathImage (α : Equiv.Perm (KHalf G)) (h : KHalf G) (v : Fin n) : Fin n :=
  (interior G (α h)).getD ((interior G h).idxOf v) v

variable {α : Equiv.Perm (KHalf G)}

/-- The vertex at position `i` is mapped to the vertex at position `i`. -/
theorem pathImage_getElem (hword : ∀ h, word G (α h) = word G h) (h : KHalf G) {i : ℕ}
    (hi : i < (interior G h).length) :
    pathImage α h (interior G h)[i] = (interior G (α h))[i]'(by
      rw [length_interior_eq_of_word_eq G (hword h)]
      exact hi) := by
  unfold pathImage
  rw [(interior_spec G h).1.idxOf_getElem, List.getD_eq_getElem]

/-- The image does not depend on the direction of the arc. -/
theorem pathImage_opp (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) {h : KHalf G} {v : Fin n}
    (hv : v ∈ interior G h) : pathImage α ((kernel G).opp h) v = pathImage α h v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen := length_interior_eq_of_word_eq G (hword h)
  have hlo : ((interior G ((kernel G).opp h))).length = (interior G h).length := by
    rw [interior_opp, List.length_reverse]
  have hj : (interior G h).length - 1 - i < (interior G ((kernel G).opp h)).length := by
    rw [hlo]
    omega
  have hv' : (interior G h)[i] = (interior G ((kernel G).opp h))[(interior G h).length - 1 - i] :=
    by
    simp only [interior_opp, List.getElem_reverse]
    congr 1
    omega
  calc pathImage α ((kernel G).opp h) (interior G h)[i]
      = pathImage α ((kernel G).opp h)
          (interior G ((kernel G).opp h))[(interior G h).length - 1 - i] := by rw [hv']
    _ = (interior G (α ((kernel G).opp h)))[(interior G h).length - 1 - i]'(by
          rw [length_interior_eq_of_word_eq G (hword _)]
          exact hj) := pathImage_getElem hword _ hj
    _ = (interior G (α h))[i] := by
          simp only [hopp, interior_opp, List.getElem_reverse]
          congr 1
          omega
    _ = pathImage α h (interior G h)[i] := (pathImage_getElem hword h hi).symm

/-- The image of a vertex of the suppressed path of `h` lies on the suppressed path of `α h`. -/
theorem pathImage_mem (hword : ∀ h, word G (α h) = word G h) {h : KHalf G} {v : Fin n}
    (hv : v ∈ interior G h) : pathImage α h v ∈ interior G (α h) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [pathImage_getElem hword h hi]
  exact List.getElem_mem _

open scoped Classical in
/-- The vertex map of the extension argument: `β` on the kernel vertices, the vertex at the same
position on the matched suppressed path for an internal vertex, the identity elsewhere. -/
noncomputable def extMap (β : Equiv.Perm (KVert G)) (α : Equiv.Perm (KHalf G)) (v : Fin n) :
    Fin n :=
  if hk : (coreHE G).Kept v then (β ⟨v, hk⟩).1 else
    if hv : ∃ h, v ∈ interior G h then pathImage α (Classical.choose hv) v else v

variable {β : Equiv.Perm (KVert G)}

/-- On the kernel vertices the vertex map is `β`. -/
theorem extMap_kept (x : KVert G) : extMap β α x.1 = (β x).1 := by
  unfold extMap
  rw [dite_eq_left x.2]

/-- On the suppressed path of `h` the vertex map is the image along `h`, whichever of the two
arcs of the kernel edge is used. -/
theorem extMap_interior (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) {h : KHalf G} {v : Fin n}
    (hv : v ∈ interior G h) : extMap β α v = pathImage α h v := by
  classical
  unfold extMap
  rw [dite_eq_right (not_kept_of_mem_interior G hv), dite_eq_left ⟨h, hv⟩]
  have key : ∀ c, v ∈ interior G c → pathImage α c v = pathImage α h v := by
    intro c hc
    rcases interior_unique G hc hv with h1 | h1
    · rw [h1]
    · rw [h1, pathImage_opp hopp hword hc]
  exact key _ (Classical.choose_spec (⟨h, hv⟩ : ∃ h, v ∈ interior G h))

/-- The vertex map fixes the vertices that are neither kernel vertices nor internal vertices of
suppressed paths. -/
theorem extMap_of_not {v : Fin n} (hk : ¬ (coreHE G).Kept v) (hv : ∀ h, v ∉ interior G h) :
    extMap β α v = v := by
  classical
  unfold extMap
  rw [dite_eq_right hk, dite_eq_right fun ⟨h, hh⟩ => hv h hh]

/-- The vertex map carries every suppressed path onto the matched one, position by position. -/
theorem map_extMap_interior (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) (h : KHalf G) :
    (interior G h).map (extMap β α) = interior G (α h) := by
  refine List.ext_getElem (by rw [List.length_map, length_interior_eq_of_word_eq G (hword h)])
    fun i h1 h2 => ?_
  rw [List.getElem_map, extMap_interior hopp hword (List.getElem_mem _),
    pathImage_getElem hword h]

/-- The vertex map keeps the depth-`0` ranks of the internal vertices. -/
theorem coreRank_extMap (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) {h : KHalf G} {v : Fin n}
    (hv : v ∈ interior G h) : coreRank G (extMap β α v) = coreRank G v := by
  have hw := hword h
  rw [word, word, ← map_extMap_interior (β := β) hopp hword h, List.map_map] at hw
  exact List.map_inj_left.1 hw v hv

/-- The vertex map is injective. -/
theorem extMap_injective (hopp : ∀ h, α ((kernel G).opp h) = (kernel G).opp (α h))
    (hword : ∀ h, word G (α h) = word G h) : Function.Injective (extMap β α) := by
  have hnk : ∀ v, ¬ (coreHE G).Kept v → ¬ (coreHE G).Kept (extMap β α v) := by
    intro v hk
    by_cases hi : ∃ h, v ∈ interior G h
    · obtain ⟨h, hh⟩ := hi
      rw [extMap_interior hopp hword hh]
      exact not_kept_of_mem_interior G (pathImage_mem hword hh)
    · rw [extMap_of_not hk fun h hh => hi ⟨h, hh⟩]
      exact hk
  have hsame : ∀ {h : KHalf G} {v w : Fin n}, v ∈ interior G h → w ∈ interior G h →
      extMap β α v = extMap β α w → v = w := by
    intro h v w hv hw hvw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    rw [extMap_interior hopp hword hv, extMap_interior hopp hword hw, pathImage_getElem hword,
      pathImage_getElem hword] at hvw
    have hij := ((interior_spec G (α h)).1.getElem_inj_iff).1 hvw
    simp only [hij]
  have hpath : ∀ {h : KHalf G} {v w : Fin n}, v ∈ interior G h → ¬ (coreHE G).Kept w →
      extMap β α v = extMap β α w → v = w := by
    intro h v w hv hkw hvw
    have hmem : extMap β α w ∈ interior G (α h) := by
      rw [← hvw, extMap_interior hopp hword hv]
      exact pathImage_mem hword hv
    by_cases hi : ∃ h', w ∈ interior G h'
    · obtain ⟨h', hh'⟩ := hi
      have hmem' : extMap β α w ∈ interior G (α h') := by
        rw [extMap_interior hopp hword hh']
        exact pathImage_mem hword hh'
      have hw : w ∈ interior G h := by
        rcases interior_unique G hmem hmem' with e | e
        · rw [α.injective e] at hh'
          exact hh'
        · rw [← hopp, α.injective.eq_iff] at e
          rw [e, interior_opp, List.mem_reverse] at hh'
          exact hh'
      exact hsame hv hw hvw
    · rw [extMap_of_not hkw fun h' hh' => hi ⟨h', hh'⟩] at hmem
      exact absurd ⟨α h, hmem⟩ hi
  intro v w hvw
  by_cases hkv : (coreHE G).Kept v
  · by_cases hkw : (coreHE G).Kept w
    · have e := hvw
      rw [show v = (⟨v, hkv⟩ : KVert G).1 from rfl, show w = (⟨w, hkw⟩ : KVert G).1 from rfl,
        extMap_kept, extMap_kept] at e
      exact congrArg Subtype.val (β.injective (Subtype.ext e))
    · have e := hvw
      rw [show v = (⟨v, hkv⟩ : KVert G).1 from rfl, extMap_kept] at e
      exact absurd (e ▸ (β ⟨v, hkv⟩).2) (hnk w hkw)
  · by_cases hkw : (coreHE G).Kept w
    · have e := hvw.symm
      rw [show w = (⟨w, hkw⟩ : KVert G).1 from rfl, extMap_kept] at e
      exact absurd (e ▸ (β ⟨w, hkw⟩).2) (hnk v hkv)
    · by_cases hiv : ∃ h, v ∈ interior G h
      · obtain ⟨h, hh⟩ := hiv
        exact hpath hh hkw hvw
      · by_cases hiw : ∃ h, w ∈ interior G h
        · obtain ⟨h, hh⟩ := hiw
          exact (hpath hh hkv hvw.symm).symm
        · rwa [extMap_of_not hkv fun h hh => hiv ⟨h, hh⟩,
            extMap_of_not hkw fun h hh => hiw ⟨h, hh⟩] at hvw

end PathMap

end GraphLinear.Kernel
