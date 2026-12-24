import GraphLinear.Kernel.Deco
import GraphLinear.Kernel.Invariance
import GraphLinear.Lists.Shortlex

/-!
# The words of the kernel arcs

`kernel prop::completion` step 2: the word of a kernel arc is the list of the depth-`0` ranks of
the internal vertices of its suppressed path, read from its tail; the reverse arc reads the
reversed word. Words are ordered by length, then lexicographically (records lem::lists). Every arc
between distinct branch vertices is stored, and one of the two arcs of every loop; the stored
word of a loop is the smaller of its two words, and both arcs of a loop have the same stored word.
The rank of a word among the stored words separates stored words. Words, stored words and their
ranks are invariant.
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The word of a kernel arc: the depth-`0` ranks of the internal vertices of its suppressed path,
read from its tail (empty for a direct edge). -/
noncomputable def word (h : KHalf G) : List ℕ := (interior G h).map (coreRank G)

/-- The key of a word in the order of records lem::lists: length first, then lexicographic. -/
noncomputable def wordKey (h : KHalf G) : ℕ ×ₗ List ℕ := Lists.shortlexKey (word G h)

/-- The reverse arc reads the reversed word. -/
theorem word_opp (h : KHalf G) : word G ((kernel G).opp h) = (word G h).reverse := by
  rw [word, word, interior_opp, List.map_reverse]

/-- The stored arcs: every arc between distinct branch vertices, and one of the two arcs of every
loop (the one whose first dart ends at the smaller vertex). -/
def IsStored (h : KHalf G) : Prop :=
  (kernel G).vtx h ≠ (kernel G).head h ∨ h.1.toProd.2 < ((kernel G).opp h).1.toProd.2

/-- The stored word of an arc: its word, or for a loop the smaller of its two words
(`kernel prop::completion` step 2: the smaller direction of a returning path). -/
noncomputable def storedWord (h : KHalf G) : List ℕ :=
  if (kernel G).vtx h = (kernel G).head h ∧ wordKey G ((kernel G).opp h) < wordKey G h then
    word G ((kernel G).opp h) else word G h

/-- The rank of a word among the stored words of all arcs, in the order of records
lem::lists. -/
noncomputable def wordRank (w : List ℕ) : ℕ :=
  Rank.rankIn (univ.image fun h : KHalf G => Lists.shortlexKey (storedWord G h))
    (Lists.shortlexKey w)

/-- Between distinct vertices every arc is stored. -/
theorem isStored_of_ne {h : KHalf G} (hne : (kernel G).vtx h ≠ (kernel G).head h) :
    IsStored G h :=
  Or.inl hne

/-- Of the two arcs of a loop exactly one is stored: the two darts leave the same vertex and
differ, so their second vertices differ. -/
theorem isStored_opp_iff {h : KHalf G} (hl : (kernel G).vtx h = (kernel G).head h) :
    IsStored G ((kernel G).opp h) ↔ ¬ IsStored G h := by
  have hl' : (kernel G).vtx ((kernel G).opp h) = (kernel G).head ((kernel G).opp h) := by
    rw [head_opp]
    exact hl.symm
  have hfst : ((kernel G).opp h).1.toProd.1 = h.1.toProd.1 := by
    have : ((kernel G).vtx ((kernel G).opp h)).1 = ((kernel G).vtx h).1 := by
      rw [show (kernel G).vtx ((kernel G).opp h) = (kernel G).head h from rfl, ← hl]
    exact this
  have hsnd : h.1.toProd.2 ≠ ((kernel G).opp h).1.toProd.2 := fun hs =>
    (kernel G).opp_ne h (Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hs.symm)))
  unfold IsStored
  rw [(kernel G).opp_opp]
  simp only [hl, hl', ne_eq, not_true_eq_false, false_or, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (Ne.symm hsnd)⟩

/-- Both arcs of a loop have the same stored word. -/
theorem storedWord_opp_of_loop {h : KHalf G} (hl : (kernel G).vtx h = (kernel G).head h) :
    storedWord G ((kernel G).opp h) = storedWord G h := by
  have hl' : (kernel G).vtx ((kernel G).opp h) = (kernel G).head ((kernel G).opp h) := by
    rw [head_opp]
    exact hl.symm
  unfold storedWord
  rw [(kernel G).opp_opp]
  rcases lt_trichotomy (wordKey G h) (wordKey G ((kernel G).opp h)) with hlt | heq | hgt
  · rw [ite_eq_left ⟨hl', hlt⟩, ite_eq_right fun h' => lt_asymm hlt h'.2]
  · rw [ite_eq_right fun h' => (ne_of_lt h'.2) heq,
      ite_eq_right fun h' => (ne_of_lt h'.2) heq.symm]
    exact (Lists.shortlexKey_injective heq).symm
  · rw [ite_eq_right fun h' => lt_asymm hgt h'.2, ite_eq_left ⟨hl, hgt⟩]

open scoped Classical in
/-- At a vertex the stored words of all loop arcs form twice the multiset of the stored words of
the stored loop arcs. -/
theorem storedWords_add_self (x : KVert G) :
    (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ IsStored G h).val.map (storedWord G) +
      (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ IsStored G h).val.map (storedWord G) =
    (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x).val.map (storedWord G) := by
  set F := univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = x with hF
  have hmemF : ∀ h, h ∈ F ↔ (kernel G).vtx h = x ∧ (kernel G).head h = x := fun h => by
    simp [hF]
  have hS : (univ.filter fun h : KHalf G =>
      (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ IsStored G h) = F.filter (IsStored G) := by
    ext h
    rw [mem_filter, mem_filter, hmemF]
    simp [and_assoc]
  let oppE : KHalf G ≃ KHalf G :=
    ⟨(kernel G).opp, (kernel G).opp, (kernel G).opp_opp, (kernel G).opp_opp⟩
  have hU : F.filter (fun h => ¬ IsStored G h) = (F.filter (IsStored G)).map oppE.toEmbedding := by
    ext h
    rw [mem_map_equiv, show oppE.symm h = (kernel G).opp h from rfl,
      mem_filter (s := F) (p := fun h => ¬ IsStored G h), mem_filter (s := F) (p := IsStored G),
      hmemF, hmemF, show (kernel G).vtx ((kernel G).opp h) =
        (kernel G).head h from rfl, head_opp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h1⟩, (isStored_opp_iff G (h1.trans h2.symm)).2 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h1⟩, (isStored_opp_iff G (h2.trans h1.symm)).1 h3⟩
  have hsplit : F.val.map (storedWord G) = (F.filter (IsStored G)).val.map (storedWord G) +
      (F.filter fun h => ¬ IsStored G h).val.map (storedWord G) := by
    rw [← Multiset.map_add]
    congr 1
    exact (Multiset.filter_add_not (IsStored G) F.val).symm
  have hopp : (F.filter fun h => ¬ IsStored G h).val.map (storedWord G) =
      (F.filter (IsStored G)).val.map (storedWord G) := by
    rw [hU, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun h hh => ?_
    have hh' := (hmemF h).1 (mem_filter.1 hh).1
    exact storedWord_opp_of_loop G (hh'.1.trans hh'.2.symm)
  rw [hS, hsplit, hopp]

/-- Word ranks separate stored words. -/
theorem storedWord_eq_of_wordRank_eq {h h' : KHalf G}
    (hr : wordRank G (storedWord G h) = wordRank G (storedWord G h')) :
    storedWord G h = storedWord G h' := by
  unfold wordRank at hr
  exact Lists.shortlexKey_injective ((Rank.rankIn_inj (mem_image_of_mem _ (mem_univ h))
    (mem_image_of_mem _ (mem_univ h'))).1 hr)

section Iso

variable {G} {G' : Graph n} [DecidableRel G'.Adj] (e : G ≃g G')

/-- The words are invariant. -/
theorem word_iso (h : KHalf G) : word G' ((kernelIso e).hmap h) = word G h := by
  rw [word, word, interior_iso e (kernelIso e) (kernelIso_hmap e) h, List.map_map]
  exact List.map_congr_left fun v _ => coreRank_iso e v

/-- The stored words are invariant. -/
theorem storedWord_iso (h : KHalf G) : storedWord G' ((kernelIso e).hmap h) = storedWord G h := by
  have hopp : (kernel G').opp ((kernelIso e).hmap h) = (kernelIso e).hmap ((kernel G).opp h) :=
    (kernelIso e).opp_hmap h
  have hk : ∀ k, wordKey G' ((kernelIso e).hmap k) = wordKey G k := fun k => by
    rw [wordKey, wordKey, word_iso]
  have hvh : (kernel G').vtx ((kernelIso e).hmap h) = (kernel G').head ((kernelIso e).hmap h) ↔
      (kernel G).vtx h = (kernel G).head h := by
    rw [(kernelIso e).vtx_hmap, (kernelIso e).head_hmap, (kernelIso e).vmap.apply_eq_iff_eq]
  unfold storedWord
  simp only [hopp, hk, word_iso, hvh]

include e in
/-- The ranks of words are invariant: the stored words form the same set. -/
theorem wordRank_iso (w : List ℕ) : wordRank G' w = wordRank G w := by
  have himg : (univ.image fun h : KHalf G' => Lists.shortlexKey (storedWord G' h)) =
      univ.image fun h : KHalf G => Lists.shortlexKey (storedWord G h) := by
    ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨h, rfl⟩ := (kernelIso e).hmap.surjective k
      exact ⟨h, by rw [storedWord_iso]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(kernelIso e).hmap h, by rw [storedWord_iso]⟩
  rw [wordRank, wordRank, himg]

end Iso

end GraphLinear.Kernel
