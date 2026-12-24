import GraphLinear.Kernel.Records

/-!
# Matching the arcs of the kernel by their words

A bijection between sets of representatives of the orbits of two fixed-point free involutions
extends to a bijection that commutes with the involutions. For the kernel arcs the representatives
are one arc of every kernel edge: for an edge between distinct vertices the arc leaving the
endpoint that comes first in a given orientation of the pairs, for a loop the arc that reads the
smaller word (the stored arc for a palindrome). Equal records have equal multisets of stored words,
since word ranks separate stored words. Hence a permutation `β` of the kernel vertices that keeps
the records of the oriented pairs and of the diagonal lifts to a permutation of the arcs over `β`
that commutes with the reversal and keeps the words (`exists_arcMatch`; `kernel prop::completion`,
the extension argument).
-/

namespace GraphLinear.Kernel

open Finset Decomp HEGraph

/-- A bijection between sets of representatives of the orbits of two involutions (every orbit
meets the set exactly once) extends to a bijection that commutes with the involutions. -/
theorem exists_equiv_of_reps {H H' : Type*} {o : H → H} {o' : H' → H'} (ho : ∀ h, o (o h) = h)
    (ho' : ∀ h, o' (o' h) = h) {R : H → Prop} {R' : H' → Prop} (hR : ∀ h, R (o h) ↔ ¬ R h)
    (hR' : ∀ h, R' (o' h) ↔ ¬ R' h) (a : {h // R h} ≃ {h // R' h}) :
    ∃ α : H ≃ H', (∀ h (hh : R h), α h = a ⟨h, hh⟩) ∧ ∀ h, α (o h) = o' (α h) := by
  classical
  let f : H → H' := fun h => if hh : R h then a ⟨h, hh⟩ else o' (a ⟨o h, (hR h).2 hh⟩)
  let g : H' → H := fun h =>
    if hh : R' h then a.symm ⟨h, hh⟩ else o (a.symm ⟨o' h, (hR' h).2 hh⟩)
  have hf1 : ∀ h (hh : R h), f h = a ⟨h, hh⟩ := fun h hh => dite_eq_left hh
  have hf2 : ∀ h (hh : ¬ R h), f h = o' (a ⟨o h, (hR h).2 hh⟩) := fun h hh => dite_eq_right hh
  have hg1 : ∀ h (hh : R' h), g h = a.symm ⟨h, hh⟩ := fun h hh => dite_eq_left hh
  have hg2 : ∀ h (hh : ¬ R' h), g h = o (a.symm ⟨o' h, (hR' h).2 hh⟩) := fun h hh =>
    dite_eq_right hh
  have hRo : ∀ h, R h → ¬ R (o h) := fun h hh => by rw [hR]; exact not_not.2 hh
  have hRo' : ∀ h, R' h → ¬ R' (o' h) := fun h hh => by rw [hR']; exact not_not.2 hh
  have hgf : ∀ h, g (f h) = h := by
    intro h
    by_cases hh : R h
    · rw [hf1 h hh, hg1 _ (a ⟨h, hh⟩).2]
      simp
    · have hm : R' (a ⟨o h, (hR h).2 hh⟩) := (a _).2
      rw [hf2 h hh, hg2 _ (hRo' _ hm)]
      have he : (⟨o' (o' (a ⟨o h, (hR h).2 hh⟩)), (hR' _).2 (hRo' _ hm)⟩ : {h // R' h}) =
          a ⟨o h, (hR h).2 hh⟩ := Subtype.ext (ho' _)
      rw [he, Equiv.symm_apply_apply, ho]
  have hfg : ∀ h, f (g h) = h := by
    intro h
    by_cases hh : R' h
    · rw [hg1 h hh, hf1 _ (a.symm ⟨h, hh⟩).2]
      simp
    · have hm : R (a.symm ⟨o' h, (hR' h).2 hh⟩) := (a.symm _).2
      rw [hg2 h hh, hf2 _ (hRo _ hm)]
      have he : (⟨o (o (a.symm ⟨o' h, (hR' h).2 hh⟩)), (hR _).2 (hRo _ hm)⟩ : {h // R h}) =
          a.symm ⟨o' h, (hR' h).2 hh⟩ := Subtype.ext (ho _)
      rw [he, Equiv.apply_symm_apply, ho']
  refine ⟨⟨f, g, hgf, hfg⟩, fun h hh => hf1 h hh, fun h => ?_⟩
  show f (o h) = o' (f h)
  by_cases hh : R h
  · rw [hf2 (o h) (hRo h hh), hf1 h hh]
    have he : (⟨o (o h), (hR (o h)).2 (hRo h hh)⟩ : {h // R h}) = ⟨h, hh⟩ := Subtype.ext (ho h)
    rw [he]
  · rw [hf1 (o h) ((hR h).2 hh), hf2 h hh, ho']

/-- Equal multisets of values give equal fibre sizes. -/
theorem card_filter_eq_of_map_eq {α β : Type*} [DecidableEq β] {S T : Finset α} {f : α → β}
    (h : S.val.map f = T.val.map f) (b : β) :
    #(S.filter fun a => f a = b) = #(T.filter fun a => f a = b) := by
  have hc := congrArg (Multiset.count b) h
  rw [Multiset.count_map, Multiset.count_map] at hc
  simp only [card_def, filter_val]
  convert hc using 3 <;> exact eq_comm

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The first arc of a loop: the arc that reads the smaller word, and the stored arc for a
palindrome (`kernel prop::completion` step 4: a loop is read towards its smaller word). -/
def IsLoopFirst (h : KHalf G) : Prop :=
  wordKey G h < wordKey G ((kernel G).opp h) ∨
    (wordKey G h = wordKey G ((kernel G).opp h) ∧ IsStored G h)

/-- Of the two arcs of a loop exactly one is first. -/
theorem isLoopFirst_opp_iff {h : KHalf G} (hl : (kernel G).vtx h = (kernel G).head h) :
    IsLoopFirst G ((kernel G).opp h) ↔ ¬ IsLoopFirst G h := by
  have hst := isStored_opp_iff G hl
  unfold IsLoopFirst
  rw [(kernel G).opp_opp]
  rcases lt_trichotomy (wordKey G h) (wordKey G ((kernel G).opp h)) with hlt | heq | hgt
  · simp [hlt, hlt.ne', not_lt.2 hlt.le]
  · simp [heq, hst]
  · simp [hgt, hgt.ne', not_lt.2 hgt.le]

/-- Between distinct vertices the stored word is the word. -/
theorem storedWord_eq_word_of_ne {h : KHalf G} (hne : (kernel G).vtx h ≠ (kernel G).head h) :
    storedWord G h = word G h := by
  unfold storedWord
  rw [ite_eq_right fun h' => hne h'.1]

/-- The first arc of a loop reads the stored word. -/
theorem storedWord_eq_word_of_isLoopFirst {h : KHalf G} (hf : IsLoopFirst G h) :
    storedWord G h = word G h := by
  unfold storedWord
  refine ite_eq_right ?_
  rintro ⟨-, hlt⟩
  rcases hf with hf | hf
  · exact lt_asymm hf hlt
  · exact (ne_of_lt hlt) hf.1.symm

open scoped Classical in
/-- For a choice `P` of one of the two arcs of every loop at `x`, the stored words of all loop
arcs at `x` form twice the multiset of the stored words of the chosen arcs. -/
theorem loopWords_add_self (x : KVert G) {P : KHalf G → Prop}
    (hP : ∀ h, (kernel G).vtx h = x → (kernel G).head h = x → (P ((kernel G).opp h) ↔ ¬ P h)) :
    (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ P h).val.map (storedWord G) +
      (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ P h).val.map (storedWord G) =
    (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x).val.map (storedWord G) := by
  set F := univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = x with hF
  have hmemF : ∀ h, h ∈ F ↔ (kernel G).vtx h = x ∧ (kernel G).head h = x := fun h => by
    simp [hF]
  have hS : (univ.filter fun h : KHalf G =>
      (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ P h) = F.filter P := by
    ext h
    rw [mem_filter, mem_filter, hmemF]
    simp [and_assoc]
  let oppE : KHalf G ≃ KHalf G :=
    ⟨(kernel G).opp, (kernel G).opp, (kernel G).opp_opp, (kernel G).opp_opp⟩
  have hU : F.filter (fun h => ¬ P h) = (F.filter P).map oppE.toEmbedding := by
    ext h
    rw [mem_map_equiv, show oppE.symm h = (kernel G).opp h from rfl,
      mem_filter (s := F) (p := fun h => ¬ P h), mem_filter (s := F) (p := P),
      hmemF, hmemF, show (kernel G).vtx ((kernel G).opp h) =
        (kernel G).head h from rfl, head_opp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h1⟩, (hP h h1 h2).2 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h1⟩, fun hh => ((hP h h2 h1).1 h3) hh⟩
  have hsplit : F.val.map (storedWord G) = (F.filter P).val.map (storedWord G) +
      (F.filter fun h => ¬ P h).val.map (storedWord G) := by
    rw [← Multiset.map_add]
    congr 1
    exact (Multiset.filter_add_not P F.val).symm
  have hopp : (F.filter fun h => ¬ P h).val.map (storedWord G) =
      (F.filter P).val.map (storedWord G) := by
    rw [hU, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun h hh => ?_
    have hh' := (hmemF h).1 (mem_filter.1 hh).1
    exact storedWord_opp_of_loop G (hh'.1.trans hh'.2.symm)
  rw [hS, hsplit, hopp]

open scoped Classical in
/-- Equal records have equal multisets of stored words: word ranks separate stored words. -/
theorem storedWords_eq_of_recordList_eq {x y x' y' : KVert G}
    (h : recordList G x' y' = recordList G x y) :
    (univ.filter fun h : KHalf G => (kernel G).vtx h = x' ∧ (kernel G).head h = y' ∧
        IsStored G h).val.map (storedWord G) =
      (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y ∧
        IsStored G h).val.map (storedWord G) := by
  have hR : ∀ a b : KVert G, recordList G a b = (((univ.filter fun h : KHalf G =>
      (kernel G).vtx h = a ∧ (kernel G).head h = b ∧ IsStored G h).val.map
        (storedWord G)).map (wordRank G)).sort (· ≤ ·) := fun a b => by
    rw [Multiset.map_map]
    rfl
  rw [hR, hR] at h
  have hm := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
  simp only [Multiset.sort_eq] at hm
  have hinj : Set.InjOn (wordRank G) (Set.range (storedWord G)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact storedWord_eq_of_wordRank_eq G hab
  have key : ∀ (m : Multiset (KHalf G)), ((m.map (storedWord G)).map (wordRank G)).map
      (Function.invFunOn (wordRank G) (Set.range (storedWord G))) = m.map (storedWord G) := by
    intro m
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (m.map (storedWord G))]
    refine Multiset.map_congr rfl fun w hw => ?_
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hw
    exact hinj.leftInvOn_invFunOn ⟨k, rfl⟩
  rw [← key, hm, key]

open scoped Classical in
/-- Between distinct vertices the stored words of the stored arcs are the words of all arcs. -/
theorem storedWords_eq_words_of_ne {x y : KVert G} (hxy : x ≠ y) :
    (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y ∧
        IsStored G h).val.map (storedWord G) =
      (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y).val.map
        (word G) := by
  have hf : (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = y ∧
      IsStored G h) = univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧
        (kernel G).head h = y :=
    filter_congr fun h _ => ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2,
      isStored_of_ne G (by rw [h'.1, h'.2]; exact hxy)⟩⟩
  rw [hf]
  refine Multiset.map_congr rfl fun h hh => ?_
  have hh' := (mem_filter.1 hh).2
  exact storedWord_eq_word_of_ne G (by rw [hh'.1, hh'.2]; exact hxy)

open scoped Classical in
/-- At a vertex the stored words of the stored loop arcs are the words of the first arcs of the
loops. -/
theorem storedWords_eq_loopWords (x : KVert G) :
    (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = x ∧
        IsStored G h).val.map (storedWord G) =
      (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = x ∧
        IsLoopFirst G h).val.map (word G) := by
  have h1 := storedWords_add_self G x
  have h2 := loopWords_add_self G x (P := IsLoopFirst G) fun h hv hh =>
    isLoopFirst_opp_iff G (hv.trans hh.symm)
  have h3 : (univ.filter fun h : KHalf G => (kernel G).vtx h = x ∧ (kernel G).head h = x ∧
      IsLoopFirst G h).val.map (storedWord G) = (univ.filter fun h : KHalf G =>
        (kernel G).vtx h = x ∧ (kernel G).head h = x ∧ IsLoopFirst G h).val.map (word G) :=
    Multiset.map_congr rfl fun h hh =>
      storedWord_eq_word_of_isLoopFirst G (mem_filter.1 hh).2.2.2
  rw [← h3]
  rw [← h2] at h1
  ext w
  have := congrArg (Multiset.count w) h1
  simp only [Multiset.count_add] at this
  omega

omit [DecidableRel G.Adj] in
/-- The fibres of a function on a subtype are counted on the ambient type. -/
theorem card_fiber_subtype {H K : Type*} [Fintype H] [DecidableEq K] (R : H → Prop)
    [DecidablePred R] (k : H → K) (c : K) :
    Fintype.card {a : {h // R h} // k a.1 = c} = #(univ.filter fun h => R h ∧ k h = c) := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter R fun h => k h = c),
    Fintype.card_subtype]

open scoped Classical in
/-- Matching of the kernel arcs (`kernel prop::completion`, the extension argument). Let `β` be
a permutation of the kernel vertices and `pri` an orientation of the pairs of distinct kernel
vertices. If `β` keeps the records of the oriented pairs and of the diagonal, there is a
permutation of the arcs over `β` that commutes with the reversal and keeps the words. -/
theorem exists_arcMatch (β : Equiv.Perm (KVert G)) (pri : KVert G → KVert G → Prop)
    (hpri : ∀ x y, x ≠ y → (pri y x ↔ ¬ pri x y))
    (hrec : ∀ x y, x = y ∨ pri x y → recordList G (β x) (β y) = recordList G x y) :
    ∃ α : Equiv.Perm (KHalf G), (∀ h, (kernel G).vtx (α h) = β ((kernel G).vtx h)) ∧
      (∀ h, α ((kernel G).opp h) = (kernel G).opp (α h)) ∧ ∀ h, word G (α h) = word G h := by
  set J := kernel G with hJ
  let R : KHalf G → Prop := fun h =>
    (J.vtx h ≠ J.head h ∧ pri (J.vtx h) (J.head h)) ∨ (J.vtx h = J.head h ∧ IsLoopFirst G h)
  let R' : KHalf G → Prop := fun h =>
    (J.vtx h ≠ J.head h ∧ pri (β.symm (J.vtx h)) (β.symm (J.head h))) ∨
      (J.vtx h = J.head h ∧ IsLoopFirst G h)
  have hvo : ∀ h, J.vtx (J.opp h) = J.head h := fun h => rfl
  have hho : ∀ h, J.head (J.opp h) = J.vtx h := fun h => head_opp _ h
  have hR : ∀ h, R (J.opp h) ↔ ¬ R h := by
    intro h
    simp only [R, hvo, hho]
    by_cases hl : J.vtx h = J.head h
    · simp only [hl, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      exact isLoopFirst_opp_iff G hl
    · have hl' : J.head h ≠ J.vtx h := Ne.symm hl
      simp only [hl, hl', ne_eq, not_false_eq_true, true_and, false_and, or_false]
      exact hpri _ _ hl
  have hR' : ∀ h, R' (J.opp h) ↔ ¬ R' h := by
    intro h
    simp only [R', hvo, hho]
    by_cases hl : J.vtx h = J.head h
    · simp only [hl, ne_eq, not_true_eq_false, false_and, true_and, false_or]
      exact isLoopFirst_opp_iff G hl
    · have hl' : J.head h ≠ J.vtx h := Ne.symm hl
      simp only [hl, hl', ne_eq, not_false_eq_true, true_and, false_and, or_false]
      exact hpri _ _ (β.symm.injective.ne hl)
  let key : KHalf G → KVert G × KVert G × List ℕ := fun h => (β (J.vtx h), β (J.head h), word G h)
  let key' : KHalf G → KVert G × KVert G × List ℕ := fun h => (J.vtx h, J.head h, word G h)
  have hfib : ∀ c, Fintype.card {a : {h // R h} // key a.1 = c} =
      Fintype.card {a : {h // R' h} // key' a.1 = c} := by
    rintro ⟨a', b', w⟩
    obtain ⟨x, rfl⟩ := β.surjective a'
    obtain ⟨y, rfl⟩ := β.surjective b'
    rw [card_fiber_subtype, card_fiber_subtype]
    have e1 : (univ.filter fun h => R h ∧ key h = (β x, β y, w)) =
        univ.filter fun h => R h ∧ J.vtx h = x ∧ J.head h = y ∧ word G h = w :=
      filter_congr fun h _ => by simp [key]
    have e2 : (univ.filter fun h => R' h ∧ key' h = (β x, β y, w)) =
        univ.filter fun h => R' h ∧ J.vtx h = β x ∧ J.head h = β y ∧ word G h = w :=
      filter_congr fun h _ => by simp [key']
    rw [e1, e2]
    by_cases hxy : x = y
    · subst hxy
      have hm := (storedWords_eq_loopWords G (β x)).symm.trans
        ((storedWords_eq_of_recordList_eq G (hrec x x (Or.inl rfl))).trans
          (storedWords_eq_loopWords G x))
      have f1 : (univ.filter fun h => R h ∧ J.vtx h = x ∧ J.head h = x ∧ word G h = w) =
          (univ.filter fun h : KHalf G => J.vtx h = x ∧ J.head h = x ∧ IsLoopFirst G h).filter
            fun h => word G h = w := by
        rw [filter_filter]
        refine filter_congr fun h _ => ⟨?_, ?_⟩
        · rintro ⟨hh, h1, h2, h3⟩
          refine ⟨⟨h1, h2, ?_⟩, h3⟩
          rcases hh with ⟨hne, -⟩ | ⟨-, hlf⟩
          · exact absurd (h1.trans h2.symm) hne
          · exact hlf
        · rintro ⟨⟨h1, h2, hlf⟩, h3⟩
          exact ⟨Or.inr ⟨h1.trans h2.symm, hlf⟩, h1, h2, h3⟩
      have f2 : (univ.filter fun h => R' h ∧ J.vtx h = β x ∧ J.head h = β x ∧ word G h = w) =
          (univ.filter fun h : KHalf G => J.vtx h = β x ∧ J.head h = β x ∧
            IsLoopFirst G h).filter fun h => word G h = w := by
        rw [filter_filter]
        refine filter_congr fun h _ => ⟨?_, ?_⟩
        · rintro ⟨hh, h1, h2, h3⟩
          refine ⟨⟨h1, h2, ?_⟩, h3⟩
          rcases hh with ⟨hne, -⟩ | ⟨-, hlf⟩
          · exact absurd (h1.trans h2.symm) hne
          · exact hlf
        · rintro ⟨⟨h1, h2, hlf⟩, h3⟩
          exact ⟨Or.inr ⟨h1.trans h2.symm, hlf⟩, h1, h2, h3⟩
      rw [f1, f2]
      exact (card_filter_eq_of_map_eq hm w).symm
    · by_cases hp : pri x y
      · have hbxy : β x ≠ β y := β.injective.ne hxy
        have hm := (storedWords_eq_words_of_ne G hbxy).symm.trans
          ((storedWords_eq_of_recordList_eq G (hrec x y (Or.inr hp))).trans
            (storedWords_eq_words_of_ne G hxy))
        have f1 : (univ.filter fun h => R h ∧ J.vtx h = x ∧ J.head h = y ∧ word G h = w) =
            (univ.filter fun h : KHalf G => J.vtx h = x ∧ J.head h = y).filter
              fun h => word G h = w := by
          rw [filter_filter]
          refine filter_congr fun h _ => ⟨fun ⟨_, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, ?_⟩
          rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨Or.inl ⟨?_, ?_⟩, h1, h2, h3⟩
          · rw [h1, h2]
            exact hxy
          · rw [h1, h2]
            exact hp
        have f2 : (univ.filter fun h => R' h ∧ J.vtx h = β x ∧ J.head h = β y ∧
            word G h = w) = (univ.filter fun h : KHalf G => J.vtx h = β x ∧
              J.head h = β y).filter fun h => word G h = w := by
          rw [filter_filter]
          refine filter_congr fun h _ => ⟨fun ⟨_, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, ?_⟩
          rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨Or.inl ⟨?_, ?_⟩, h1, h2, h3⟩
          · rw [h1, h2]
            exact hbxy
          · rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact hp
        rw [f1, f2]
        exact (card_filter_eq_of_map_eq hm w).symm
      · have f1 : (univ.filter fun h => R h ∧ J.vtx h = x ∧ J.head h = y ∧ word G h = w) = ∅ := by
          refine filter_eq_empty_iff.2 fun h _ => ?_
          rintro ⟨hh, h1, h2, -⟩
          rcases hh with ⟨-, hpp⟩ | ⟨hl, -⟩
          · rw [h1, h2] at hpp
            exact hp hpp
          · exact hxy (h1.symm.trans (hl.trans h2))
        have f2 : (univ.filter fun h => R' h ∧ J.vtx h = β x ∧ J.head h = β y ∧
            word G h = w) = ∅ := by
          refine filter_eq_empty_iff.2 fun h _ => ?_
          rintro ⟨hh, h1, h2, -⟩
          rcases hh with ⟨-, hpp⟩ | ⟨hl, -⟩
          · rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpp
            exact hp hpp
          · exact hxy (β.injective (h1.symm.trans (hl.trans h2)))
        rw [f1, f2]
  obtain ⟨a, ha⟩ : ∃ a : {h // R h} ≃ {h // R' h}, ∀ x, key' (a x).1 = key x.1 :=
    ⟨Equiv.ofFiberEquiv (f := fun a => key a.1) (g := fun a => key' a.1)
      fun c => Fintype.equivOfCardEq (hfib c),
      fun x => Equiv.ofFiberEquiv_map (f := fun a : {h // R h} => key a.1)
        (g := fun a : {h // R' h} => key' a.1) _ x⟩
  obtain ⟨α, hα1, hα2⟩ := exists_equiv_of_reps J.opp_opp J.opp_opp hR hR' a
  have hrep : ∀ h, R h → J.vtx (α h) = β (J.vtx h) ∧ J.head (α h) = β (J.head h) ∧
      word G (α h) = word G h := by
    intro h hh
    have h1 := ha ⟨h, hh⟩
    rw [← hα1 h hh] at h1
    simp only [key, key', Prod.mk.injEq] at h1
    exact h1
  refine ⟨α, fun h => ?_, hα2, fun h => ?_⟩
  · by_cases hh : R h
    · exact (hrep h hh).1
    · have h' := hrep (J.opp h) ((hR h).2 hh)
      rw [← hho (α h), ← hα2, h'.2.1, hho]
  · by_cases hh : R h
    · exact (hrep h hh).2.2
    · have h' := hrep (J.opp h) ((hR h).2 hh)
      have hw := word_opp G (α h)
      rw [← hα2, h'.2.2, word_opp] at hw
      exact (List.reverse_injective hw).symm

end GraphLinear.Kernel
