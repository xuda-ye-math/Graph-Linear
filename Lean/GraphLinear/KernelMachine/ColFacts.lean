import GraphLinear.Canon.Rank
import GraphLinear.HEGraph.MessageRec

/-!
# The kernel procedure on the machine: general facts for the stage of the colours

* the finite values of a solution of the equation of the messages have length at most the
  number of arcs (`fixed_len_le_card`), so that the lengths are small keys for a sort;
* the two least entries of a multiset of numbers, kept while the entries arrive one by one
  (`take_orderedInsert`, `sort_cons`);
* ranks among a set of keys of which those not below the key are dropped
  (`rankIn_image_filter`), or to which the key itself is added (`rankIn_insert_self`);
* in a strictly increasing list, the entry `i` has exactly `i` entries below it
  (`card_filter_lt_getElem`).
-/

namespace GraphLinear.KernelMachine.ColFacts

open Finset HEGraph

/-! ### The lengths of the messages -/

section Fixed

variable {V H : Type*} {X : HEGraph V H} [DecidableEq V] [Fintype H] [DecidableEq H]
  {S : Finset V} {nm : V → ℕ} {R : ℕ} {f : H → Msg}

/-- Below a finite value of length `k + 1`, every length `1, …, k + 1` is the length of some
value. -/
theorem fixed_exists_len (hf : X.MsgFixed S nm R f) :
    ∀ (k : ℕ) (h : H) (p : ℕ ×ₗ ℕ), f h = p → (ofLex p).1 = k + 1 →
      ∀ j ≤ k, ∃ h' : H, (msgVal (f h')).1 = j + 1
  | 0, h, p, hp, hk, j, hj => ⟨h, by rw [hp]; simp [msgVal, hk]; omega⟩
  | k + 1, h, p, hp, hk, j, hj => by
    by_cases hjk : j = k + 1
    · exact ⟨h, by rw [hp]; simp [msgVal, hk, hjk]⟩
    have hp' := hp
    rw [hf h] at hp'
    split_ifs at hp' with hs
    · rw [WithTop.coe_inj] at hp'
      subst hp'
      simp at hk
    · obtain ⟨hinf, -⟩ := cap_eq_coe_iff.mp hp'
      obtain ⟨h0, -, q, hq, rfl⟩ := inf_bump_eq_coe hinf
      simp only [ofLex_toLex, Nat.add_right_cancel_iff] at hk
      exact fixed_exists_len hf k h0 q hq hk j (by omega)

/-- **The lengths of a solution are at most the number of arcs.** -/
theorem fixed_len_le_card (hf : X.MsgFixed S nm R f) (h : H) :
    (msgVal (f h)).1 ≤ Fintype.card H := by
  by_cases hfh : f h = ⊤
  · simp [hfh, msgVal]
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hfh
  have h1 := hf.one_le hp.symm
  obtain ⟨k, hk⟩ : ∃ k, (ofLex p).1 = k + 1 := ⟨(ofLex p).1 - 1, by omega⟩
  have hsub : range (k + 1) ⊆ univ.image fun h' => (msgVal (f h')).1 - 1 := by
    intro j hj
    obtain ⟨h', e⟩ := fixed_exists_len hf k h p hp.symm hk j (by simp at hj; omega)
    exact mem_image.2 ⟨h', mem_univ _, by omega⟩
  have h2 := card_le_card hsub
  rw [card_range] at h2
  have h3 := card_image_le (s := (univ : Finset H)) (f := fun h' => (msgVal (f h')).1 - 1)
  rw [card_univ] at h3
  rw [← hp]
  simp only [msgVal, WithTop.untopD_coe]
  omega

end Fixed

/-! ### The two least entries -/

/-- Inserting into the first `k` entries and keeping `k` entries is inserting and keeping `k`
entries. -/
theorem take_orderedInsert (r : ℕ) : ∀ (k : ℕ) (l : List ℕ),
    ((l.take k).orderedInsert (· ≤ ·) r).take k = (l.orderedInsert (· ≤ ·) r).take k
  | 0, l => by simp
  | k + 1, [] => by simp
  | k + 1, a :: l => by
    simp only [List.take_succ_cons, List.orderedInsert]
    split_ifs with h
    · simp only [List.take_succ_cons]
      congr 1
      cases k with
      | zero => simp
      | succ k => simp [List.take_take]
    · simp only [List.take_succ_cons]
      rw [take_orderedInsert r k l]

/-- Sorting a multiset with one more entry inserts the entry into the sorted list. -/
theorem sort_cons (r : ℕ) (m : Multiset ℕ) :
    (r ::ₘ m).sort (· ≤ ·) = (m.sort (· ≤ ·)).orderedInsert (· ≤ ·) r := by
  refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort (r ::ₘ m) (· ≤ ·))
    ((Multiset.pairwise_sort m (· ≤ ·)).orderedInsert r _) ?_
  refine List.Perm.trans ?_
    (List.perm_orderedInsert (fun a b : ℕ => a ≤ b) r (m.sort (· ≤ ·))).symm
  rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.sort_eq, Multiset.sort_eq]

/-! ### Ranks -/

section Ranks

variable {ι β : Type*} [LinearOrder β]

/-- Keys that are not below `b` do not count for the rank of `b`. -/
theorem rankIn_image_filter (s : Finset ι) (f : ι → β) (p : ι → Prop) [DecidablePred p]
    {b : β} (h : ∀ i ∈ s, ¬ p i → b ≤ f i) :
    Rank.rankIn (s.image f) b = Rank.rankIn ((s.filter p).image f) b := by
  classical
  unfold Rank.rankIn
  congr 1
  ext c
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hc⟩
    exact ⟨⟨i, ⟨hi, by_contra fun hp => absurd (h i hi hp) (not_le.2 hc)⟩, rfl⟩, hc⟩
  · rintro ⟨⟨i, ⟨hi, -⟩, rfl⟩, hc⟩
    exact ⟨⟨i, hi, rfl⟩, hc⟩

/-- The key itself does not count for its rank. -/
theorem rankIn_insert_self (s : Finset β) (b : β) :
    Rank.rankIn (insert b s) b = Rank.rankIn s b := by
  unfold Rank.rankIn
  rw [filter_insert, ite_eq_right (lt_irrefl b)]

/-- In a strictly increasing list, exactly `i` entries lie below the entry `i`. -/
theorem card_filter_lt_getElem {L : List β} (hL : L.Pairwise (· < ·)) {i : ℕ}
    (hi : i < L.length) : #(L.toFinset.filter (· < L[i])) = i := by
  classical
  have hnd : L.Nodup := hL.imp ne_of_lt
  have e : L.toFinset.filter (· < L[i]) = (L.take i).toFinset := by
    ext z
    simp only [mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hz, hlt⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hji : j < i := by
        by_contra hge
        rcases Nat.lt_or_eq_of_le (not_lt.1 hge) with h | h
        · exact absurd (List.pairwise_iff_getElem.1 hL i j hi hj h) (not_lt.2 hlt.le)
        · subst h
          exact lt_irrefl _ hlt
      exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
    · intro hz
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hz
      simp only [List.length_take] at hj
      rw [List.getElem_take] at e
      subst e
      exact ⟨List.getElem_mem _, List.pairwise_iff_getElem.1 hL j i (by omega) hi (by omega)⟩
  rw [e, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
  omega

end Ranks

end GraphLinear.KernelMachine.ColFacts
