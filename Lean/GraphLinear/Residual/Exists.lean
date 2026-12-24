import GraphLinear.Residual.Unique
import Mathlib.Data.Finset.Sort

/-!
# Existence of an admissible output

Records prop::residual: on an input with duplicate-free names an admissible output exists as
soon as every local instance has an admissible local labelling. Enumerate every component in
increasing order of its vertices, label it by an admissible local labelling, sort the pieces by
the keys of their records, and list the named vertices followed by the vertices of every piece
in the order of its local labels; the label of a vertex is its position in this list.
-/

namespace GraphLinear.Residual

open Finset

variable {n : ℕ}

/-- Indexing into a concatenation of blocks: position `j` of block `t` comes after the lengths of
the earlier blocks. -/
theorem getElem?_flatMap_offset {α β : Type*} (g : β → List α) (ps : List β) (t : ℕ)
    (ht : t < ps.length) (j : ℕ) (hj : j < (g ps[t]).length) :
    (ps.flatMap g)[((ps.take t).map fun p => (g p).length).sum + j]? = some (g ps[t])[j] := by
  induction ps generalizing t with
  | nil => simp at ht
  | cons p ps ih =>
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero] at hj ⊢
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons]
      rw [List.getElem?_append_left hj]
      exact List.getElem?_eq_getElem hj
    | succ t =>
      simp only [List.getElem_cons_succ] at hj ⊢
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      rw [List.getElem?_append_right (by omega)]
      rw [show (g p).length + ((ps.take t).map fun p => (g p).length).sum + j - (g p).length =
        ((ps.take t).map fun p => (g p).length).sum + j by omega]
      exact ih t (by simpa using ht) hj

/-- The increasing enumeration of a set of vertices has the set as its image. -/
theorem image_orderEmbOfFin (T : Finset (Fin n)) :
    univ.image (fun a => T.orderEmbOfFin rfl a) = T := by
  ext x
  simp

/-- On an input with duplicate-free names an admissible output exists as soon as every local
instance has an admissible local labelling. -/
theorem exists_isOutput {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    (hlc : ∀ k (Y : Coloured k), ∃ ρ, lc k Y ρ) (G : Graph n) [DecidableRel G.Adj] {I : Input n}
    (hI : I.names.Nodup) : ∃ π, IsOutput lc G I π := by
  classical
  choose lab hlab using hlc
  let mk : Finset (Fin n) → Piece n := fun T =>
    ⟨#T, fun a => T.orderEmbOfFin rfl a, lab _ (localInstance G I fun a => T.orderEmbOfFin rfl a)⟩
  have hmk_supp : ∀ T, (mk T).support = T := fun T => image_orderEmbOfFin T
  let key : Piece n → ℕ ×ₗ List ℕ := fun p => Lists.shortlexKey (p.record G I)
  let ps := ((components G I).toList.map mk).mergeSort fun p q => decide (key p ≤ key q)
  have hperm : ps.Perm ((components G I).toList.map mk) := List.mergeSort_perm _ _
  have hsorted : (ps.map key).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have := List.pairwise_mergeSort (le := fun p q => decide (key p ≤ key q))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by simpa using le_total (key a) (key b)) ((components G I).toList.map mk)
    exact this.imp fun h => by simpa using h
  have hmem : ∀ p ∈ ps, ∃ T ∈ components G I, p = mk T := by
    intro p hp
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hp)
    exact ⟨T, Finset.mem_toList.1 hT, rfl⟩
  have hsupp : (ps.map Piece.support).Perm (components G I).toList := by
    have := hperm.map Piece.support
    rwa [List.map_map, show Piece.support ∘ mk = id from funext hmk_supp, List.map_id] at this
  have h1 : ∀ p ∈ ps, Function.Injective p.enum := by
    intro p hp
    obtain ⟨T, -, rfl⟩ := hmem p hp
    exact (T.orderEmbOfFin rfl).injective
  have h2 : (ps.map Piece.support).Nodup := hsupp.nodup_iff.2 (Finset.nodup_toList _)
  have h3 : ∀ T, T ∈ components G I ↔ T ∈ ps.map Piece.support := fun T => by
    rw [hsupp.mem_iff, Finset.mem_toList]
  have h4 : ∀ p ∈ ps, lc p.size (localInstance G I p.enum) p.label := by
    intro p hp
    obtain ⟨T, -, rfl⟩ := hmem p hp
    exact hlab _ _
  have hsuppc : ∀ p ∈ ps, p.support ∈ components G I := fun p hp =>
    (h3 _).2 (List.mem_map_of_mem hp)
  let blk : Piece n → List (Fin n) := fun p => List.ofFn fun b => p.enum (p.label⁻¹ b)
  have hblk : ∀ p v, v ∈ blk p ↔ v ∈ p.support := by
    intro p v
    simp only [blk, List.mem_ofFn, Piece.support, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨p.label a, by simp⟩
  let L := I.names ++ ps.flatMap blk
  have hnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hI, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun p hp => List.nodup_ofFn.2 ((h1 p hp).comp p.label⁻¹.injective), ?_⟩
      have h2' := h2
      rw [List.Nodup, List.pairwise_map] at h2'
      refine h2'.imp_of_mem fun {p q} hp hq hpq v hvp hvq => hpq ?_
      rw [hblk] at hvp hvq
      rw [eq_compOf_of_mem (hsuppc p hp) hvp, eq_compOf_of_mem (hsuppc q hq) hvq]
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, hp, hap⟩ := List.mem_flatMap.1 hb
      have := mem_rest_of_mem_components (hsuppc p hp) ((hblk p a).1 hap)
      exact (mem_rest_iff I a).1 this ha
  have hall : ∀ v, v ∈ L := by
    intro v
    by_cases hv : v ∈ I.names
    · exact List.mem_append_left _ hv
    · refine List.mem_append_right _ ?_
      have hvr : v ∈ rest I := (mem_rest_iff I v).2 hv
      obtain ⟨p, hp, hpv⟩ := List.mem_map.1 ((h3 _).1 (mem_image_of_mem (compOf G I) hvr))
      refine List.mem_flatMap.2 ⟨p, hp, (hblk p v).2 ?_⟩
      rw [hpv, mem_compOf_iff]
  let e := List.Nodup.getEquivOfForallMemList L hnd hall
  have hlen : L.length = n := by simpa using Fintype.card_congr e
  let π : Equiv.Perm (Fin n) := e.symm.trans (finCongr hlen)
  have hπ : ∀ k (hk : k < L.length), (π L[k] : ℕ) = k := by
    intro k hk
    have : e ⟨k, hk⟩ = L[k] := by
      rw [List.Nodup.getEquivOfForallMemList_apply]
      rfl
    simp [π, ← this]
  refine ⟨π, ps, h1, h2, h3, h4, hsorted, fun i hi => ?_, fun t ht a => ?_⟩
  · have := hπ i (by simp only [L, List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this
  · have hlenb : ((ps.take t).map fun p => (blk p).length) = (ps.take t).map Piece.size := by
      simp [blk]
    have h := getElem?_flatMap_offset blk ps t ht (ps[t].label a) (by simp [blk])
    rw [hlenb] at h
    have hb : (blk ps[t])[(ps[t].label a : ℕ)]'(by simp [blk]) = ps[t].enum a := by
      simp [blk]
    have hL : L[I.names.length + (((ps.take t).map Piece.size).sum + ps[t].label a)]? =
        some (ps[t].enum a) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h, hb]
    obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.1 hL
    have := hπ _ hk
    rw [hk'] at this
    rw [this]
    omega

end GraphLinear.Residual
