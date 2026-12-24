import GraphLinear.Dense.CompleteRecord

/-!
# The labelling array of the completion

The completion writes its labelling into an array: the name number `i` gets `i`, and the
vertex with local label `q` of the piece number `t` gets the number of names, plus the orders of
the earlier pieces, plus `q`. When the pieces are those of a listing of the components in an
order of nondecreasing records, the array lists the images of an admissible output
(`exists_isOutput_of_arr`, `exists_output_of_order`), constructed as in
`Residual.exists_isOutput`.
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape
open scoped Classical

variable {n : ℕ}

/-- **An admissible output from its array**: for pieces with the properties of an admissible
output, an array that gives every name its position and every vertex of a piece its position
after the names and the earlier pieces lists the images of an admissible output. -/
theorem exists_isOutput_of_arr {lc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k) → Prop}
    {X : Graph n} {I : Input n} (hI : I.names.Nodup) {ps : List (Piece n)}
    (h1 : ∀ p ∈ ps, Function.Injective p.enum) (h2 : (ps.map Piece.support).Nodup)
    (h3 : ∀ T, T ∈ components X I ↔ T ∈ ps.map Piece.support)
    (h4 : ∀ p ∈ ps, lc p.size (localInstance X I p.enum) p.label)
    (h5 : (ps.map fun p => Lists.shortlexKey (p.record X I)).Pairwise (· ≤ ·))
    {OUT : List ℕ} (hlen : OUT.length = n)
    (hnm : ∀ i (hi : i < I.names.length), OUT[(I.names[i] : ℕ)]? = some i)
    (hps : ∀ t (ht : t < ps.length) (p : Piece n), ps[t] = p → ∀ a : Fin p.size,
      OUT[(p.enum a : ℕ)]? = some (I.names.length + ((ps.take t).map Piece.size).sum + p.label a)) :
    ∃ π : Equiv.Perm (Fin n), IsOutput lc X I π ∧ OUT = permWords π := by
  have hsuppc : ∀ p ∈ ps, p.support ∈ components X I := fun p hp =>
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
      obtain ⟨p, hp, hpv⟩ := List.mem_map.1 ((h3 _).1 (mem_image_of_mem (compOf X I) hvr))
      refine List.mem_flatMap.2 ⟨p, hp, (hblk p v).2 ?_⟩
      rw [hpv, mem_compOf_iff]
  let e := List.Nodup.getEquivOfForallMemList L hnd hall
  have hlenL : L.length = n := by simpa using Fintype.card_congr e
  let π : Equiv.Perm (Fin n) := e.symm.trans (finCongr hlenL)
  have hπ : ∀ k (hk : k < L.length), (π L[k] : ℕ) = k := by
    intro k hk
    have : e ⟨k, hk⟩ = L[k] := by
      rw [List.Nodup.getEquivOfForallMemList_apply]
      rfl
    simp [π, ← this]
  have hπn : ∀ i (hi : i < I.names.length), (π I.names[i] : ℕ) = i := by
    intro i hi
    have := hπ i (by simp only [L, List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this
  have hπp : ∀ t (ht : t < ps.length) (a : Fin ps[t].size), (π (ps[t].enum a) : ℕ) =
      I.names.length + ((ps.take t).map Piece.size).sum + ps[t].label a := by
    intro t ht a
    have hlenb : ((ps.take t).map fun p => (blk p).length) = (ps.take t).map Piece.size := by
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
  refine ⟨π, ⟨ps, h1, h2, h3, h4, h5, hπn, hπp⟩, ?_⟩
  refine List.ext_getElem? fun x => ?_
  by_cases hx : x < n
  · set v : Fin n := ⟨x, hx⟩ with hv
    have hxv : x = (v : ℕ) := rfl
    have hpw : (permWords π)[x]? = some (π v : ℕ) := by simp [permWords, hx, hv]
    rw [hpw, hxv]
    by_cases hvn : v ∈ I.names
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hvn
      rw [← he, hnm i hi, hπn i hi]
    · have hvr : v ∈ rest I := (mem_rest_iff I v).2 hvn
      obtain ⟨p, hp, hpv⟩ := List.mem_map.1 ((h3 _).1 (mem_image_of_mem (compOf X I) hvr))
      have hvs : v ∈ p.support := by rw [hpv, mem_compOf_iff]
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨a, -, ha⟩ := mem_image.1 hvs
      rw [← ha, hps t ht _ rfl a, hπp t ht a]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [permWords]; omega)]

/-- **An admissible output from its array**, for the pieces of a listing of the components in
an order `ord` of nondecreasing records. -/
theorem exists_output_of_order {X : Graph n} {I : Input n} (hI : I.names.Nodup)
    {Ts : List (List (Fin n))} (hL : Listing X I Ts) (C : Relations.GraphCanonizer)
    {ord : List ℕ} (hord : ord.Perm (List.range Ts.length))
    (hsort : (ord.map fun j => Lists.shortlexKey (recList X I C (Ts.getD j []))).Pairwise
      (· ≤ ·))
    {OUT : List ℕ} (hlen : OUT.length = n)
    (hnm : ∀ i (hi : i < I.names.length), OUT[(I.names[i] : ℕ)]? = some i)
    (hpc : ∀ t (ht : t < ord.length) (i : ℕ) (hi : i < (Ts.getD ord[t] []).length),
      OUT[((Ts.getD ord[t] [])[i] : ℕ)]? = some (I.names.length +
        ((ord.take t).map fun j => (Ts.getD j []).length).sum +
          permTab (labOf X I C (Ts.getD ord[t] [])) i)) :
    ∃ π : Equiv.Perm (Fin n),
      IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X I π ∧ OUT = permWords π := by
  set ps := ord.map fun j => pieceOf X I C (Ts.getD j []) with hps
  have hmem : ∀ j ∈ ord, j < Ts.length := fun j hj => List.mem_range.1 (hord.mem_iff.1 hj)
  have hsupp : ∀ T : List (Fin n), (pieceOf X I C T).support = T.toFinset := by
    intro T
    ext x
    simp only [Piece.support, pieceOf, enumOf, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨a, -, rfl⟩
      exact List.getElem_mem _
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have hmap : ps.map Piece.support = ord.map fun j => (Ts.getD j []).toFinset := by
    rw [hps, List.map_map]
    exact List.map_congr_left fun j _ => hsupp _
  have hrange : (List.range Ts.length).map (fun j => (Ts.getD j []).toFinset) =
      Ts.map List.toFinset := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [List.getElem?_eq_getElem (show i < Ts.length by simpa using h₁)]
  have hperm : (ps.map Piece.support).Perm (Ts.map List.toFinset) := by
    rw [hmap, ← hrange]
    exact hord.map _
  have hps_mem : ∀ p ∈ ps, ∃ j ∈ ord, p = pieceOf X I C (Ts.getD j []) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact ⟨j, hj, rfl⟩
  refine exists_isOutput_of_arr hI (fun p hp => ?_) (hperm.nodup_iff.2 hL.nodupSets)
    (fun T => by rw [hL.comps, hperm.mem_iff]) (fun p hp => ?_) ?_ hlen hnm ?_
  · obtain ⟨j, -, rfl⟩ := hps_mem p hp
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hL.nodup_getD j)).1 hab)
  · obtain ⟨j, -, rfl⟩ := hps_mem p hp
    rfl
  · have : (ps.map fun p => Lists.shortlexKey (p.record X I)) =
        ord.map fun j => Lists.shortlexKey (recList X I C (Ts.getD j [])) := by
      rw [hps, List.map_map]
      exact List.map_congr_left fun j _ => by simp [record_pieceOf]
    rw [this]
    exact hsort
  · intro t ht p hp a
    have ht' : t < ord.length := by simpa [hps] using ht
    have hpt : p = pieceOf X I C (Ts.getD ord[t] []) := by rw [← hp]; simp [hps]
    subst hpt
    have htake : (ps.take t).map Piece.size =
        (ord.take t).map fun j => (Ts.getD j []).length := by
      rw [hps, ← List.map_take, List.map_map]
      rfl
    rw [htake]
    have hl : ((pieceOf X I C (Ts.getD ord[t] [])).label a : ℕ) =
        permTab (labOf X I C (Ts.getD ord[t] [])) a := by
      have ha : (a : ℕ) < (Ts.getD ord[t] []).length := a.isLt
      simp only [permTab, ha, ↓reduceDIte]
      rfl
    rw [hl]
    exact hpc t ht' a a.isLt

end GraphLinear.Dense.Complete
