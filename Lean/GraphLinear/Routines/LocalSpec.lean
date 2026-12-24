import GraphLinear.Relations.Local
import GraphLinear.Routines.RankSpec
import GraphLinear.Routines.TapeSpec

/-!
# The local canonization: the functional specification

The quantities that the word RAM computes for the local canonization of a coloured structure `X`
on `[u]` (`model lem::relations`, `records lem::local_ranks`), as functions on the natural
numbers:

* `lessCount key S x`, the number of indices `y < S` whose key is below the key of `x`; these counts
  order the indices as the keys do, so their dense ranks are the dense ranks of the keys
  (`rankBy_lessCount`), whatever the size of the keys;
* the tables of the colours of `X`: `Relations.vcN X` for the vertices and `pcTab X` for the
  ordered pairs, the pair `(x, y)` at the index `x * u + y`; the dense ranks of these tables are
  the tables of the compressed structure `Relations.compress X` (`rankBy_vcN`, `rankBy_pcTab`);
* the read-off: for injective labels, `Relations.readOff g x` is the number of original vertices
  with a smaller label (`readOff_eq_lessCount`).

The canonizer of the machine: on words of `w` bits the tape program `W` of the Wiebking
hypothesis writes the labelling `tapeLabel w W`, which may depend on `w`;
`WiebkingSpec.canonizerAt w` is the graph canonizer that agrees with it on every order `N` with
`κW * b N ≤ w`.
-/

namespace GraphLinear.Routines

open Finset Relations

/-! ### Counting smaller keys -/

section Count

variable {β : Type*} [LinearOrder β]

/-- The number of indices `y < S` with `key y < key x`. -/
def lessCount (key : ℕ → β) (S x : ℕ) : ℕ := #((range S).filter fun y => key y < key x)

@[simp] theorem lessCount_zero (key : ℕ → β) (x : ℕ) : lessCount key 0 x = 0 := by simp [lessCount]

theorem lessCount_succ (key : ℕ → β) (S x : ℕ) :
    lessCount key (S + 1) x = lessCount key S x + if key S < key x then 1 else 0 := by
  unfold lessCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem lessCount_le (key : ℕ → β) (S x : ℕ) : lessCount key S x ≤ S :=
  (card_filter_le _ _).trans_eq (card_range S)

/-- An index below `S` is not counted for itself. -/
theorem lessCount_lt (key : ℕ → β) {S x : ℕ} (hx : x < S) : lessCount key S x < S := by
  have h : (range S).filter (fun y => key y < key x) ⊂ range S :=
    ⟨filter_subset _ _, fun h => lt_irrefl (key x) (mem_filter.1 (h (mem_range.2 hx))).2⟩
  simpa [lessCount] using card_lt_card h

/-- The counts order the indices below `S` as the keys do. -/
theorem lessCount_lt_iff (key : ℕ → β) {S x y : ℕ} (hx : x < S) :
    lessCount key S x < lessCount key S y ↔ key x < key y := by
  constructor
  · intro h
    by_contra hxy
    exact absurd (card_le_card fun z hz => by
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans_le (not_lt.1 hxy)⟩) (not_le.2 h)
  · intro h
    refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans h⟩
    · exact lt_irrefl (key x) (mem_filter.1 (hsub (mem_filter.2 ⟨mem_range.2 hx, h⟩))).2

/-- The dense ranks of the counts are the dense ranks of the keys. -/
theorem rankBy_lessCount (key : ℕ → β) {S x : ℕ} (hx : x < S) :
    rankBy (lessCount key S) (List.range S) x = rankBy key (List.range S) x :=
  rankBy_eq_of_lt_iff (fun _ hy _ _ => lessCount_lt_iff key (List.mem_range.1 hy))
    (List.mem_range.2 hx)

/-- The count over the indices below `u` as a count over `Fin u`. -/
theorem lessCount_eq_card_fin (key : ℕ → β) (u x : ℕ) :
    lessCount key u x = #(univ.filter fun y : Fin u => key y < key x) := by
  refine (card_bij (fun (y : Fin u) _ => (y : ℕ)) (fun y hy => ?_) (fun y _ z _ h => Fin.ext h)
    fun y hy => ?_).symm
  · exact mem_filter.2 ⟨mem_range.2 y.isLt, (mem_filter.1 hy).2⟩
  · rw [mem_filter, mem_range] at hy
    exact ⟨⟨y, hy.1⟩, mem_filter.2 ⟨mem_univ _, hy.2⟩, rfl⟩

end Count

/-! ### The tables of a coloured structure -/

variable {u : ℕ}

/-- The colour of the ordered pair with index `t = x * u + y`. -/
def pcTab (X : Coloured u) (t : ℕ) : ℕ := pcN X (t / u) (t % u)

theorem vcN_of_lt (X : Coloured u) {x : ℕ} (hx : x < u) : vcN X x = X.vc ⟨x, hx⟩ := by
  simp [vcN, hx]

theorem div_lt_of_lt_mul_self {t : ℕ} (ht : t < u * u) : t / u < u :=
  Nat.div_lt_of_lt_mul ht

theorem mod_lt_of_lt_mul_self {t : ℕ} (ht : t < u * u) : t % u < u :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; simp at ht)

theorem pcTab_of_lt (X : Coloured u) {t : ℕ} (ht : t < u * u) :
    pcTab X t = X.pc ⟨t / u, div_lt_of_lt_mul_self ht⟩ ⟨t % u, mod_lt_of_lt_mul_self ht⟩ := by
  simp [pcTab, pcN, div_lt_of_lt_mul_self ht, mod_lt_of_lt_mul_self ht]

/-- The index of a pair is below `u²`. -/
theorem pair_index_lt (x y : Fin u) : (x : ℕ) * u + y < u * u := by
  have hx := x.isLt
  have hy := y.isLt
  nlinarith

theorem pcTab_pair (X : Coloured u) (x y : Fin u) : pcTab X (x * u + y) = X.pc x y := by
  have hu : 0 < u := Nat.zero_lt_of_lt x.isLt
  have h1 : ((x : ℕ) * u + y) / u = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hu, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  have h2 : ((x : ℕ) * u + y) % u = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
  simp [pcTab, pcN, h1, h2]

theorem image_vcN (X : Coloured u) : (List.range u).toFinset.image (vcN X) = vertexDict X := by
  ext b
  simp only [mem_image, List.mem_toFinset, List.mem_range, vertexDict, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (vcN_of_lt X hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.isLt, vcN_of_lt X x.isLt⟩

theorem image_pcTab (X : Coloured u) :
    (List.range (u * u)).toFinset.image (pcTab X) = pairDict X := by
  ext b
  simp only [mem_image, List.mem_toFinset, List.mem_range, pairDict, mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, _, (pcTab_of_lt X ht).symm⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x * u + y, pair_index_lt x y, pcTab_pair X x y⟩

/-- The dense ranks of the vertex colours are the vertex colours of the compression. -/
theorem rankBy_vcN (X : Coloured u) {x : ℕ} (hx : x < u) :
    rankBy (vcN X) (List.range u) x = vcN (compress X) x := by
  rw [rankBy, image_vcN, vcN_of_lt X hx, vcN_of_lt _ hx]
  rfl

/-- The dense ranks of the pair colours are the pair colours of the compression. -/
theorem rankBy_pcTab (X : Coloured u) {t : ℕ} (ht : t < u * u) :
    rankBy (pcTab X) (List.range (u * u)) t = pcTab (compress X) t := by
  rw [rankBy, image_pcTab, pcTab_of_lt X ht, pcTab_of_lt _ ht]
  rfl

theorem vcN_compress_lt (X : Coloured u) (x : ℕ) : vcN (compress X) x < u ^ 2 + 1 := by
  unfold vcN
  split_ifs with h
  · exact (compress_bounded X).1 _
  · exact Nat.succ_pos _

theorem pcTab_compress_lt (X : Coloured u) (t : ℕ) : pcTab (compress X) t < u ^ 2 + 1 := by
  unfold pcTab pcN
  split_ifs with h
  · exact (compress_bounded X).2 _ _
  · exact Nat.succ_pos _

/-! ### The read-off -/

/-- For injective labels, the position of `x` among the original vertices sorted by their labels
is the number of original vertices with a smaller label. -/
theorem readOff_eq_card {M : ℕ} {g : Fin u → Fin M} (hg : Function.Injective g) (x : Fin u) :
    (readOff g x : ℕ) = #(univ.filter fun y : Fin u => g y < g x) := by
  set s := Tuple.sort g with hs
  have hmono : StrictMono (g ∘ s) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp s.injective)
  have hx : s (readOff g x) = x := by
    simp [readOff, hs]
  have hfil : (univ.filter fun y : Fin u => g y < g x) =
      (univ.filter fun i : Fin u => i < readOff g x).map s.toEmbedding := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      refine ⟨s.symm y, ?_, by simp⟩
      rw [← hmono.lt_iff_lt]
      simpa [hx] using hy
    · rintro ⟨i, hi, rfl⟩
      have := hmono hi
      simpa [hx] using this
  rw [hfil, card_map, show (univ.filter fun i : Fin u => i < readOff g x) = Iio (readOff g x) by
    ext i; simp, Fin.card_Iio]

/-- The read-off of injective labels given by a table `key` of natural numbers. -/
theorem readOff_eq_lessCount {M : ℕ} {g : Fin u → Fin M} (hg : Function.Injective g) (key : ℕ → ℕ)
    (hkey : ∀ y : Fin u, key y = g y) (x : Fin u) : (readOff g x : ℕ) = lessCount key u x := by
  rw [readOff_eq_card hg, lessCount_eq_card_fin]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, hkey, Fin.lt_def]

/-! ### The canonizer of the machine -/

namespace Tape.WiebkingSpec

open Tape

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Machine.Program}

/-- The graph canonizer computed by the tape program on words of `w` bits: on every order `N`
with `κW * b N ≤ w` it is the labelling `tapeLabel w W` that the program writes on such words,
and on the larger orders the labelling at the least admissible word length. -/
noncomputable def canonizerAt (h : WiebkingSpec A j W κW F) (w : ℕ) : GraphCanonizer where
  canon N := if κW * Scales.b N ≤ w then tapeLabel w W else tapeLabel (κW * Scales.b N) W
  isCanonical N := by
    split_ifs with hw
    · exact h.isCanonical hw
    · exact h.isCanonical le_rfl

theorem canonizerAt_canon (h : WiebkingSpec A j W κW F) {w N : ℕ}
    (hw : κW * Scales.b N ≤ w) : (h.canonizerAt w).canon N = tapeLabel w W := by
  simp [canonizerAt, hw]

end Tape.WiebkingSpec

end GraphLinear.Routines
