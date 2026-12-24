import GraphLinear.Forest.CodeOrder
import GraphLinear.Kernel.Colours

/-!
# The order of the colour keys under an order-equivalent naming

A naming `nm` of the seeds whose values are ordered like the seed names `seedName` is the image of
`seedName` under a map `g` that is strictly increasing on the names of the seeds. Messages are
minima of pairs (length, name), so the messages for `nm` are those for `seedName` with the names
passed through `g`; sorting, taking the two least messages and reading off the pairs commute with
this change. The colour keys compare the flag first, the seed names second and the flattened
lists of pairs position by position, so their order does not change
(`colourKey_lt_iff_of_lt_iff`, the field `NamingSteps.colourKey_lt_iff`).
-/

namespace GraphLinear.HEGraph

open Finset

/-! ### Minima and sorting along monotone maps -/

section Order

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The minimum of the image of a finite set under a map monotone on it is the image of the
minimum. -/
theorem min_image_of_monotoneOn {s : Finset α} {f : α → β} (hf : MonotoneOn f s) :
    (s.image f).min = WithTop.map f s.min := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← coe_min' (hs.image f), ← coe_min' hs, WithTop.map_coe]
    congr 1
    refine le_antisymm (min'_le _ _ (mem_image_of_mem f (min'_mem s hs))) ?_
    refine le_min' _ _ _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hf (min'_mem s hs) hx (min'_le s x hx)

/-- Sorting commutes with a map that is monotone on the elements. -/
theorem sort_map_of_monotoneOn {m : Multiset α} {f : α → β} (hf : MonotoneOn f {a | a ∈ m}) :
    (m.map f).sort (· ≤ ·) = (m.sort (· ≤ ·)).map f := by
  refine Forest.sort_map_eq_map f (Multiset.sort_eq m _) ?_
  rw [List.pairwise_map]
  exact (Multiset.pairwise_sort m _).imp_of_mem fun ha hb hab =>
    hf ((Multiset.mem_sort _).1 ha) ((Multiset.mem_sort _).1 hb) hab

end Order

/-- When `f₁` and `f₂` order `S` alike, `f₂ = g ∘ f₁` on `S` for a map `g` that is strictly
increasing on the values of `f₁` on `S`. -/
theorem exists_strictMonoOn_of_lt_iff {ι : Type*} {S : Finset ι} {f₁ f₂ : ι → ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f₂ x < f₂ y ↔ f₁ x < f₁ y) :
    ∃ g : ℕ → ℕ, (∀ s ∈ S, f₂ s = g (f₁ s)) ∧ StrictMonoOn g ↑(S.image f₁) := by
  classical
  let g : ℕ → ℕ := fun a => if ha : ∃ s ∈ S, f₁ s = a then f₂ ha.choose else 0
  have hg : ∀ s ∈ S, f₂ s = g (f₁ s) := fun s hs => by
    have ha : ∃ s' ∈ S, f₁ s' = f₁ s := ⟨s, hs, rfl⟩
    rw [show g (f₁ s) = f₂ ha.choose from dite_eq_left ha]
    exact (Forest.eq_iff_eq_of_lt_iff h hs ha.choose_spec.1).2 ha.choose_spec.2.symm
  refine ⟨g, hg, fun a ha b hb hab => ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  rw [← hg s hs, ← hg t ht]
  exact (h s hs t ht).2 hab

/-! ### Renaming the seeds in messages and colours -/

/-- A message pair with its name passed through `g`. -/
def renameLex (g : ℕ → ℕ) (p : ℕ ×ₗ ℕ) : ℕ ×ₗ ℕ := toLex ((ofLex p).1, g (ofLex p).2)

/-- Renaming along a map strictly increasing on the names keeps the order of the pairs. -/
theorem renameLex_lt_iff {g : ℕ → ℕ} {A : Set ℕ} (hg : StrictMonoOn g A) {p q : ℕ ×ₗ ℕ}
    (hp : (ofLex p).2 ∈ A) (hq : (ofLex q).2 ∈ A) : renameLex g p < renameLex g q ↔ p < q := by
  obtain ⟨⟨t, a⟩, rfl⟩ : ∃ p' : ℕ × ℕ, toLex p' = p := ⟨ofLex p, rfl⟩
  obtain ⟨⟨u, b⟩, rfl⟩ : ∃ q' : ℕ × ℕ, toLex q' = q := ⟨ofLex q, rfl⟩
  simp only [renameLex, ofLex_toLex, Prod.Lex.toLex_lt_toLex] at hp hq ⊢
  rw [hg.lt_iff_lt hp hq]

/-- Renaming along a map strictly increasing on the names keeps the order of the pairs. -/
theorem renameLex_le_iff {g : ℕ → ℕ} {A : Set ℕ} (hg : StrictMonoOn g A) {p q : ℕ ×ₗ ℕ}
    (hp : (ofLex p).2 ∈ A) (hq : (ofLex q).2 ∈ A) : renameLex g p ≤ renameLex g q ↔ p ≤ q := by
  rw [← not_lt, ← not_lt, renameLex_lt_iff hg hq hp]

/-- The names occurring in a colour lie in `A`. -/
def NamesIn (A : Set ℕ) : Colour → Prop
  | .inl a => a ∈ A
  | .inr ps => ∀ p ∈ ps, p.2 ∈ A

variable {V H : Type*} (X : HEGraph V H) [DecidableEq V] [Fintype H] [DecidableEq H]

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A finite message carries the name of a seed. -/
theorem msgWalk_name_mem {S : Finset V} {nm : V → ℕ} {R : ℕ} {h : H} {p : ℕ ×ₗ ℕ}
    (hp : X.msgWalk S nm R h = p) : (ofLex p).2 ∈ S.image nm := by
  classical
  unfold msgWalk at hp
  obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_of_min hp)
  exact (mem_product.1 (mem_filter.1 hq).1).2

omit [DecidableEq H] in
/-- The incoming messages are finite and carry names of seeds. -/
theorem exists_of_mem_inMsgs {S : Finset V} {nm : V → ℕ} {R : ℕ} {v : V} {m : Msg}
    (hm : m ∈ X.inMsgs S nm R v) : ∃ p : ℕ ×ₗ ℕ, m = p ∧ (ofLex p).2 ∈ S.image nm := by
  obtain ⟨hm, hne⟩ := Multiset.mem_filter.1 hm
  obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hm
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 hne
  exact ⟨p, hp.symm, X.msgWalk_name_mem hp.symm⟩

variable {S : Finset V} {nm₁ nm₂ : V → ℕ} {g : ℕ → ℕ}

omit [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Messages for a renamed naming: the names pass through `g`. -/
theorem msgWalk_rename (hg : ∀ s ∈ S, nm₂ s = g (nm₁ s)) (hmono : StrictMonoOn g ↑(S.image nm₁))
    (R : ℕ) (h : H) :
    X.msgWalk S nm₂ R h = WithTop.map (renameLex g) (X.msgWalk S nm₁ R h) := by
  classical
  unfold msgWalk
  have hset : ((range (R + 1) ×ˢ S.image nm₂).filter fun p => X.Realizes S nm₂ h p.1 p.2) =
      ((range (R + 1) ×ˢ S.image nm₁).filter fun p => X.Realizes S nm₁ h p.1 p.2).image
        (Prod.map id g) := by
    ext ⟨t, a⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, Prod.exists, Prod.map, id,
      Prod.mk.injEq]
    simp only [Realizes]
    constructor
    · rintro ⟨⟨ht, -⟩, s, hs, rfl, hw⟩
      exact ⟨t, nm₁ s, ⟨⟨ht, s, hs, rfl⟩, s, hs, rfl, hw⟩, rfl, (hg s hs).symm⟩
    · rintro ⟨t, _, ⟨⟨ht, -⟩, s, hs, rfl, hw⟩, rfl, rfl⟩
      exact ⟨⟨ht, s, hs, (hg s hs)⟩, s, hs, hg s hs, hw⟩
  rw [hset, image_image]
  have hcomp : ((fun p => toLex p) ∘ Prod.map id g : ℕ × ℕ → ℕ ×ₗ ℕ) =
      renameLex g ∘ fun p => toLex p := rfl
  rw [hcomp, ← image_image, min_image_of_monotoneOn]
  intro p hp q hq hpq
  obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
  exact (renameLex_le_iff hmono (mem_product.1 (mem_filter.1 hp').1).2
    (mem_product.1 (mem_filter.1 hq').1).2).2 hpq

omit [DecidableEq H] in
/-- The incoming messages for a renamed naming. -/
theorem inMsgs_rename (hg : ∀ s ∈ S, nm₂ s = g (nm₁ s)) (hmono : StrictMonoOn g ↑(S.image nm₁))
    (R : ℕ) (v : V) :
    X.inMsgs S nm₂ R v = (X.inMsgs S nm₁ R v).map (WithTop.map (renameLex g)) := by
  unfold inMsgs
  have hf : X.msgWalk S nm₂ R = WithTop.map (renameLex g) ∘ X.msgWalk S nm₁ R :=
    funext fun h => X.msgWalk_rename hg hmono R h
  rw [hf, ← Multiset.map_map, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun m _ => by simp [WithTop.map_eq_top_iff]

omit [DecidableEq H] in
/-- Colours for a renamed naming: the names pass through `g`. -/
theorem colour_rename (hg : ∀ s ∈ S, nm₂ s = g (nm₁ s)) (hmono : StrictMonoOn g ↑(S.image nm₁))
    (R : ℕ) (v : V) :
    X.colour S nm₂ R v = Sum.map g (List.map (Prod.map id g)) (X.colour S nm₁ R v) := by
  unfold colour
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, ite_eq_left hv, hg v hv, Sum.map_inl]
  · rw [ite_eq_right hv, ite_eq_right hv, Sum.map_inr]
    have hmon : MonotoneOn (WithTop.map (renameLex g)) {m | m ∈ X.inMsgs S nm₁ R v} := by
      intro m hm m' hm' hle
      obtain ⟨p, rfl, hp⟩ := X.exists_of_mem_inMsgs hm
      obtain ⟨p', rfl, hp'⟩ := X.exists_of_mem_inMsgs hm'
      rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
      exact (renameLex_le_iff hmono hp hp').2 (WithTop.coe_le_coe.1 hle)
    rw [X.inMsgs_rename hg hmono, sort_map_of_monotoneOn hmon, ← List.map_take, List.map_map,
      List.map_map]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    obtain ⟨p, rfl, -⟩ :=
      X.exists_of_mem_inMsgs ((Multiset.mem_sort _).1 (List.mem_of_mem_take hm))
    rfl

omit [DecidableEq H] in
/-- The names in a colour are names of seeds. -/
theorem colour_namesIn (S : Finset V) (nm : V → ℕ) (R : ℕ) (v : V) :
    NamesIn ↑(S.image nm) (X.colour S nm R v) := by
  unfold colour
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    exact mem_coe.2 (mem_image_of_mem nm hv)
  · rw [ite_eq_right hv]
    simp only [NamesIn]
    intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, rfl, hq⟩ :=
      X.exists_of_mem_inMsgs ((Multiset.mem_sort _).1 (List.mem_of_mem_take hm))
    exact mem_coe.2 hq

end GraphLinear.HEGraph

namespace GraphLinear.Kernel

open Finset HEGraph

/-! ### The order of the colour keys -/

/-- Lists of pairs compare as their flattenings. -/
theorem flatMap_pair_lt_iff : ∀ {L M : List (ℕ × ℕ)},
    L.flatMap (fun p => [p.1, p.2]) < M.flatMap (fun p => [p.1, p.2]) ↔
      L.map toLex < M.map toLex
  | [], [] => by simp
  | [], _ :: _ => by simp [List.nil_lt_cons]
  | _ :: _, [] => by simp [List.not_lt_nil]
  | (t, a) :: L, (u, b) :: M => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.cons_lt_cons_iff, Prod.Lex.toLex_lt_toLex, toLex_inj, Prod.mk.injEq]
    rw [flatMap_pair_lt_iff]
    tauto

/-- Seed colours compare by their names. -/
theorem colourKey_inl_lt_inl {a b : ℕ} :
    colourKey (.inl a) < colourKey (.inl b) ↔ a < b := by
  simp [colourKey, colourFlag, colourList, Prod.Lex.toLex_lt_toLex, Lists.shortlexKey_lt_iff,
    List.cons_lt_cons_iff]

/-- Seed colours come first. -/
theorem colourKey_inl_lt_inr (a : ℕ) (ps : List (ℕ × ℕ)) :
    colourKey (.inl a) < colourKey (.inr ps) := by
  simp [colourKey, colourFlag, Prod.Lex.toLex_lt_toLex]

/-- The colours of the other vertices compare by their flattened lists of pairs. -/
theorem colourKey_inr_lt_inr {ps qs : List (ℕ × ℕ)} :
    colourKey (.inr ps) < colourKey (.inr qs) ↔
      Lists.shortlexKey (ps.flatMap fun p => [p.1, p.2]) <
        Lists.shortlexKey (qs.flatMap fun p => [p.1, p.2]) := by
  simp [colourKey, colourFlag, colourList, Prod.Lex.toLex_lt_toLex]

/-- A flattened list of pairs has twice their number of entries. -/
theorem length_flatMap_pair (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

/-- Renaming the names in colours along a map strictly increasing on the names keeps the order of
the colour keys. -/
theorem colourKey_rename_lt_iff {g : ℕ → ℕ} {A : Set ℕ} (hg : StrictMonoOn g A) :
    ∀ {c d : Colour}, NamesIn A c → NamesIn A d →
      (colourKey (Sum.map g (List.map (Prod.map id g)) c) <
          colourKey (Sum.map g (List.map (Prod.map id g)) d) ↔ colourKey c < colourKey d)
  | .inl a, .inl b, hc, hd => by
    simp only [Sum.map_inl, colourKey_inl_lt_inl]
    exact hg.lt_iff_lt hc hd
  | .inl a, .inr qs, _, _ => by
    simp only [Sum.map_inl, Sum.map_inr]
    exact iff_of_true (colourKey_inl_lt_inr _ _) (colourKey_inl_lt_inr _ _)
  | .inr ps, .inl b, _, _ => by
    simp only [Sum.map_inl, Sum.map_inr]
    exact iff_of_false (not_lt.2 (colourKey_inl_lt_inr _ _).le)
      (not_lt.2 (colourKey_inl_lt_inr _ _).le)
  | .inr ps, .inr qs, hc, hd => by
    simp only [Sum.map_inr, colourKey_inr_lt_inr, Lists.shortlexKey_lt_iff, length_flatMap_pair,
      List.length_map]
    rw [flatMap_pair_lt_iff, flatMap_pair_lt_iff, List.map_map, List.map_map]
    rw [Forest.map_lt_map_iff_of_lt_iff (S := {p : ℕ × ℕ | p.2 ∈ A})
      (g := fun p : ℕ × ℕ => toLex p) (fun p hp q hq => ?_) hc hd]
    exact renameLex_lt_iff hg hp hq

/-- `NamingSteps.colourKey_lt_iff`: for a naming `nm` whose values on the seeds are ordered like
the seed names, the colour keys are ordered as for the seed names. -/
theorem colourKey_lt_iff_of_lt_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} {nm : KVert G → ℕ}
    (h : ∀ x ∈ seeds G ℓ, ∀ y ∈ seeds G ℓ, nm x < nm y ↔ seedName G ℓ x < seedName G ℓ y)
    (x y : KVert G) :
    colourKey (chiWith G ℓ nm x) < colourKey (chiWith G ℓ nm y) ↔
      colourKey (chi G ℓ x) < colourKey (chi G ℓ y) := by
  obtain ⟨g, hg, hmono⟩ := exists_strictMonoOn_of_lt_iff h
  have hc : ∀ z, chiWith G ℓ nm z = Sum.map g (List.map (Prod.map id g)) (chi G ℓ z) :=
    fun z => (kernel G).colour_rename hg hmono _ z
  rw [hc, hc]
  exact colourKey_rename_lt_iff hmono ((kernel G).colour_namesIn _ _ _ x)
    ((kernel G).colour_namesIn _ _ _ y)

/-- The robustness of the naming holds. -/
theorem namingSteps : NamingSteps := ⟨colourKey_lt_iff_of_lt_iff⟩

end GraphLinear.Kernel
