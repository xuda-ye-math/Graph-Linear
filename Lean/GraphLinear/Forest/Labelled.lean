import GraphLinear.Forest.CanonTrav

/-!
# Labelled trees of canonical traversals depend only on the codes

The labelled list of a traversal records, at each position, the mark and the position of the
parent. The traversal of a subtree is its root followed by the traversals of the subtrees of the
children; inside a block every parent is in the block, except the parent of the block's root,
which is the root of the subtree (at position `0`) or nothing for the trees of a forest. Hence the
labelled list is assembled from the labelled lists of the blocks, each shifted to its offset
(`glue`). Canonical traversals list the children in nondecreasing code order, so equal codes give
blocks with equal codes in the same order, and by induction equal labelled lists (records
lem::forest). The same holds for canonical traversals of forests with equal multisets of root
codes.
-/

namespace GraphLinear.Forest

open Finset

/-- A labelled entry of a block placed at offset `o`: positions inside the block move by `o`,
and a missing parent becomes `ext`. -/
def shiftEntry (ext : Option ℕ) (o : ℕ) (e : ℕ × Option ℕ) : ℕ × Option ℕ :=
  (e.1, e.2.elim ext fun j => some (j + o))

/-- The concatenation of labelled blocks from the offset `o` on, each block shifted to its
offset. -/
def glue (ext : Option ℕ) : ℕ → List (List (ℕ × Option ℕ)) → List (ℕ × Option ℕ)
  | _, [] => []
  | o, L :: Ls => L.map (shiftEntry ext o) ++ glue ext (o + L.length) Ls

/-- In a list without repetitions, the position of an element is where it stands. -/
theorem idxOf?_eq_some_iff_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (h : l.Nodup) {a : α} {i : ℕ} : l.idxOf? a = some i ↔ l[i]? = some a := by
  rw [List.idxOf?_eq_some_iff, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hi, ha, -⟩
    exact ⟨hi, ha⟩
  · rintro ⟨hi, rfl⟩
    refine ⟨hi, rfl, fun j hj hji => ?_⟩
    have := (List.Nodup.getElem_inj_iff h).1 hji
    omega

/-- Lists related elementwise to lists with equal images have equal images, when related
elements with equal images have related elements with equal images. -/
theorem map_eq_map_of_forall₂ {α α' β β' γ δ : Type*} {R : α → β → Prop} {R' : α' → β' → Prop}
    {f : α → γ} {f' : α' → γ} {g : β → δ} {g' : β' → δ}
    (H : ∀ a b a' b', R a b → R' a' b' → f a = f' a' → g b = g' b') {l : List α} {l' : List α'}
    {m : List β} {m' : List β'} (h : List.Forall₂ R l m) (h' : List.Forall₂ R' l' m')
    (hl : l.map f = l'.map f') : m.map g = m'.map g' := by
  induction h generalizing l' m' with
  | nil =>
    cases h' with
    | nil => rfl
    | cons => simp at hl
  | cons hab _ ih =>
    cases h' with
    | nil => simp at hl
    | cons hab' t' =>
      simp only [List.map_cons, List.cons.injEq] at hl ⊢
      exact ⟨H _ _ _ _ hab hab' hl.1, ih t' hl.2⟩

namespace RForest

variable {N N' : ℕ} {F : RForest N} {F' : RForest N'}

/-! ### Assembling labelled lists from blocks -/

/-- The entries of a block inside a longer list are the entries of the block alone, shifted. -/
theorem map_entry_block {A t B : List (Fin N)} (hnd : (A ++ t ++ B).Nodup) (ext : Option ℕ)
    (h : ∀ x ∈ t, (F.parent x).bind (fun p => t.idxOf? p) = none →
      (F.parent x).bind (fun p => (A ++ t ++ B).idxOf? p) = ext) :
    t.map (fun x => (F.mark x, (F.parent x).bind fun p => (A ++ t ++ B).idxOf? p)) =
      (F.labelled t).map (shiftEntry ext A.length) := by
  have htnd : t.Nodup := hnd.of_append_left.of_append_right
  rw [labelled, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp, shiftEntry, Prod.mk.injEq, true_and]
  cases hloc : (F.parent x).bind (fun p => t.idxOf? p) with
  | none => exact h x hx hloc
  | some j =>
    obtain ⟨p, hp, hpj⟩ : ∃ p, F.parent x = some p ∧ t.idxOf? p = some j := by
      cases hpx : F.parent x with
      | none =>
        rw [hpx] at hloc
        simp at hloc
      | some p =>
        rw [hpx] at hloc
        exact ⟨p, rfl, hloc⟩
    rw [hp]
    show (A ++ t ++ B).idxOf? p = some (j + A.length)
    rw [idxOf?_eq_some_iff_of_nodup hnd]
    rw [idxOf?_eq_some_iff_of_nodup htnd] at hpj
    have hj : j < t.length := (List.getElem?_eq_some_iff.1 hpj).1
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
      List.getElem?_append_left hj, hpj]

/-- The entries of consecutive blocks after a prefix are the glued labelled blocks. -/
theorem map_entry_flatten (ext : Option ℕ) : ∀ (pre : List (Fin N)) (ts : List (List (Fin N))),
    (pre ++ ts.flatten).Nodup →
    (∀ t ∈ ts, ∀ x ∈ t, (F.parent x).bind (fun p => t.idxOf? p) = none →
      (F.parent x).bind (fun p => (pre ++ ts.flatten).idxOf? p) = ext) →
    ts.flatten.map (fun x => (F.mark x, (F.parent x).bind fun p =>
      (pre ++ ts.flatten).idxOf? p)) = glue ext pre.length (ts.map F.labelled)
  | _, [], _, _ => rfl
  | pre, t :: ts, hnd, h => by
    simp only [List.flatten_cons, ← List.append_assoc] at hnd h ⊢
    rw [List.map_append, map_entry_block hnd ext fun x hx hl => h t List.mem_cons_self x hx hl,
      map_entry_flatten ext (pre ++ t) ts hnd fun t' ht' x hx hl =>
        h t' (List.mem_cons_of_mem _ ht') x hx hl]
    simp [glue, labelled]

/-- The labelled list of a root followed by blocks. -/
theorem labelled_cons_flatten {v : Fin N} {ts : List (List (Fin N))}
    (hnd : (v :: ts.flatten).Nodup)
    (h : ∀ t ∈ ts, ∀ x ∈ t, (F.parent x).bind (fun p => t.idxOf? p) = none →
      F.parent x = some v) :
    F.labelled (v :: ts.flatten) =
      (F.mark v, (F.parent v).bind fun p => (v :: ts.flatten).idxOf? p) ::
        glue (some 0) 1 (ts.map F.labelled) := by
  have := map_entry_flatten (F := F) (some 0) [v] ts hnd fun t ht x hx hl => by
    rw [h t ht x hx hl]
    simp [List.idxOf?_cons]
  rw [labelled, List.map_cons]
  simpa using this

/-- The labelled list of consecutive blocks. -/
theorem labelled_flatten {ts : List (List (Fin N))} (hnd : ts.flatten.Nodup)
    (h : ∀ t ∈ ts, ∀ x ∈ t, (F.parent x).bind (fun p => t.idxOf? p) = none →
      F.parent x = none) :
    F.labelled ts.flatten = glue none 0 (ts.map F.labelled) := by
  have := map_entry_flatten (F := F) none [] ts hnd fun t ht x hx hl => by
    rw [h t ht x hx hl]
    rfl
  simp only [List.nil_append, List.length_nil] at this
  exact this

/-- Inside the traversal of a subtree, only the root may have its parent outside. -/
theorem eq_of_bind_idxOf?_eq_none (hF : F.Acyclic) {c x : Fin N} {t : List (Fin N)}
    (ht : ∀ y, y ∈ t ↔ y ∈ F.desc c) (hx : x ∈ t)
    (hl : (F.parent x).bind (fun p => t.idxOf? p) = none) : x = c := by
  by_contra hne
  obtain ⟨p, hp, hpc⟩ := exists_parent_mem_desc hF ((ht x).1 hx) hne
  rw [hp] at hl
  have hl' : t.idxOf? p = none := hl
  exact List.idxOf?_eq_none_iff.1 hl' ((ht p).2 hpc)

/-- The root of a traversal of a subtree has no parent inside it. -/
theorem bind_idxOf?_root (hF : F.Acyclic) {v : Fin N} {τ : List (Fin N)}
    (hτ : ∀ y, y ∈ τ ↔ y ∈ F.desc v) : (F.parent v).bind (fun p => τ.idxOf? p) = none := by
  cases hp : F.parent v with
  | none => rfl
  | some p =>
    exact List.idxOf?_eq_none_iff.2 fun h => parent_not_mem_desc hF hp ((hτ p).1 h)

/-! ### Equal codes give equal labelled lists -/

/-- Traversals (with any fuel) of subtrees with equal codes give equal labelled lists. -/
theorem labelled_eq_of_travAux (hF : F.Acyclic) (hF' : F'.Acyclic) {k k' : ℕ} {v : Fin N}
    {w : Fin N'} {τ : List (Fin N)} {τ' : List (Fin N')} (h : F.travAux k v τ)
    (h' : F'.travAux k' w τ') (hc : F.code v = F'.code w) : F.labelled τ = F'.labelled τ' := by
  induction k generalizing k' v w τ τ' with
  | zero => exact h.elim
  | succ k ih =>
    cases k' with
    | zero => exact h'.elim
    | succ k' =>
      have hs := travAux_spec hF h
      have hs' := travAux_spec hF' h'
      obtain ⟨cs, ts, hcs, hcsm, hsort, hts, rfl⟩ := h
      obtain ⟨cs', ts', hcs', hcsm', hsort', hts', rfl⟩ := h'
      rw [code_eq_node hF, code_eq_node hF'] at hc
      obtain ⟨hm, hcodes⟩ := (node_inj (by simpa using fun c _ => isCode_code hF c)
        (by simpa using fun c _ => isCode_code hF' c)).1 hc
      have hval : (cs : Multiset (Fin N)) = (F.children v).val :=
        (Multiset.Nodup.ext (Multiset.coe_nodup.2 hcs) (F.children v).nodup).2 fun c => by
          simpa using hcsm c
      have hval' : (cs' : Multiset (Fin N')) = (F'.children w).val :=
        (Multiset.Nodup.ext (Multiset.coe_nodup.2 hcs') (F'.children w).nodup).2 fun c => by
          simpa using hcsm' c
      have hmap : cs.map F.code = cs'.map F'.code := by
        refine List.Perm.eq_of_pairwise' hsort hsort' (Multiset.coe_eq_coe.1 ?_)
        rw [← Multiset.map_coe, ← Multiset.map_coe, hval, hval', hcodes]
      have hlab : ts.map F.labelled = ts'.map F'.labelled :=
        map_eq_map_of_forall₂ (f := F.code) (f' := F'.code) (g := F.labelled)
          (g' := F'.labelled) (fun _ _ _ _ ha hb hab => ih ha hb hab) hts hts' hmap
      have hblock : ∀ {M j : ℕ} {G : RForest M} {u : Fin M} {us : List (Fin M)}
          {ss : List (List (Fin M))}, G.Acyclic → (∀ c, c ∈ us ↔ c ∈ G.children u) →
          List.Forall₂ (G.travAux j) us ss → ∀ t ∈ ss, ∀ x ∈ t,
            (G.parent x).bind (fun p => t.idxOf? p) = none → G.parent x = some u := by
        intro M j G u us ss hG hus hss t ht x hx hl
        obtain ⟨c, hc, hct⟩ := forall₂_exists_of_mem_right hss ht
        rw [eq_of_bind_idxOf?_eq_none hG (travAux_spec hG hct).2.1 hx hl]
        exact mem_children.1 ((hus c).1 hc)
      rw [labelled_cons_flatten hs.1 (hblock hF hcsm hts),
        labelled_cons_flatten hs'.1 (hblock hF' hcsm' hts'), bind_idxOf?_root hF hs.2.1,
        bind_idxOf?_root hF' hs'.2.1, hm, hlab]

/-- Canonical traversals of forests with equal multisets of root codes give equal labelled
lists. -/
theorem labelled_eq_of_isCanonForestTrav (hF : F.Acyclic) (hF' : F'.Acyclic)
    {τ : List (Fin N)} {τ' : List (Fin N')} (h : F.IsCanonForestTrav τ)
    (h' : F'.IsCanonForestTrav τ') (hc : F.roots.val.map F.code = F'.roots.val.map F'.code) :
    F.labelled τ = F'.labelled τ' := by
  have hnd := (h.nodup_mem hF).1
  have hnd' := (h'.nodup_mem hF').1
  obtain ⟨rs, hrs, hrsm, hsort, ts, hts, rfl⟩ := h
  obtain ⟨rs', hrs', hrsm', hsort', ts', hts', rfl⟩ := h'
  have hval : (rs : Multiset (Fin N)) = F.roots.val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 hrs) F.roots.nodup).2 fun c => by
      simpa using hrsm c
  have hval' : (rs' : Multiset (Fin N')) = F'.roots.val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 hrs') F'.roots.nodup).2 fun c => by
      simpa using hrsm' c
  have hmap : rs.map F.code = rs'.map F'.code := by
    refine List.Perm.eq_of_pairwise' hsort hsort' (Multiset.coe_eq_coe.1 ?_)
    rw [← Multiset.map_coe, ← Multiset.map_coe, hval, hval', hc]
  have hlab : ts.map F.labelled = ts'.map F'.labelled :=
    map_eq_map_of_forall₂ (f := F.code) (f' := F'.code) (g := F.labelled) (g' := F'.labelled)
      (fun _ _ _ _ ha hb hab => labelled_eq_of_travAux hF hF' ha hb hab) hts hts' hmap
  have hblock : ∀ {M : ℕ} {G : RForest M} {us : List (Fin M)} {ss : List (List (Fin M))},
      G.Acyclic → (∀ r, r ∈ us ↔ r ∈ G.roots) → List.Forall₂ G.IsCanonTrav us ss →
        ∀ t ∈ ss, ∀ x ∈ t, (G.parent x).bind (fun p => t.idxOf? p) = none →
          G.parent x = none := by
    intro M G us ss hG hus hss t ht x hx hl
    obtain ⟨r, hr, hrt⟩ := forall₂_exists_of_mem_right hss ht
    rw [eq_of_bind_idxOf?_eq_none hG (hrt.nodup_mem hG).2.1 hx hl]
    exact mem_roots.1 ((hus r).1 hr)
  rw [labelled_flatten hnd (hblock hF hrsm hts), labelled_flatten hnd' (hblock hF' hrsm' hts'),
    hlab]

end RForest

end GraphLinear.Forest
