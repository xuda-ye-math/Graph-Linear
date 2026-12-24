import GraphLinear.Kernel.CycBlock
import GraphLinear.Kernel.Pieces
import GraphLinear.Kernel.RestoreBlocks
import GraphLinear.KernelMachine.CycLocal

/-!
# The block of the pure cycles from readings of the cycles

`kernel prop::completion` step 4 with records lem::necklaces. Let `cs` list every pure cycle once
as a cyclic reading (`CycReadings`): consecutive vertices adjacent in the core graph, every core
edge at a vertex of the reading joining consecutive vertices, each reading the least of the
readings of its cycle as a word of the depth-`0` ranks `coreRank` (its own dihedral minimum), and
the readings in nondecreasing shortlex order of these words. Writing every cycle vertex of every
reading followed by a canonical traversal of its decorated tree gives a block of the pure cycles
(`isPartBlock_of_readings`).

The local instance is enumerated by the output itself, so that the labelling is the identity: the
necklaces on `Fin k` have the readings as cycles and as forest the decoration forest restricted
to the part (all marks `0`), whose codes compare as those of the decoration forest (all marks
`1`, `CycLocal.IsPull.code_lt_iff`), hence as the depth-`0` ranks on the cycle vertices.
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Necklace

namespace CycLink

/-- A list whose elements are images is the image of a list. -/
theorem exists_map_eq {α β : Type*} {f : α → β} :
    ∀ {l : List β}, (∀ x ∈ l, ∃ a, f a = x) → ∃ l' : List α, l'.map f = l
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨a, rfl⟩ := h x (by simp)
    obtain ⟨l', rfl⟩ := exists_map_eq (l := l) fun y hy => h y (by simp [hy])
    exact ⟨a :: l', rfl⟩

/-- A word is its own canonical dihedral word exactly when it is at most all its dihedral
words. -/
theorem dihedralMin_eq_self_iff {β : Type*} [LinearOrder β] (u : List β) :
    dihedralMin u = u ↔ ∀ v ∈ dihedralWords u, u ≤ v := by
  constructor
  · intro h v hv
    rw [← h]
    exact (dihedralMin_spec u).2 v hv
  · intro h
    refine le_antisymm ((dihedralMin_spec u).2 u ?_) (h _ (dihedralMin_spec u).1)
    simpa using (rotate_mem_dihedralWords u 0).1

/-- Two keys with the same strict order on the letters agree on which words are their own
canonical dihedral words. -/
theorem dihedralMin_eq_self_iff_of_lt_iff {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {f : α → β} {g : α → γ} {S : Set α} (hfg : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y)
    {w : List α} (hw : ∀ x ∈ w, x ∈ S) :
    dihedralMin (w.map f) = w.map f ↔ dihedralMin (w.map g) = w.map g := by
  have hmem : ∀ v ∈ dihedralWords w, ∀ x ∈ v, x ∈ S := by
    intro v hv x hx
    obtain ⟨i, -, rfl | rfl⟩ := mem_dihedralWords.1 hv
    · exact hw x (List.mem_rotate.1 hx)
    · exact hw x (List.mem_reverse.1 (List.mem_rotate.1 hx))
  rw [dihedralMin_eq_self_iff, dihedralMin_eq_self_iff, dihedralWords_map, dihedralWords_map]
  simp only [List.forall_mem_map]
  refine forall₂_congr fun v hv => ?_
  rw [← not_lt, ← not_lt, Forest.map_lt_map_iff_of_lt_iff hfg (hmem v hv) hw]

/-- Two keys with the same strict order on the letters give the same shortlex order on
words. -/
theorem shortlexKey_le_iff_of_lt_iff {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {f : α → β} {g : α → γ} {S : Set α} (hfg : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y)
    {u v : List α} (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ S) :
    Lists.shortlexKey (u.map f) ≤ Lists.shortlexKey (v.map f) ↔
      Lists.shortlexKey (u.map g) ≤ Lists.shortlexKey (v.map g) := by
  rw [← not_lt, ← not_lt, Lists.shortlexKey_lt_iff, Lists.shortlexKey_lt_iff,
    Forest.map_lt_map_iff_of_lt_iff hfg hv hu]
  simp

end CycLink

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- **Readings of the pure cycles** (`kernel prop::completion` step 4): every vertex of a pure
cycle lies on exactly one reading; consecutive vertices of a reading are adjacent in the core
graph and every core edge at a vertex of a reading joins consecutive vertices; every reading is
its own canonical dihedral word of depth-`0` ranks, and the readings come in nondecreasing
shortlex order of these words. -/
structure CycReadings (cs : List (List (Fin n))) : Prop where
  /-- No vertex is listed twice. -/
  nodup : cs.flatten.Nodup
  /-- The listed vertices are the vertices of the pure cycles. -/
  mem : ∀ v, v ∈ cs.flatten ↔ IsCycleVertex G v
  /-- Every reading has at least three vertices. -/
  len : ∀ c ∈ cs, 3 ≤ c.length
  /-- The core edges at a vertex of a reading join consecutive vertices. -/
  adj : ∀ c ∈ cs, ∀ a ∈ c, ∀ b, CycAdj c a b ↔ (coreGraph G).Adj a b
  /-- Every reading is its own canonical dihedral word of ranks. -/
  min : ∀ c ∈ cs, dihedralMin (c.map (coreRank G)) = c.map (coreRank G)
  /-- The readings come in nondecreasing shortlex order of their words. -/
  sorted : (cs.map fun c => Lists.shortlexKey (c.map (coreRank G))).Pairwise (· ≤ ·)

/-- The part of the pure cycles is closed under reachability. -/
theorem mem_cycPart_of_reachable {v w : Fin n} (hv : v ∈ cycPart G) (h : G.Reachable v w) :
    w ∈ cycPart G := by
  obtain ⟨c, hc, hvc⟩ := (mem_cycPart G).1 hv
  exact (mem_cycPart G).2 ⟨c, hc, h.symm.trans hvc⟩

/-- A core vertex of the part of the pure cycles lies on a pure cycle. -/
theorem isCycleVertex_of_mem_cycPart {v : Fin n} (hv : v ∈ cycPart G) (hc : v ∈ core G) :
    IsCycleVertex G v := by
  obtain ⟨c, hcc, hvc⟩ := (mem_cycPart G).1 hv
  exact IsCycleVertex.of_reachable G hcc hvc hc

/-- No vertex of the part of the pure cycles lies on a free tree. -/
theorem notMem_freePart_of_mem_cycPart {v : Fin n} (hv : v ∈ cycPart G) : v ∉ freePart G := by
  intro hf
  obtain ⟨hvc, hfree⟩ := (mem_freePart G).1 hf
  obtain ⟨c, hc, hvc'⟩ := (mem_cycPart G).1 hv
  obtain ⟨c', hatt, -⟩ := exists_isAttachedAt_cycle_of_reachable G hc hvc' hvc
  exact hfree c' hatt

/-- The vertices of the trees of the decoration forest at the pure cycle vertices form the part
of the pure cycles. -/
theorem mem_cycPart_iff_desc (v : Fin n) :
    v ∈ cycPart G ↔ ∃ r, IsCycleVertex G r ∧ v ∈ (decoForest G).desc r := by
  constructor
  · intro hv
    obtain ⟨c, hc, hvc⟩ := (mem_cycPart G).1 hv
    by_cases hcore : v ∈ core G
    · exact ⟨v, IsCycleVertex.of_reachable G hc hvc hcore, Forest.RForest.mem_desc_self v⟩
    · obtain ⟨c', hatt, hc'⟩ := exists_isAttachedAt_cycle_of_reachable G hc hvc hcore
      exact ⟨c', hc', (mem_desc_decoForest G hc'.1 v).2 (Or.inr hatt)⟩
  · rintro ⟨r, hr, hv⟩
    rcases (mem_desc_decoForest G hr.1 v).1 hv with rfl | hatt
    · exact (mem_cycPart G).2 ⟨v, hr, SimpleGraph.Reachable.refl v⟩
    · exact (mem_cycPart G).2 ⟨r, hr, IsAttachedAt.reachable G hatt⟩

/-- The output of the readings lists the part of the pure cycles once. -/
theorem nodup_mem_of_readings {cs : List (List (Fin n))} (h : CycReadings G cs)
    {tr : Fin n → List (Fin n)} (htr : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) :
    (cs.flatMap fun c => c.flatMap tr).Nodup ∧
      ∀ v, v ∈ cs.flatMap (fun c => c.flatMap tr) ↔ v ∈ cycPart G := by
  have hF := decoForest_acyclic G
  have he : cs.flatMap (fun c => c.flatMap tr) = (cs.flatten.map tr).flatten := by
    simp [List.flatMap, List.map_flatten, List.flatten_flatten, Function.comp_def]
  have hcore : ∀ r ∈ cs.flatten, r ∈ core G := fun r hr => ((h.mem r).1 hr).1
  obtain ⟨hnd, hmem⟩ := Forest.RForest.nodup_flatten_of_forall₂ hF h.nodup
    (fun r hr => Forest.RForest.mem_roots.2 (decoForest_parent_of_mem_core G (hcore r hr)))
    (us := cs.flatten.map tr) (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun r hr =>
      ⟨((htr r (hcore r hr)).nodup_mem hF).1, ((htr r (hcore r hr)).nodup_mem hF).2.1⟩))
  refine ⟨he ▸ hnd, fun v => ?_⟩
  rw [he, hmem, mem_cycPart_iff_desc]
  simp only [h.mem]

/-- **The block of the pure cycles from readings**: every cycle vertex of every reading followed
by a canonical traversal of its decorated tree. -/
theorem isPartBlock_of_readings {cs : List (List (Fin n))} (h : CycReadings G cs)
    {tr : Fin n → List (Fin n)} (htr : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (tr v)) :
    IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G)
      (cs.flatMap fun c => c.flatMap tr) := by
  classical
  set out := cs.flatMap fun c => c.flatMap tr with hout
  set F := decoForest G with hFdef
  have hF : F.Acyclic := decoForest_acyclic G
  obtain ⟨hnd, hmemO⟩ := nodup_mem_of_readings G h htr
  set k := out.length
  let ι : Fin k → Fin n := out.get
  have hι : Function.Injective ι := List.nodup_iff_injective_get.1 hnd
  have hrange : ∀ v, v ∈ out ↔ ∃ a, ι a = v := fun v => List.mem_iff_get
  have hS : ∀ v, v ∈ cycPart G ↔ ∃ a, ι a = v := fun v => (hmemO v).symm.trans (hrange v)
  have hιS : ∀ a, ι a ∈ cycPart G := fun a => (hS _).2 ⟨a, rfl⟩
  -- the restricted forest
  let F' : Forest.RForest k :=
    ⟨fun a => if hp : ∃ b, F.parent (ι a) = some (ι b) then some hp.choose else none,
      fun _ => 0⟩
  have hpull : CycLocal.IsPull F F' ι := by
    refine ⟨hι, fun a b => ?_, fun a p hp => ?_, fun a c hc => ?_⟩
    · constructor
      · intro hab
        change (if hp : ∃ b, F.parent (ι a) = some (ι b) then some hp.choose else none) =
          some b at hab
        split_ifs at hab with hp
        rw [← Option.some_injective _ hab]
        exact hp.choose_spec
      · intro hab
        have hp : ∃ b', F.parent (ι a) = some (ι b') := ⟨b, hab⟩
        change (if hp : ∃ b, F.parent (ι a) = some (ι b) then some hp.choose else none) = some b
        rw [dite_eq_left_of_eq_true (eq_true hp)]
        exact congrArg some (hι (Option.some_injective _ (hp.choose_spec.symm.trans hab)))
    · exact (hS p).1 (mem_cycPart_of_reachable G (hιS a)
        (adj_of_decoForest_parent G hp).reachable)
    · exact (hS c).1 (mem_cycPart_of_reachable G (hιS a)
        (adj_of_decoForest_parent G hc).reachable.symm)
  have hF' : F'.Acyclic := hpull.acyclic hF
  have hm : ∀ a b, F'.mark a < F'.mark b ↔ F.mark (ι a) < F.mark (ι b) := fun a b => by
    simp [F', hFdef, decoForest, Forest.rootAt]
  -- the order of the codes on the cycle vertices is the order of the depth-0 ranks
  set S : Set (Fin k) := {a | ι a ∈ core G}
  have hcode : ∀ x ∈ S, ∀ y ∈ S, F'.code x < F'.code y ↔
      (fun a => coreRank G (ι a)) x < (fun a => coreRank G (ι a)) y := by
    intro x hx y _
    rw [hpull.code_lt_iff hF hm]
    exact (Rank.rankIn_lt_rankIn_iff (mem_image_of_mem _ hx)).symm
  -- the lifted readings and traversals
  obtain ⟨cs', hcs'⟩ : ∃ cs' : List (List (Fin k)), cs'.map (List.map ι) = cs := by
    refine CycLink.exists_map_eq fun c hc => CycLink.exists_map_eq fun x hx => (hS x).1 ?_
    exact (mem_cycPart G).2 ⟨x, (h.mem x).1 (List.mem_flatten.2 ⟨c, hc, hx⟩),
      SimpleGraph.Reachable.refl x⟩
  have hflat : cs'.flatten.map ι = cs.flatten := by rw [← hcs', List.map_flatten]
  have hmem' : ∀ a, a ∈ cs'.flatten ↔ IsCycleVertex G (ι a) := fun a => by
    rw [← h.mem, ← hflat, List.mem_map]
    exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, e⟩ => hι e ▸ hb⟩
  have hcS : ∀ c' ∈ cs', ∀ a ∈ c', a ∈ S := fun c' hc' a ha =>
    ((hmem' a).1 (List.mem_flatten.2 ⟨c', hc', ha⟩)).1
  have htr' : ∀ a, ∃ τ' : List (Fin k), ι a ∈ core G →
      τ'.map ι = tr (ι a) ∧ F'.IsCanonTrav a τ' := by
    intro a
    by_cases ha : ι a ∈ core G
    · obtain ⟨τ', h1, h2⟩ := hpull.isCanonTrav hF hm (htr _ ha)
      exact ⟨τ', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h' => absurd h' ha⟩
  choose tr' htr' using htr'
  -- the necklaces
  let X : Necklaces k := ⟨cs', F'⟩
  have hroot : ∀ a, F'.parent a = none ↔ a ∈ cs'.flatten := by
    intro a
    rw [hpull.parent_eq_none_iff, hmem', ← Forest.RForest.mem_roots, hFdef,
      decoForest_roots, mem_union]
    constructor
    · rintro (hc | hf)
      · exact isCycleVertex_of_mem_cycPart G (hιS a) hc
      · exact absurd hf (notMem_freePart_of_mem_cycPart G (hιS a))
    · exact fun hc => Or.inl hc.1
  have hWF : X.WellFormed := by
    refine ⟨List.Nodup.of_map ι (hflat ▸ h.nodup), fun c' hc' => ?_, hF', fun a => ?_⟩
    · have := h.len _ (hcs' ▸ List.mem_map_of_mem hc')
      simpa using this
    · exact hroot a
  have hcyc : ∀ c' ∈ X.cycles, c'.map F'.code = X.cycleCode c' := by
    intro c' hc'
    have hmin := h.min _ (hcs' ▸ List.mem_map_of_mem hc')
    rw [List.map_map] at hmin
    exact ((CycLink.dihedralMin_eq_self_iff_of_lt_iff hcode (hcS c' hc')).2 hmin).symm
  have hG : X.toMGraph = localMGraph G ι := by
    refine Forest.MGraph.ext ?_ rfl
    ext a b
    rw [Necklaces.adj_toMGraph]
    change _ ↔ G.Adj (ι a) (ι b)
    constructor
    · rintro ⟨-, ⟨c', hc', hab⟩ | hab | hab⟩
      · have hc := hcs' ▸ List.mem_map_of_mem (f := List.map ι) hc'
        have hab' := (cycAdj_map_iff hι).2 hab
        exact ((h.adj _ hc (ι a) (List.mem_map_of_mem hab.mem_left) (ι b)).1 hab').1
      · exact adj_of_decoForest_parent G ((hpull.par a b).1 hab)
      · exact (adj_of_decoForest_parent G ((hpull.par b a).1 hab)).symm
    · intro hab
      refine ⟨fun e => hab.ne (congrArg ι e), ?_⟩
      by_cases hc : ι a ∈ core G ∧ ι b ∈ core G
      · left
        have hca : IsCycleVertex G (ι a) := isCycleVertex_of_mem_cycPart G (hιS a) hc.1
        obtain ⟨c', hc', hac'⟩ := List.mem_flatten.1 ((hmem' a).2 hca)
        refine ⟨c', hc', (cycAdj_map_iff hι).1 ?_⟩
        exact (h.adj _ (hcs' ▸ List.mem_map_of_mem hc') (ι a) (List.mem_map_of_mem hac')
          (ι b)).2 ⟨hab, hc⟩
      · right
        rcases decoForest_parent_of_adj G ⟨hab, hc⟩ (notMem_freePart_of_mem_cycPart G (hιS a))
          with hp | hp
        · exact Or.inl ((hpull.par a b).2 hp)
        · exact Or.inr ((hpull.par b a).2 hp)
  -- the traversal
  set ts := cs'.map fun c' => (c'.map tr').flatten
  have hts : ts.flatten = List.finRange k := by
    refine List.map_injective_iff.2 hι ?_
    rw [show (List.finRange k).map ι = out from List.map_get_finRange out, hout, ← hcs']
    simp only [ts, List.map_flatten, List.map_map, List.flatMap]
    congr 1
    refine List.map_congr_left fun c' hc' => ?_
    simp only [Function.comp_apply, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    exact ((htr' a) (hcS c' hc' a ha)).1
  have hX : X.IsTrav (List.finRange k) := by
    refine ⟨cs', ts, List.Perm.refl _, ?_, ?_, hts.symm⟩
    · have hs := h.sorted
      rw [← hcs', List.map_map, List.pairwise_map] at hs
      rw [List.pairwise_map]
      refine hs.imp_of_mem fun {c₁ c₂} h₁ h₂ hle => ?_
      rw [← hcyc c₁ h₁, ← hcyc c₂ h₂, CycLink.shortlexKey_le_iff_of_lt_iff hcode (hcS c₁ h₁)
        (hcS c₂ h₂)]
      simpa [List.map_map, Function.comp_def] using hle
    · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c' hc' => ?_)
      refine ⟨c', c'.map tr', DihedralEquiv.refl _, hcyc c' hc', ?_, rfl⟩
      exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha =>
        ((htr' a) (hcS c' hc' a ha)).2)
  refine ⟨k, ι, 1, hι, hS, ⟨X, hWF, hG, List.finRange k, hX, fun v => by simp⟩, ?_⟩
  simp only [inv_one, Equiv.Perm.coe_one, id_eq]
  exact (List.ofFn_get out).symm

end GraphLinear.KernelMachine
