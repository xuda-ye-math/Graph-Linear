import GraphLinear.Isolation.Explore
import GraphLinear.Trials.ProbeRun

/-!
# Isolation: the invariants of the exploration

`isolation lem::boundary`, steps B1 to B4, for a matrix symmetric on `V` and a starting set `C`
that is a union of cells of the starting partition: `W` stays a union of current cells (B1); a
hit stays outside `W`, every cell is complete or anticomplete to it, and every point added to
`W` is a queried miss (B2); the hits are at most the cells inside `W` (B3, the potential
`|W| - #cells ≥ 0`); every full round adds a point (B4). These are the fields of `Inv`, kept by
every step of the run (`inv_run`). Consequences: the exploration queries distinct points
(`explorer_fresh`), stops after at most `n` queries (`expNext_expFinal`),
`|W| ≤ |C| + misses` and `hits ≤ |C| + misses` (`Inv.card_W_le`,
`Inv.hits_le`) and the events are at most the queries (`Inv.events_le`).
-/

namespace GraphLinear

open Finset

namespace Isolation

open Blocks Samples Scales

open Probe ProbeRun

variable {n : ℕ}

variable {B : Mat n} {V : Finset (Fin n)}

/-- **The invariants of the exploration** started at `C` (`lem::boundary`, steps B1-B4). -/
structure Inv (B : Mat n) (V C : Finset (Fin n)) (s : ExpState n) : Prop where
  /-- `C ⊆ W`. -/
  subW : C ⊆ s.W
  /-- `W ⊆ V`. -/
  subV : s.W ⊆ V
  /-- B1: `W` is a union of current cells. -/
  union : IsUnionOn V s.col s.W
  /-- The queried points are active. -/
  histV : ∀ q ∈ s.hist, q.1 ∈ V
  /-- The queried points are distinct. -/
  nodup : (s.hist.map Prod.fst).Nodup
  /-- B2: a hit stays outside `W`. -/
  hitOut : ∀ y, (y, true) ∈ s.hist → y ∉ s.W
  /-- B2: every cell is complete or anticomplete to a hit. -/
  hitHom : ∀ y, (y, true) ∈ s.hist → ∀ z ∈ V, ∀ z' ∈ V, s.col z = s.col z' → B z y = B z' y
  /-- B2: every point added to `W` is a queried miss. -/
  added : ∀ y ∈ s.W, y ∉ C → (y, false) ∈ s.hist
  /-- B3 (`Φ = |W| - #cells ≥ 0` falls with every hit and rises by at most one per added
  point; with `Φ ≤ |C|` at the start this is): the hits are at most the cells inside `W`. -/
  hitsLe : hits s.hist ≤ #(s.W.image s.col)
  /-- B4: every full round added a point to `W`. -/
  eventsLe : s.events ≤ hits s.hist + #(s.W \ C)

theorem inv_init {qs : Fin n → ℕ} {C : Finset (Fin n)} (hC : IsUnionOn V qs C) :
    Inv B V C ⟨C, qs, [], 0⟩ where
  subW := Subset.refl C
  subV := hC.1
  union := hC
  histV := fun _ hq => absurd hq List.not_mem_nil
  nodup := List.nodup_nil
  hitOut := fun _ hy => absurd hy List.not_mem_nil
  hitHom := fun _ hy => absurd hy List.not_mem_nil
  added := fun y hy hyC => absurd (show y ∈ C from hy) hyC
  hitsLe := Nat.zero_le _
  eventsLe := Nat.zero_le _

/-- Step 1 keeps the invariants. -/
theorem inv_answer (hB : IsSymmOn B V) {C : Finset (Fin n)} {s : ExpState n}
    (h : Inv B V C s) {y : Fin n} (hy : y ∈ cands B V s) (b : Bool) :
    Inv B V C (answer B s y b) := by
  obtain ⟨hys, hyh⟩ := mem_cands.1 hy
  obtain ⟨hyV, hyW, z, hz, hsp⟩ := mem_splitters.1 hys
  have hnd : ((s.hist ++ [(y, b)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_cons, List.map_nil]
    refine List.Nodup.append h.nodup (List.nodup_singleton y) ?_
    intro a ha hb
    rw [List.mem_singleton] at hb
    subst hb
    exact hyh ha
  cases b with
  | false =>
    exact
      { subW := h.subW
        subV := h.subV
        union := h.union
        histV := fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact h.histV q hq
          · rw [List.mem_singleton] at hq
            rw [hq]
            exact hyV
        nodup := hnd
        hitOut := fun y' hy' => by
          rcases List.mem_append.1 hy' with hq | hq
          · exact h.hitOut y' hq
          · rw [List.mem_singleton, Prod.mk.injEq] at hq
            exact absurd hq.2 (by decide)
        hitHom := fun y' hy' => by
          rcases List.mem_append.1 hy' with hq | hq
          · exact h.hitHom y' hq
          · rw [List.mem_singleton, Prod.mk.injEq] at hq
            exact absurd hq.2 (by decide)
        added := fun y' hy' hC => List.mem_append_left _ (h.added y' hy' hC)
        hitsLe := by
          show hits (s.hist ++ [(y, false)]) ≤ _
          rw [hits_append, hits_singleton]
          exact h.hitsLe
        eventsLe := by
          show s.events ≤ hits (s.hist ++ [(y, false)]) + _
          rw [hits_append, hits_singleton]
          exact h.eventsLe }
  | true =>
    have href : RefinesOn V (hitCol B s.col y) s.col := fun x _ x' _ hxx =>
      (hitCol_eq_iff.1 hxx).1
    exact
      { subW := h.subW
        subV := h.subV
        union := h.union.of_refinesOn href
        histV := fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact h.histV q hq
          · rw [List.mem_singleton] at hq
            rw [hq]
            exact hyV
        nodup := hnd
        hitOut := fun y' hy' => by
          rcases List.mem_append.1 hy' with hq | hq
          · exact h.hitOut y' hq
          · rw [List.mem_singleton, Prod.mk.injEq] at hq
            rw [hq.1]
            exact hyW
        hitHom := fun y' hy' u hu u' hu' huu => by
          rcases List.mem_append.1 hy' with hq | hq
          · exact h.hitHom y' hq u hu u' hu' (hitCol_eq_iff.1 huu).1
          · rw [List.mem_singleton, Prod.mk.injEq] at hq
            rw [hq.1]
            exact (hitCol_eq_iff.1 huu).2.2
        added := fun y' hy' hC => List.mem_append_left _ (h.added y' hy' hC)
        hitsLe := by
          show hits (s.hist ++ [(y, true)]) ≤ #(s.W.image (hitCol B s.col y))
          rw [hits_append, hits_singleton]
          -- the hit splits the cell of `z`, so there is one more cell inside `W`
          obtain ⟨u, hu, u', hu', h1, h2⟩ := hsp.witness
          have huW : u ∈ s.W := h.union.cellOn_subset hz hu
          have hu'W : u' ∈ s.W := h.union.cellOn_subset hz hu'
          rw [mem_cellOn] at hu hu'
          have himg : s.W.image s.col =
              (s.W.image (hitCol B s.col y)).image fun c => (Nat.unpair c).1 := by
            rw [image_image]
            refine image_congr fun x _ => ?_
            simp [hitCol]
          have hlt : #(s.W.image s.col) < #(s.W.image (hitCol B s.col y)) := by
            refine lt_of_le_of_ne (himg ▸ card_image_le) fun he => ?_
            have hinj := injOn_of_card_image_eq (himg ▸ he :
              #((s.W.image (hitCol B s.col y)).image fun c => (Nat.unpair c).1) =
                #(s.W.image (hitCol B s.col y)))
            have hne : hitCol B s.col y u ≠ hitCol B s.col y u' := fun he' => by
              have := (hitCol_eq_iff.1 he').2.2
              rw [← hB y hyV u hu.1, ← hB y hyV u' hu'.1, h1, h2] at this
              exact Bool.false_ne_true this.symm
            refine hne (hinj (mem_coe.2 (mem_image_of_mem _ huW))
              (mem_coe.2 (mem_image_of_mem _ hu'W)) ?_)
            simp [hitCol, hu.2, hu'.2]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h.hitsLe hlt)
        eventsLe := by
          show s.events + 1 ≤ hits (s.hist ++ [(y, true)]) + #(s.W \ C)
          rw [hits_append, hits_singleton]
          have := h.eventsLe
          simp only [ite_true]
          omega }

/-- Step 2 keeps the invariants (it is taken when no unqueried exterior splitter is left and
exterior splitters remain; the points added are then queried misses). -/
theorem inv_grow (hB : IsSymmOn B V) {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s)
    (hc : cands B V s = ∅) (hne : (splitters B V s.W s.col).Nonempty) :
    Inv B V C (grow B V s) := by
  have hhit : ∀ y, (y, true) ∈ s.hist → y ∉ splitters B V s.W s.col := fun y hy hys => by
    obtain ⟨hyV, -, z, -, hsp⟩ := mem_splitters.1 hys
    exact not_splits_of_hom hB hyV (h.hitHom y hy) hsp
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀' := mem_splitters.1 hy₀
  exact
    { subW := h.subW.trans subset_union_left
      subV := union_subset h.subV fun y hy => (mem_splitters.1 hy).1
      union := by
        refine ⟨union_subset h.subV fun y hy => (mem_splitters.1 hy).1, ?_⟩
        intro x hx x' hx' hxx hxm
        have hcol : s.col x = s.col x' := round_refinesOn B V s.col x hx x' hx' hxx
        rcases mem_union.1 hxm with hxW | hxS
        · exact mem_union_left _ (h.union.2 x hx x' hx' hcol hxW)
        · obtain ⟨-, hxW, z, hz, hsp⟩ := mem_splitters.1 hxS
          refine mem_union_right _ (mem_splitters.2 ⟨hx', fun hx'W => ?_, z, hz, ?_⟩)
          · exact hxW (h.union.2 x' hx' x hx hcol.symm hx'W)
          · have hcnt := card_rowOn_cell_eq B s.col hx hx' hxx (s.col z)
            unfold Splits at hsp ⊢
            rw [← hcnt]
            exact hsp
      histV := h.histV
      nodup := h.nodup
      hitOut := fun y hy hyW => by
        rcases mem_union.1 hyW with hW | hS
        · exact h.hitOut y hy hW
        · exact hhit y hy hS
      hitHom := fun y hy u hu u' hu' huu =>
        h.hitHom y hy u hu u' hu' (round_refinesOn B V s.col u hu u' hu' huu)
      added := fun y hy hyC => by
        rcases mem_union.1 hy with hW | hS
        · exact h.added y hW hyC
        · have hyh : y ∈ s.hist.map Prod.fst := by
            by_contra hn
            have : y ∈ cands B V s := mem_cands.2 ⟨hS, hn⟩
            rw [hc] at this
            exact absurd this (notMem_empty _)
          obtain ⟨⟨y', b⟩, hq, rfl⟩ := List.mem_map.1 hyh
          cases b
          · exact hq
          · exact absurd hS (hhit _ hq)
      hitsLe := by
        show hits s.hist ≤ #((s.W ∪ splitters B V s.W s.col).image (round B V s.col))
        refine h.hitsLe.trans ((card_image_le_of_refines fun x hx x' hx' hxx =>
          round_refinesOn B V s.col x (h.subV hx) x' (h.subV hx') hxx).trans ?_)
        exact card_le_card (image_subset_image subset_union_left)
      eventsLe := by
        show s.events + 1 ≤ hits s.hist + #((s.W ∪ splitters B V s.W s.col) \ C)
        have hss : s.W \ C ⊂ (s.W ∪ splitters B V s.W s.col) \ C := by
          refine ⟨sdiff_subset_sdiff subset_union_left (Subset.refl C), fun hsub => ?_⟩
          have : y₀ ∈ s.W \ C :=
            hsub (mem_sdiff.2 ⟨mem_union_right _ hy₀, fun hC => hy₀'.2.1 (h.subW hC)⟩)
          exact hy₀'.2.1 (mem_sdiff.1 this).1
        have := card_lt_card hss
        have := h.eventsLe
        omega }

theorem inv_settleAux (hB : IsSymmOn B V) {C : Finset (Fin n)} :
    ∀ (k : ℕ) (s : ExpState n), Inv B V C s → Inv B V C (settleAux B V k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    unfold settleAux
    split_ifs with h1 h2
    · exact h
    · exact ih _ (inv_grow hB h (not_nonempty_iff_eq_empty.1 h1) h2)
    · exact h

theorem inv_settle (hB : IsSymmOn B V) {C : Finset (Fin n)} {s : ExpState n}
    (h : Inv B V C s) : Inv B V C (settle B V s) :=
  inv_settleAux hB _ s h

/-- Step 1 or step 3 applies: an unqueried exterior splitter exists, or no exterior splitter
is left. -/
def Settled (B : Mat n) (V : Finset (Fin n)) (s : ExpState n) : Prop :=
  (cands B V s).Nonempty ∨ splitters B V s.W s.col = ∅

theorem settleAux_settled :
    ∀ (k : ℕ) (s : ExpState n), #(V \ s.W) ≤ k → Settled B V (settleAux B V k s) := by
  intro k
  induction k with
  | zero =>
    intro s hk
    refine Or.inr (subset_empty.1 fun y hy => ?_)
    have : y ∈ V \ s.W := mem_sdiff.2 ⟨(mem_splitters.1 hy).1, (mem_splitters.1 hy).2.1⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hk)] at this
    exact this
  | succ k ih =>
    intro s hk
    unfold settleAux
    split_ifs with h1 h2
    · exact Or.inl h1
    · refine ih _ ?_
      obtain ⟨y₀, hy₀⟩ := h2
      have hy₀' := mem_splitters.1 hy₀
      have hss : V \ (s.W ∪ splitters B V s.W s.col) ⊂ V \ s.W := by
        refine ⟨sdiff_subset_sdiff (Subset.refl V) subset_union_left, fun hsub => ?_⟩
        have := hsub (mem_sdiff.2 ⟨hy₀'.1, hy₀'.2.1⟩)
        exact (mem_sdiff.1 this).2 (mem_union_right _ hy₀)
      have := card_lt_card hss
      show #(V \ (s.W ∪ splitters B V s.W s.col)) ≤ k
      omega
    · exact Or.inr (not_nonempty_iff_eq_empty.1 h2)

/-- `lem::boundary`, termination of step 2. -/
theorem settle_settled (s : ExpState n) : Settled B V (settle B V s) :=
  settleAux_settled _ s le_rfl

theorem settleAux_hist : ∀ (k : ℕ) (s : ExpState n), (settleAux B V k s).hist = s.hist := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold settleAux
    split_ifs
    · rfl
    · rw [ih]; rfl
    · rfl

theorem settle_hist (s : ExpState n) : (settle B V s).hist = s.hist := settleAux_hist _ s

theorem answer_hist (s : ExpState n) (y : Fin n) (b : Bool) :
    (answer B s y b).hist = s.hist ++ [(y, b)] := by
  cases b <;> rfl

theorem expStart_hist (qs : Fin n → ℕ) (C : Finset (Fin n)) : (expStart B V qs C).hist = [] :=
  settle_hist _

/-- The history of a state of the exploration after an answer. -/
theorem explorer_adv_hist {s : ExpState n} {y : Fin n} (h : expNext B V s = some y) (b : Bool) :
    ((explorer B V).adv s b).hist = s.hist ++ [(y, b)] := by
  rw [explorer_adv h, settle_hist, answer_hist]

/-- The invariants hold at the start. -/
theorem inv_expStart (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) : Inv B V C (expStart B V qs C) :=
  inv_settle hB (inv_init hC)

/-- One step of the exploration keeps the invariants. -/
theorem inv_adv (hB : IsSymmOn B V) {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s)
    {y : Fin n} (hn : expNext B V s = some y) (b : Bool) :
    Inv B V C ((explorer B V).adv s b) := by
  rw [explorer_adv hn]
  exact inv_settle hB (inv_answer hB h (expNext_mem hn) b)

/-- The invariants and `Settled` hold along the run. -/
theorem inv_run (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) (k : ℕ) :
    Inv B V C ((explorer B V).run M k (expStart B V qs C)) ∧
      Settled B V ((explorer B V).run M k (expStart B V qs C)) := by
  refine run_induction (explorer B V) M (fun s => Inv B V C s ∧ Settled B V s) ?_ k _
    ⟨inv_expStart hB hC, settle_settled _⟩
  intro s v hs hn
  refine ⟨inv_adv hB hs.1 hn _, ?_⟩
  rw [explorer_adv hn]
  exact settle_settled _

/-- The history of the state after `k` steps is the trace. -/
theorem hist_run (qs : Fin n → ℕ) (C : Finset (Fin n)) (M : Sample n) (k : ℕ) :
    ((explorer B V).run M k (expStart B V qs C)).hist =
      (explorer B V).trace M k (expStart B V qs C) := by
  have := run_hist (explorer B V) M ExpState.hist
    (fun s v hn => explorer_adv_hist hn (M v)) k (expStart B V qs C)
  rw [this, expStart_hist, List.nil_append]

/-- **The exploration queries distinct points** (`lem::fourth`: "we query only fresh
vertices"). -/
theorem explorer_fresh (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) : (explorer B V).Fresh (expStart B V qs C) := by
  refine fresh_of_inv (explorer B V) ExpState.hist (Inv B V C)
    (fun s v b hs hn => inv_adv hB hs hn b) (fun s v b _ hn => explorer_adv_hist hn b)
    (fun s v _ hn => (mem_cands.1 (expNext_mem hn)).2) _ (inv_expStart hB hC) ?_
  rw [expStart_hist]
  exact List.nodup_nil

/-- `r_C` is the number of queries of the run. -/
theorem queries_eq (qs : Fin n → ℕ) (C : Finset (Fin n)) (M : Sample n) :
    queries B V qs C M = ((explorer B V).trace M (n + 1) (expStart B V qs C)).length := by
  rw [queries, expFinal, hist_run]

/-- The exploration has ended in the final state: step 3 applies. -/
theorem expNext_expFinal (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) : expNext B V (expFinal B V qs C M) = none := by
  refine next_run_of_length_lt (explorer B V) M (n + 1) _ (Nat.lt_succ_of_le ?_)
  have := length_trace_le_card (explorer_fresh hB hC) M (n + 1)
  rwa [Fintype.card_fin] at this

/-- In the final state no exterior splitter is left. -/
theorem splitters_expFinal (hB : IsSymmOn B V) {qs : Fin n → ℕ} {C : Finset (Fin n)}
    (hC : IsUnionOn V qs C) (M : Sample n) :
    splitters B V (expFinal B V qs C M).W (expFinal B V qs C M).col = ∅ := by
  rcases (inv_run hB hC M (n + 1)).2 with h | h
  · have e := expNext_eq_none.1 (expNext_expFinal hB hC M)
    unfold expFinal at e
    rw [e] at h
    exact absurd h not_nonempty_empty
  · exact h

/-- The points added to `W` are at most the misses. -/
theorem Inv.card_sdiff_le {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s) :
    #(s.W \ C) ≤ misses s.hist := by
  classical
  have hsub : s.W \ C ⊆ ((s.hist.filter fun q => !q.2).map Prod.fst).toFinset := by
    intro y hy
    rw [mem_sdiff] at hy
    rw [List.mem_toFinset]
    exact List.mem_map.2 ⟨(y, false), List.mem_filter.2 ⟨h.added y hy.1 hy.2, rfl⟩, rfl⟩
  refine (card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_map]
  exact le_rfl

/-- `lem::boundary`, step B4: `|W| ≤ |C| + #misses`. -/
theorem Inv.card_W_le {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s) :
    #s.W ≤ #C + misses s.hist := by
  have h1 := card_sdiff_add_card_eq_card h.subW
  have h2 := h.card_sdiff_le
  omega

/-- `lem::boundary`, step B3: at every time the hits are at most `|C|` plus the misses. -/
theorem Inv.hits_le {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s) :
    hits s.hist ≤ #C + misses s.hist :=
  h.hitsLe.trans (card_image_le.trans h.card_W_le)

/-- `lem::boundary`, step B4: the events (hits and full rounds) are at most the queries. -/
theorem Inv.events_le {C : Finset (Fin n)} {s : ExpState n} (h : Inv B V C s) :
    s.events ≤ s.hist.length := by
  have h1 := h.eventsLe
  have h2 := h.card_sdiff_le
  have h3 := misses_add_hits s.hist
  omega

end Isolation

end GraphLinear
