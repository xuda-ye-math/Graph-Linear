import GraphLinear.PhasesMachine.Contracts
import GraphLinear.BlocksMachine.Ranks
import GraphLinear.BlocksMachine.SymPass

/-!
# The selection of components by their orders on the word RAM

records lem::pieces and components def::phases step 3 select the points of a compact cut matrix
by the order of their component: the removed set `smallSet E t` (order at most `2 t`) and the
survivors `survSet E t`. On the machine the order of the component of a point `x` is
`COFF[c + 1] - COFF[c]` with `c = CID[x]` (`len_findIdx`). The pass `selPass` runs over the
points in increasing order and writes, for the selected set `K`, its points in increasing order
into `SEL`, their number into a variable and the renumbering table `REN[x] = renN K x` (the rank
of `x` in `K` plus one, zero outside `K`) (`selPass_wp`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine
open scoped Classical

variable {u : ℕ}

/-! ### The functional side -/

/-- The renumbering table of a selected set `K`: the rank of a point of `K` plus one, zero for
the other numbers. -/
noncomputable def renN (K : Finset (Fin u)) (x : ℕ) : ℕ :=
  if x ∈ K.image Fin.val then rankIn K x + 1 else 0

/-- The selection test on the order `l` of a component: `l < B` (`pol`) or `B < l`. -/
def selCond (pol : Bool) (B l : ℕ) : Prop := if pol then l < B else B < l

namespace PieceSel

theorem rankIn_eq_card_image (K : Finset (Fin u)) (y : ℕ) :
    rankIn K y = #((K.image Fin.val).filter (· < y)) := by
  rw [rankIn, Finset.filter_image, card_image_of_injective _ Fin.val_injective]

theorem rankIn_succ (K : Finset (Fin u)) (k : ℕ) :
    rankIn K (k + 1) = rankIn K k + if k ∈ K.image Fin.val then 1 else 0 := by
  rw [rankIn_eq_card_image, rankIn_eq_card_image]
  have e : (K.image Fin.val).filter (· < k + 1) =
      (K.image Fin.val).filter (· < k) ∪ (K.image Fin.val).filter (· = k) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun x _ => by omega
  rw [e, card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h1 h2 => by omega),
    Finset.filter_eq']
  split_ifs <;> simp

theorem rankIn_of_le (K : Finset (Fin u)) {y : ℕ} (hy : u ≤ y) : rankIn K y = #K := by
  rw [rankIn, Finset.filter_true_of_mem fun z _ => by omega]

theorem rankIn_lt_card (K : Finset (Fin u)) {x : ℕ} (hx : x ∈ K.image Fin.val) :
    rankIn K x < #K := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  exact card_lt_card ⟨filter_subset _ _, fun h => by simpa using h hz⟩

theorem mem_image_val {K : Finset (Fin u)} {x : ℕ} (hx : x < u) :
    x ∈ K.image Fin.val ↔ (⟨x, hx⟩ : Fin u) ∈ K := by
  constructor
  · rintro h
    obtain ⟨z, hz, e⟩ := mem_image.1 h
    rwa [show (⟨x, hx⟩ : Fin u) = z from Fin.ext e.symm]
  · exact fun h => mem_image_of_mem _ h

/-- The selected points in increasing order. -/
theorem filter_range_eq (K : Finset (Fin u)) {r : ℕ} (hK : #K = r) :
    (List.range u).filter (fun x => decide (x ∈ K.image Fin.val)) =
      List.ofFn fun b : Fin r => (K.orderEmbOfFin hK b).val := by
  have h1 : List.ofFn (fun b : Fin r => (K.orderEmbOfFin hK b).val) =
      (List.ofFn (K.orderEmbOfFin hK)).map Fin.val := by
    rw [List.map_ofFn]
    rfl
  rw [h1, ofFn_orderEmb hK, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [Fin.val_injective.eq_iff]

/-- The number of components is at most the order. -/
theorem length_le {E : Mat u} {Ts : List (List (Fin u))} (hT : IsCompList E Ts) :
    Ts.length ≤ u := by
  have e : (Ts.map List.toFinset).toFinset = Components.comps (offDiag E) univ := by
    ext T
    rw [List.mem_toFinset, hT.2.2]
  have h := Components.card_comps_le (offDiag E) (univ : Finset (Fin u))
  rw [← e, List.toFinset_card_of_nodup hT.2.1, List.length_map, card_univ,
    Fintype.card_fin] at h
  exact h

/-- The component index of a point and the order of its component. -/
theorem len_findIdx {E : Mat u} {Ts : List (List (Fin u))} (hT : IsCompList E Ts) (x : Fin u) :
    ∃ h : Ts.findIdx (fun T => decide (x ∈ T)) < Ts.length,
      (Ts[Ts.findIdx (fun T => decide (x ∈ T))]'h).length =
        #(Components.compAt (offDiag E) univ x) := by
  have hc := Components.compAt_mem_comps (offDiag E) (mem_univ x)
  rw [hT.2.2, List.mem_map] at hc
  obtain ⟨T, hT₀, hTe⟩ := hc
  have hxT : x ∈ T := by
    rw [← List.mem_toFinset, hTe]
    exact Components.mem_compAt_self _ _ x
  have hlt : Ts.findIdx (fun T => decide (x ∈ T)) < Ts.length :=
    List.findIdx_lt_length_of_exists ⟨T, hT₀, by simpa using hxT⟩
  refine ⟨hlt, ?_⟩
  have hx : x ∈ Ts[Ts.findIdx (fun T => decide (x ∈ T))] := by
    simpa using List.findIdx_getElem (w := hlt)
  have hmem : (Ts[Ts.findIdx (fun T => decide (x ∈ T))]).toFinset ∈
      Components.comps (offDiag E) univ :=
    (hT.2.2 _).2 (List.mem_map.2 ⟨_, List.getElem_mem hlt, rfl⟩)
  obtain ⟨y, -, hy⟩ := mem_image.1 hmem
  have hxy : x ∈ Components.compAt (offDiag E) univ y := by
    rw [hy, List.mem_toFinset]
    exact hx
  rw [← List.toFinset_card_of_nodup (hT.1 _ (List.getElem_mem hlt)), ← hy,
    Pieces.compAt_eq_of_mem hxy]

/-- The order of the component from the offsets. -/
theorem offs_sub {Ts : List (List (Fin u))} {c : ℕ} (hc : c < Ts.length) :
    offs (Ts.map (List.map Fin.val)) (c + 1) - offs (Ts.map (List.map Fin.val)) c =
      (Ts[c]'hc).length := by
  rw [offs_succ (by simpa using hc), len, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

theorem getD_of_prefix {l L : List ℕ} (h : l <+: L) {i : ℕ} (hi : i < l.length) :
    i < L.length ∧ L[i]?.getD 0 = l[i]?.getD 0 := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_left hi]

theorem getD_ofFn {l : List ℕ} {f : Fin u → ℕ} (h : List.ofFn f <+: l) (x : Fin u) :
    x.val < l.length ∧ l[x.val]?.getD 0 = f x := by
  obtain ⟨h1, h2⟩ := getD_of_prefix h (i := x.val) (by simp)
  refine ⟨h1, ?_⟩
  rw [h2, List.getElem?_ofFn]
  simp

theorem getD_tab {l : List ℕ} {n : ℕ} {f : ℕ → ℕ} (h : tab n f <+: l) {i : ℕ} (hi : i < n) :
    i < l.length ∧ l[i]?.getD 0 = f i := by
  obtain ⟨h1, h2⟩ := getD_of_prefix h (i := i) (by simpa using hi)
  exact ⟨h1, by rw [h2, Structured.getD_tab f hi]⟩

/-- What the machine reads for a point `x`: its component index `c = CID[x]` and the order
`COFF[c + 1] - COFF[c]` of its component. -/
theorem comp_read {E : Mat u} {Ts : List (List (Fin u))} (hT : IsCompList E Ts) {L C : List ℕ}
    (hcid : List.ofFn (fun a : Fin u => Ts.findIdx fun T => decide (a ∈ T)) <+: L)
    (hcoff : tab (Ts.length + 1) (offs (Ts.map (List.map Fin.val))) <+: C) (x : Fin u) :
    ∃ c, c + 1 ≤ Ts.length ∧ x.val < L.length ∧ L[x.val]?.getD 0 = c ∧ c + 1 < C.length ∧
      C[c + 1]?.getD 0 - C[c]?.getD 0 = #(Components.compAt (offDiag E) univ x) := by
  obtain ⟨hcl, hlen⟩ := len_findIdx hT x
  obtain ⟨l1, g1⟩ := getD_ofFn hcid x
  refine ⟨_, hcl, l1, g1, (getD_tab hcoff (Nat.succ_lt_succ hcl)).1, ?_⟩
  rw [(getD_tab hcoff (Nat.succ_lt_succ hcl)).2, (getD_tab hcoff (Nat.lt_succ_of_lt hcl)).2,
    offs_sub hcl, hlen]

theorem length_filter_range (K : Finset (Fin u)) (k : ℕ) :
    ((List.range k).filter (fun x => decide (x ∈ K.image Fin.val))).length = rankIn K k := by
  induction k with
  | zero => simp [rankIn]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, rankIn_succ]
    by_cases h : k ∈ K.image Fin.val <;>
      simp only [List.filter_cons, List.filter_nil, h, decide_true, decide_false, ↓reduceIte,
        List.length_singleton, List.length_nil, Bool.false_eq_true]

/-- A frame step: a state that changes only allowed variables and arrays, keeping the lengths,
the live arrays, the streams and the tape. -/
theorem fr_step {W B : ℕ → Prop} {σ ρ τ : HState} (hf : Fr W B σ ρ)
    (hv : ∀ x, ¬ W x → τ.var x = ρ.var x) (ha : ∀ A, ¬ B A → τ.arr A = ρ.arr A)
    (hl : ∀ A, (τ.arr A).length = (ρ.arr A).length) (hlive : τ.live = ρ.live)
    (hi : τ.inp = ρ.inp) (ho : τ.out = ρ.out) (ht : τ.tape = ρ.tape) (hh : τ.head = ρ.head) :
    Fr W B σ τ :=
  hf.trans ⟨hv, ha, hl, hlive, hi, ho, ht, hh⟩

/-- The renumbering table grows by one point. -/
theorem tab_ren_step (K : Finset (Fin u)) (k : ℕ) :
    (tab u fun x => if x < k then renN K x else 0).set k (renN K k) =
      tab u fun x => if x < k + 1 then renN K x else 0 := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  by_cases h : i = k
  · subst h
    simp
  · rw [Function.update_of_ne h]
    by_cases h' : i < k
    · simp [h', show i < k + 1 by omega]
    · simp [h', show ¬ i < k + 1 by omega]

end PieceSel

end GraphLinear.PhasesMachine
