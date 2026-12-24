import GraphLinear.KernelMachine.Functional
import GraphLinear.Necklace.Build
import GraphLinear.Routines.PeelSpec

/-!
# Reading a pure cycle along the incidence lists

From a vertex `s` of a pure cycle the machine walks around the cycle: from the dart `(p, c)` it
goes to the core neighbour of `c` other than `p` (`nextCore`, the first such entry of the row of
`c`), starting with the first core neighbour of `s`, until it returns to `s`. The darts of the
walk are `cpt`, the vertices read are `cread` (with fuel). The walk reads the cycle of `s` once,
as a cyclic sequence whose consecutive pairs are exactly the core edges at its vertices
(`cread_spec`): the vertices of a pure cycle are the vertices of a component of the core graph
in which every vertex has degree two (`Necklace.exists_cycList`), and on a cyclic sequence the
core neighbour of a vertex other than its predecessor is its successor (`nextCore_eq`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Necklace SimpleGraph

/-- The darts of the walk around a cycle from `s`: the dart number `i` from its tail to its
head. -/
def cpt (R : ℕ → List ℕ) (cd : ℕ → ℕ) (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (s, nextCore R cd s s)
  | i + 1 => ((cpt R cd s i).2, nextCore R cd (cpt R cd s i).1 (cpt R cd s i).2)

/-- The walk from the dart `(p, c)` up to the return to `s`, with fuel. -/
def cwalk (R : ℕ → List ℕ) (cd : ℕ → ℕ) (s : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, p, c => if c = s then [] else c :: cwalk R cd s f c (nextCore R cd p c)

/-- The reading of the cycle at `s`: `s`, then the walk around the cycle. -/
def cread (R : ℕ → List ℕ) (cd : ℕ → ℕ) (N s : ℕ) : List ℕ :=
  s :: cwalk R cd s N s (nextCore R cd s s)

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ}

namespace CycWalk

/-- A vertex adjacent in the core graph to a vertex of a pure cycle lies on a pure cycle. -/
theorem isCycleVertex_of_adj {a b : Fin n} (ha : IsCycleVertex G a)
    (hab : (coreGraph G).Adj a b) : IsCycleVertex G b :=
  ⟨hab.2.2, fun w hw => ha.2 w (hab.reachable.trans hw)⟩

/-- The core graph restricted to the vertices of the pure cycles. -/
def cycGraph : SimpleGraph (Fin n) where
  Adj a b := (coreGraph G).Adj a b ∧ IsCycleVertex G a ∧ IsCycleVertex G b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cycGraph_adj {a b : Fin n} :
    (cycGraph G).Adj a b ↔ (coreGraph G).Adj a b ∧ IsCycleVertex G a ∧ IsCycleVertex G b :=
  Iff.rfl

theorem cycGraph_adj_iff {a b : Fin n} (ha : IsCycleVertex G a) :
    (cycGraph G).Adj a b ↔ (coreGraph G).Adj a b := by
  rw [cycGraph_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, ha, isCycleVertex_of_adj G ha h⟩⟩

theorem cycGraph_degree [DecidableRel (cycGraph G).Adj] {a b : Fin n}
    (h : (cycGraph G).Adj a b) : (cycGraph G).degree a = 2 := by
  have ha := ((cycGraph_adj G).1 h).2.1
  rw [← card_neighborFinset_eq_degree, ← ha.coreDeg_eq, coreDeg,
    ← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [mem_neighborFinset]
  exact cycGraph_adj_iff G ha

theorem coreReachable_iff {a x : Fin n} (ha : IsCycleVertex G a) :
    (coreGraph G).Reachable a x ↔ (cycGraph G).Reachable a x := by
  refine ⟨fun h => ?_, fun h => h.mono fun _ _ h => ((cycGraph_adj G).1 h).1⟩
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hab _ ih =>
    exact ((cycGraph_adj_iff G ha).2 hab).reachable.trans (ih (isCycleVertex_of_adj G ha hab))

end CycWalk

open CycWalk

variable {G}

theorem cd_ne_zero_iff {x : ℕ} (hx : x < n) :
    ext0 (coreDeg G) x ≠ 0 ↔ (⟨x, hx⟩ : Fin n) ∈ core G := by
  simp only [ext0, hx, ↓reduceDIte]
  constructor
  · exact mem_core_of_coreDeg_ne_zero G
  · intro h
    have := two_le_coreDeg G h
    omega

/-- The first entry of a list whose entries all equal `y` and that contains `y`. -/
theorem headD_eq_of_forall {l : List ℕ} {y : ℕ} (hy : y ∈ l) (h : ∀ x ∈ l, x = y) :
    l.headD 0 = y := by
  cases l with
  | nil => simp at hy
  | cons a l => simpa using h a (by simp)

/-- **The next vertex of the walk is the successor**: on a cyclic sequence whose consecutive
pairs are the core edges at its vertices, the core neighbour of `a` other than its predecessor
`p` is its successor. -/
theorem nextCore_eq (hR : Routines.Peel.IsRowsOf G R) {d : List (Fin n)} (hnd : d.Nodup)
    (h3 : 3 ≤ d.length) (hd : ∀ a ∈ d, ∀ b, CycAdj d a b ↔ (coreGraph G).Adj a b)
    {p a s : Fin n} (hp : Follows d p a) (hs : Follows d a s) :
    nextCore R (ext0 (coreDeg G)) p a = s := by
  have ha : a ∈ d := hs.mem_left
  have has : (coreGraph G).Adj a s := (hd a ha s).1 (Or.inl hs)
  refine headD_eq_of_forall (List.mem_filter.2 ⟨((hR a).2 s).2 ⟨s.2, has.1⟩, ?_⟩) fun x hx => ?_
  · simp only [decide_eq_true_eq]
    refine ⟨(cd_ne_zero_iff s.2).2 has.2.2, fun e => ?_⟩
    have : s = p := Fin.ext e
    subst this
    exact Necklaces.follows_ne hnd h3 hs hp
  · obtain ⟨hxR, hxP⟩ := List.mem_filter.1 hx
    simp only [decide_eq_true_eq] at hxP
    obtain ⟨hxn, hadj⟩ := ((hR a).2 x).1 hxR
    have hcx := (cd_ne_zero_iff hxn).1 hxP.1
    have hc : CycAdj d a ⟨x, hxn⟩ := (hd a ha _).2 ⟨hadj, has.2.1, hcx⟩
    rcases (cycAdj_iff_of_follows hnd hs hp).1 hc with e | e
    · exact congrArg Fin.val e
    · exact absurd (congrArg Fin.val e) hxP.2

/-- **The reading of a pure cycle.** From a vertex `s` of a pure cycle, the darts of the walk
run along a cyclic sequence `d` that starts at `s`, has no repetition, at least three vertices,
consecutive pairs exactly the core edges at its vertices and the vertices of the component of
`s` in the core graph; the reading `cread` is `d`. -/
theorem cread_spec (hR : Routines.Peel.IsRowsOf G R) (s : Fin n) (hs : IsCycleVertex G s) :
    ∃ d : List (Fin n), d.Nodup ∧ 3 ≤ d.length ∧ d[0]? = some s ∧
      (∀ a ∈ d, ∀ b, CycAdj d a b ↔ (coreGraph G).Adj a b) ∧
      (∀ x, x ∈ d ↔ (coreGraph G).Reachable s x) ∧
      (∀ i, (cpt R (ext0 (coreDeg G)) s i).1 = (d.getD (i % d.length) s).val) ∧
      cread R (ext0 (coreDeg G)) n s = d.map Fin.val := by
  classical
  set cd := ext0 (coreDeg G)
  -- the first core neighbour
  obtain ⟨c1, hc1, hsc1⟩ : ∃ c1 : Fin n, c1.val = nextCore R cd s s ∧ (coreGraph G).Adj s c1 := by
    have hpos : 0 < (coreGraph G).degree s := by
      rw [show (coreGraph G).degree s = coreDeg G s from rfl, hs.coreDeg_eq]; omega
    obtain ⟨w, hw⟩ := ((coreGraph G).degree_pos_iff_exists_adj s).1 hpos
    have hmem : w.val ∈ (R s).filter fun x => cd x ≠ 0 ∧ x ≠ s := by
      refine List.mem_filter.2 ⟨((hR s).2 w).2 ⟨w.2, hw.1⟩, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨(cd_ne_zero_iff w.2).2 hw.2.2, fun e => hw.ne (Fin.ext e).symm⟩
    set l := (R s).filter fun x => cd x ≠ 0 ∧ x ≠ s
    obtain ⟨y, l', hl⟩ : ∃ y l', l = y :: l' := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
    have hy : y ∈ l := hl ▸ List.mem_cons_self
    obtain ⟨hyR, hyP⟩ := List.mem_filter.1 hy
    simp only [decide_eq_true_eq] at hyP
    obtain ⟨hyn, hadj⟩ := ((hR s).2 y).1 hyR
    refine ⟨⟨y, hyn⟩, ?_, hadj, hs.1, (cd_ne_zero_iff hyn).1 hyP.1⟩
    have e : nextCore R cd s s = l.headD 0 := rfl
    rw [e, hl]
    rfl
  -- a cyclic sequence of the component
  obtain ⟨d0, hnd0, h30, hs0, hd0⟩ := exists_cycList (fun v w h => cycGraph_degree G h)
    ((cycGraph_adj_iff G hs).2 hsc1)
  have hcyc0 : ∀ a ∈ d0, IsCycleVertex G a := fun a ha => by
    obtain ⟨⟨s', hs'⟩, -⟩ := Necklaces.exists_follows ha
    exact ((cycGraph_adj G).1 ((hd0 a ha s').1 (Or.inl hs'))).2.1
  have hd0' : ∀ a ∈ d0, ∀ b, CycAdj d0 a b ↔ (coreGraph G).Adj a b := fun a ha b =>
    (hd0 a ha b).trans (cycGraph_adj_iff G (hcyc0 a ha))
  -- orient it so that `c1` follows `s`
  obtain ⟨d1, hnd1, h31, hs1, hd1, hmem1, hf1⟩ : ∃ d1 : List (Fin n), d1.Nodup ∧
      3 ≤ d1.length ∧ s ∈ d1 ∧ (∀ a ∈ d1, ∀ b, CycAdj d1 a b ↔ (coreGraph G).Adj a b) ∧
      (∀ x, x ∈ d1 ↔ x ∈ d0) ∧ Follows d1 s c1 := by
    rcases (hd0' s hs0 c1).2 hsc1 with h | h
    · exact ⟨d0, hnd0, h30, hs0, hd0', fun _ => Iff.rfl, h⟩
    · refine ⟨d0.reverse, List.nodup_reverse.2 hnd0, by simpa using h30, List.mem_reverse.2 hs0,
        fun a ha b => ?_, fun x => List.mem_reverse, follows_reverse_iff.2 h⟩
      rw [cycAdj_reverse_iff]
      exact hd0' a (List.mem_reverse.1 ha) b
  -- rotate it to start at `s`
  obtain ⟨k, hk, hks⟩ := List.mem_iff_getElem.1 hs1
  set d := d1.rotate k
  set L := d.length
  have hL : L = d1.length := List.length_rotate _ _
  have hnd : d.Nodup := List.nodup_rotate.2 hnd1
  have h3 : 3 ≤ L := hL ▸ h31
  have hdk : DihedralEquiv d1 d := ⟨k, Or.inl rfl⟩
  have hd : ∀ a ∈ d, ∀ b, CycAdj d a b ↔ (coreGraph G).Adj a b := fun a ha b => by
    rw [cycAdj_of_dihedralEquiv hdk]
    exact hd1 a (hdk.mem_iff.1 ha) b
  have hmem : ∀ x, x ∈ d ↔ (coreGraph G).Reachable s x := fun x => by
    rw [hdk.mem_iff, hmem1, coreReachable_iff G hs]
    exact ⟨fun h => reachable_of_mem (fun a ha b h' => (hd0 a ha b).1 h') hs0 h,
      fun h => mem_of_reachable (fun a ha b h' => (hd0 a ha b).2 h') hs0 h⟩
  have hL0 : 0 < L := by omega
  set dd : ℕ → Fin n := fun i => d.getD (i % L) s
  have hdd : ∀ i, d[i % L]? = some (dd i) := fun i => by
    simp only [dd, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (Nat.mod_lt i hL0)]
    rfl
  have hd00 : dd 0 = s := by
    have h0 : d[0]? = d1[k]? := by
      rw [List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hk]
    have := hdd 0
    rw [Nat.zero_mod, h0, List.getElem?_eq_getElem hk, hks] at this
    exact (Option.some_injective _ this).symm
  have hfol : ∀ i, Follows d (dd i) (dd (i + 1)) := fun i =>
    follows_getElem? (i := i % L) (hdd i) (by rw [Nat.mod_add_mod]; exact hdd (i + 1))
  have hddL : dd L = s := by
    have : dd L = dd 0 := by simp only [dd, Nat.mod_self, Nat.zero_mod]
    rw [this, hd00]
  have h0 : d[0]? = some s := by
    have := hdd 0
    rwa [Nat.zero_mod, hd00] at this
  -- the darts of the walk follow `d`
  have key : ∀ i, (cpt R cd s i).1 = (dd i).val ∧ (cpt R cd s i).2 = (dd (i + 1)).val := by
    intro i
    induction i with
    | zero =>
      refine ⟨by simp [cpt, hd00], ?_⟩
      show nextCore R cd s s = _
      rw [← hc1]
      congr 1
      have h1 := hfol 0
      rw [hd00] at h1
      exact (follows_rotate_iff.2 hf1).right_unique hnd h1
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      show nextCore R cd (cpt R cd s i).1 (cpt R cd s i).2 = _
      rw [ih.1, ih.2, nextCore_eq hR hnd h3 hd (hfol i) (hfol (i + 1))]
  have hne : ∀ j, 0 < j → j < L → dd j ≠ s := by
    intro j hj0 hjL e
    have h1 := hdd j
    have h2 := hdd 0
    rw [Nat.mod_eq_of_lt hjL, e] at h1
    rw [Nat.zero_mod, hd00] at h2
    have := idx_eq_of_nodup hnd h1 h2
    omega
  -- the reading
  have hLn : L ≤ n := by
    have := hnd.length_le_card
    simpa using this
  have hwalk : ∀ f j, j + 1 ≤ L → L - (j + 1) < f →
      cwalk R cd s f (cpt R cd s j).1 (cpt R cd s j).2 =
        (List.range' (j + 1) (L - (j + 1))).map fun i => (cpt R cd s i).1 := by
    intro f
    induction f with
    | zero => intro _ _ h; omega
    | succ f ih =>
      intro j hjL hf
      rw [cwalk, show (cpt R cd s j).2 = (cpt R cd s (j + 1)).1 from rfl]
      by_cases hjl : j + 1 = L
      · have hs' : (cpt R cd s (j + 1)).1 = s.val := by
          rw [(key (j + 1)).1, hjl, hddL]
        simp only [hs', ↓reduceIte]
        rw [hjl, Nat.sub_self]
        rfl
      · have hne' : (cpt R cd s (j + 1)).1 ≠ s.val := by
          rw [(key (j + 1)).1]
          exact fun e => hne (j + 1) (by omega) (by omega) (Fin.ext e)
        simp only [hne', ↓reduceIte]
        rw [show L - (j + 1) = L - (j + 1 + 1) + 1 by omega, List.range'_succ, List.map_cons]
        congr 1
        exact ih (j + 1) (by omega) (by omega)
  refine ⟨d, hnd, h3, ?_, hd, hmem, fun i => (key i).1, ?_⟩
  · exact h0
  · have h1 := hwalk n 0 (by omega) (by omega)
    show s.val :: cwalk R cd s n (cpt R cd s 0).1 (cpt R cd s 0).2 = _
    rw [h1]
    refine List.ext_getElem? fun i => ?_
    rcases i with _ | i
    · simp [h0]
    · rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_map]
      by_cases hi : i < L - 1
      · have h' := hdd (i + 1)
        rw [Nat.mod_eq_of_lt (show i + 1 < L by omega)] at h'
        rw [List.getElem?_range' hi, Option.map_some,
          show 0 + 1 + 1 * i = i + 1 by omega, (key (i + 1)).1, h']
        rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        rfl

end GraphLinear.KernelMachine
