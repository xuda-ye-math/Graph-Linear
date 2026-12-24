import GraphLinear.KernelMachine.ColKey

/-!
# The kernel procedure on the machine: the ranks of the colours from the keys

For the kernel of a graph, with the ranks `rho` of the pairs (length, name) among the messages
of all arcs, the two least ranks arriving at a kernel vertex are the ranks of the two least
finite messages arriving at it (`top2_arr`), the pair of keys of a kernel vertex is `psi` of its
colour (`key_eq_psi`), its colour is admissible (`adm_chi`), and the dense rank of the pair of
keys among all vertices is `chiRank` (`rankBy_key_eq_chiRank`).
-/

namespace GraphLinear.KernelMachine.ColKey

open Finset HEGraph Kernel Decomp Routines Structured ColArcs ColIns

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (R : ℕ → List ℕ) (ℓ : ℕ)

/-- The rank of a pair among the pairs (length, name) of the messages of all arcs. -/
noncomputable def rho (p : ℕ × ℕ) : ℕ :=
  Rank.rankIn ((List.range (arcs G R).length).toFinset.image
    fun i => toLex (lenT G R ℓ i, nmT G R ℓ i)) (toLex p)

/-- The ranks of the finite messages arriving at the vertex `v`, on the opposite arcs of the
arcs at `v`. -/
noncomputable def arr (v : ℕ) : List ℕ :=
  ((List.range' (koff G R v) (koff G R (v + 1) - koff G R v)).filter
    fun j => lenT G R ℓ (opT G R j) ≠ 0).map
    fun j => rho G R ℓ (lenT G R ℓ (opT G R j), nmT G R ℓ (opT G R j))

/-- The pairs of the messages of the arcs. -/
def pairs : Set (ℕ × ℕ) := {p | ∃ i < (arcs G R).length, p = (lenT G R ℓ i, nmT G R ℓ i)}

/-- The ranks of the pairs are dense ranks of the arcs. -/
theorem rankBy_pair (i : ℕ) :
    rankBy (fun i => toLex (lenT G R ℓ i, nmT G R ℓ i)) (List.range (arcs G R).length) i =
      rho G R ℓ (lenT G R ℓ i, nmT G R ℓ i) := rfl

variable {G R ℓ}

theorem toLex_mem_of_pairs {p : ℕ × ℕ} (hp : p ∈ pairs G R ℓ) :
    toLex p ∈ (List.range (arcs G R).length).toFinset.image
      fun i => toLex (lenT G R ℓ i, nmT G R ℓ i) := by
  obtain ⟨i, hi, rfl⟩ := hp
  exact mem_image.2 ⟨i, List.mem_toFinset.2 (List.mem_range.2 hi), rfl⟩

theorem rho_lt_iff {p q : ℕ × ℕ} (hp : p ∈ pairs G R ℓ) :
    rho G R ℓ p < rho G R ℓ q ↔ toLex p < toLex q :=
  Rank.rankIn_lt_rankIn_iff (toLex_mem_of_pairs hp)

theorem rho_le_iff {p q : ℕ × ℕ} (hq : q ∈ pairs G R ℓ) :
    rho G R ℓ p ≤ rho G R ℓ q ↔ toLex p ≤ toLex q := by
  rw [← not_lt, ← not_lt, rho_lt_iff hq]

/-- The ranks are at most the number of arcs. -/
theorem rho_le (p : ℕ × ℕ) : rho G R ℓ p ≤ (arcs G R).length :=
  (card_le_card (filter_subset _ _)).trans (card_image_le.trans
    ((List.toFinset_card_le _).trans (List.length_range).le))

variable (ℓ) in
theorem msgVal_mem_pairs (hG : Peel.IsRowsOf G R) (h : KHalf G) :
    msgVal (msg G ℓ h) ∈ pairs G R ℓ :=
  ⟨arcIdx G R h, arcIdx_lt G hG h, by
    rw [lenT, nmT, MsgTable.anum_arcIdx G hG, MsgTable.anum_arcIdx G hG]⟩

theorem mem_inMsgs {x : KVert G} {m : Msg}
    (hm : m ∈ (kernel G).inMsgs (seeds G ℓ) (seedName G ℓ) (messageRadius ℓ) x) :
    ∃ h, msg G ℓ h = m ∧ m ≠ ⊤ := by
  unfold inMsgs at hm
  rw [Multiset.mem_filter, Multiset.mem_map] at hm
  obtain ⟨⟨h, -, rfl⟩, hne⟩ := hm
  exact ⟨h, rfl, hne⟩

/-- **The two least ranks arriving at a kernel vertex** are the ranks of its two least finite
arriving messages. -/
theorem top2_arr (hG : Peel.IsRowsOf G R) (x : KVert G) :
    top2 (arr G R ℓ x.1.val) =
      ((((kernel G).inMsgs (seeds G ℓ) (seedName G ℓ) (messageRadius ℓ) x).sort
        (· ≤ ·)).take 2).map (rho G R ℓ ∘ msgVal) := by
  unfold top2 arr
  rw [arrivals_eq G hG ℓ (rho G R ℓ) x, List.map_take]
  congr 1
  refine (Multiset.map_sort (rho G R ℓ ∘ msgVal) _ (· ≤ ·) (· ≤ ·) fun a ha b hb => ?_).symm
  obtain ⟨h, rfl, ha'⟩ := mem_inMsgs ha
  obtain ⟨h', rfl, hb'⟩ := mem_inMsgs hb
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp ha'
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hb'
  have hmq := msgVal_mem_pairs ℓ hG h'
  simp only [Function.comp_apply]
  rw [rho_le_iff hmq, ← hp, ← hq, WithTop.coe_le_coe]
  simp [msgVal]

/-- The pair of keys of a kernel vertex is `psi` of its colour. -/
theorem key_eq_psi (hG : Peel.IsRowsOf G R) (B : ℕ) {br sn : ℕ → ℕ} {x : KVert G}
    (hbr : br x.1.val ≠ 0) (hsn : sn x.1.val = bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1)) :
    toLex (key1 B br sn (fun v => top2 (arr G R ℓ v)) x.1.val,
      key2 br sn (fun v => top2 (arr G R ℓ v)) x.1.val) = psi B (rho G R ℓ) (chi G ℓ x) := by
  unfold chi chiWith colour
  by_cases hs : x ∈ seeds G ℓ
  · simp [key1, key2, hbr, hsn, bit, hs, psi]
  · have hsn0 : sn x.1.val = 0 := by simp [hsn, bit, hs]
    simp only [key1, key2, hbr, hsn0, ↓reduceIte, ne_eq, not_true_eq_false, hs, psi,
      top2_arr hG x, List.length_map, List.map_map]

theorem card_seeds_le (ℓ : ℕ) : #(seeds G ℓ) ≤ n := by
  have h1 := Finset.card_le_univ (seeds G ℓ)
  have h2 : Fintype.card (KVert G) ≤ n := by
    have := Fintype.card_subtype_le (fun v : Fin n => (coreHE G).Kept v)
    simpa using this
  omega

/-- The colours of the kernel vertices are admissible. -/
theorem adm_chi (hG : Peel.IsRowsOf G R) (x : KVert G) :
    Adm ((arcs G R).length + n + 1) (pairs G R ℓ) (rho G R ℓ) (chi G ℓ x) := by
  unfold chi chiWith colour
  by_cases hs : x ∈ seeds G ℓ
  · simp only [hs, ↓reduceIte, Adm]
    have := MsgKernel.seedName_lt G ℓ hs
    have := card_seeds_le (G := G) ℓ
    omega
  · simp only [hs, ↓reduceIte, Adm, List.length_map, List.length_take, List.mem_map]
    refine ⟨by omega, ?_⟩
    rintro p ⟨m, hm, rfl⟩
    have hm' := Multiset.mem_sort (· ≤ ·) |>.1 (List.mem_of_mem_take hm)
    obtain ⟨h, rfl, -⟩ := mem_inMsgs hm'
    have := rho_le (G := G) (R := R) (ℓ := ℓ) (msgVal (msg G ℓ h))
    exact ⟨msgVal_mem_pairs ℓ hG h, by omega⟩

/-- **The dense rank of the pair of keys is the rank of the colour.** -/
theorem rankBy_key_eq_chiRank (hG : Peel.IsRowsOf G R) {br sn : ℕ → ℕ}
    (hbr : ∀ v, br v ≠ 0 ↔ ∃ x : KVert G, x.1.val = v)
    (hsn : ∀ x : KVert G, sn x.1.val = bit (x ∈ seeds G ℓ) * (seedName G ℓ x + 1))
    (x : KVert G) :
    rankBy (fun v => toLex (key1 ((arcs G R).length + n + 1) br sn (fun v => top2 (arr G R ℓ v)) v,
      key2 br sn (fun v => top2 (arr G R ℓ v)) v)) (List.range n) x.1.val = chiRank G ℓ x := by
  classical
  set B := (arcs G R).length + n + 1
  set f : ℕ → ℕ ×ₗ ℕ := fun v => toLex (key1 B br sn (fun v => top2 (arr G R ℓ v)) v,
      key2 br sn (fun v => top2 (arr G R ℓ v)) v)
  have hB : 0 < B := by omega
  have hρ : ∀ p ∈ pairs G R ℓ, ∀ q ∈ pairs G R ℓ, toLex p < toLex q → rho G R ℓ p < rho G R ℓ q :=
    fun p hp q _ h => (rho_lt_iff hp).2 h
  have hf : ∀ y : KVert G, f y.1.val = psi B (rho G R ℓ) (chi G ℓ y) := fun y =>
    key_eq_psi hG B ((hbr _).2 ⟨y, rfl⟩) (hsn y)
  -- the keys of the kernel vertices are below `4 B`
  have hlow : ∀ y : KVert G, (ofLex (f y.1.val)).1 < 4 * B := by
    intro y
    rw [hf y]
    have hadm := adm_chi (ℓ := ℓ) hG y
    generalize chi G ℓ y = c at hadm
    cases c with
    | inl a =>
      simp only [Adm] at hadm
      simp only [psi, ofLex_toLex]
      omega
    | inr ps =>
      obtain ⟨h2, hP⟩ := hadm
      have := getD_zero_lt hB hP
      simp only [psi, ofLex_toLex]
      have : (1 + ps.length) * B ≤ 3 * B := Nat.mul_le_mul_right _ (by omega)
      omega
  unfold rankBy
  rw [ColFacts.rankIn_image_filter _ f (fun v => br v ≠ 0) (b := f x.1.val) fun v _ hv => ?_]
  · have himg : (List.range n).toFinset.filter (fun v => br v ≠ 0) =
        univ.image fun y : KVert G => y.1.val := by
      ext v
      simp only [mem_filter, List.mem_toFinset, List.mem_range, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, hv⟩
        exact (hbr v).1 hv
      · rintro ⟨y, rfl⟩
        exact ⟨y.1.2, (hbr _).2 ⟨y, rfl⟩⟩
    rw [himg, image_image]
    unfold chiRank Rank.denseRank
    refine Rank.rankIn_image_eq_of_lt_iff (fun y _ z _ => ?_) (mem_univ x)
    simp only [Function.comp_apply, hf]
    exact lt_iff_of_adm hB hρ (adm_chi hG y) (adm_chi hG z)
  · have hv' : br v = 0 := not_not.1 hv
    have := hlow x
    have hk : key1 B br sn (fun v => top2 (arr G R ℓ v)) v = 4 * B := by simp [key1, hv']
    simp only [f, ofLex_toLex] at this
    simp only [f, Prod.Lex.toLex_le_toLex, hk]
    left
    exact this

end GraphLinear.KernelMachine.ColKey
