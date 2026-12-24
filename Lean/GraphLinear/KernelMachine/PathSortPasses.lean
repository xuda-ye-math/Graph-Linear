import GraphLinear.KernelMachine.TreeTravDfs

/-!
# The passes of the stage `pathSort`

The stage `pathSort` reads, for the `A` kernel arcs `j < A`, the tails `tl` (`a + 1005`), the
heads `hd` (`a + 1006`), the opposite arcs `op` (`a + 1007`), the flags `ws` of the arcs whose
word is the stored word (`a + 1024`), the flags `st` of the stored arcs (`a + 1025`), and the
positions `ps` of the `N` vertices in the branch list (`a + 1030`). The arc `j` is kept
(`PData.chosen`) when its tail comes first in the branch list, or, for a loop, when its word is
the smaller one, the stored one for equal words.

* `chosenCode_wp`: the bit of `chosen j` for the arc in a variable, into `t + 2810`;
* `pcountPass_wp`: the number of kept arcs, into `t + 2800`;
* `keyPass_wp`: the keys `ps (tl j)` and `ps (hd j)` into `a + 1110` and `a + 1111`;
* `outPass_wp`: the kept entries of a list of arcs (`a + 1118`), in order, into `a + 1034`.
-/

namespace GraphLinear.KernelMachine.PathSort

open Structured Routines TreeTrav

variable {w : ℕ}

/-- The numeric data of the arcs read by the stage. -/
structure PData where
  /-- The tails. -/
  tl : ℕ → ℕ
  /-- The heads. -/
  hd : ℕ → ℕ
  /-- The opposite arcs. -/
  op : ℕ → ℕ
  /-- The flags of the arcs whose word is the stored word. -/
  ws : ℕ → ℕ
  /-- The flags of the stored arcs. -/
  st : ℕ → ℕ
  /-- The positions of the vertices in the branch list. -/
  ps : ℕ → ℕ

namespace PData

/-- The arc `j` is kept: a nonloop from the endpoint listed first, a loop whose word is the
stored word when the opposite arc does not have it or when it is stored. -/
def chosen (D : PData) (j : ℕ) : Bool :=
  if D.tl j = D.hd j then decide (D.ws j ≠ 0 ∧ (D.ws (D.op j) = 0 ∨ D.st j ≠ 0))
  else decide (D.ps (D.tl j) < D.ps (D.hd j))

/-- The arrays of the data, for `A` arcs and `N` vertices. -/
structure At (D : PData) (A N a : ℕ) (σ : HState) : Prop where
  tl : σ.arr (a + 1005) = tab A D.tl
  hd : σ.arr (a + 1006) = tab A D.hd
  op : σ.arr (a + 1007) = tab A D.op
  ws : σ.arr (a + 1024) = tab A D.ws
  st : σ.arr (a + 1025) = tab A D.st
  ps : σ.arr (a + 1030) = tab N D.ps
  tlN : ∀ j < A, D.tl j < N
  hdN : ∀ j < A, D.hd j < N
  opA : ∀ j < A, D.op j < A

theorem At.of_arr {D : PData} {A N a : ℕ} {σ τ : HState} (h : D.At A N a σ)
    (he : ∀ i ∈ [1005, 1006, 1007, 1024, 1025, 1030], τ.arr (a + i) = σ.arr (a + i)) :
    D.At A N a τ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at he
  exact ⟨he.1.trans h.tl, he.2.1.trans h.hd, he.2.2.1.trans h.op, he.2.2.2.1.trans h.ws,
    he.2.2.2.2.1.trans h.st, he.2.2.2.2.2.trans h.ps, h.tlN, h.hdN, h.opA⟩

theorem At.setVar {D : PData} {A N a : ℕ} {σ : HState} (h : D.At A N a σ) (x v : ℕ) :
    D.At A N a (σ.setVar x v) :=
  ⟨h.tl, h.hd, h.op, h.ws, h.st, h.ps, h.tlN, h.hdN, h.opA⟩

end PData

/-! ### The kept arcs -/

/-- The bit of `chosen j` for the arc `j` in the variable `jv`, into `t + 2810`. -/
def chosenCode (t a jv : ℕ) : Stmt :=
  .seq (.load (t + 2803) (a + 1005) jv) <| .seq (.load (t + 2804) (a + 1006) jv) <|
  .seq (.alu .eq (t + 2805) (t + 2803) (t + 2804)) <|
  .ite (t + 2805)
    (.seq (.load (t + 2806) (a + 1024) jv) <| .seq (.load (t + 2807) (a + 1007) jv) <|
      .seq (.load (t + 2808) (a + 1024) (t + 2807)) <| .seq (.load (t + 2809) (a + 1025) jv) <|
      .ite (t + 2806)
        (.ite (t + 2808) (.ite (t + 2809) (.const (t + 2810) 1) (.const (t + 2810) 0))
          (.const (t + 2810) 1))
        (.const (t + 2810) 0))
    (.seq (.load (t + 2806) (a + 1030) (t + 2803)) <|
      .seq (.load (t + 2807) (a + 1030) (t + 2804)) <| .alu .lt (t + 2810) (t + 2806) (t + 2807))

theorem chosenCode_assigns {t a jv x : ℕ} (h : (chosenCode t a jv).Assigns x) :
    t + 2803 ≤ x ∧ x ≤ t + 2810 := by
  simp only [chosenCode, Stmt.Assigns] at h
  omega

theorem chosenCode_writes {t a jv B : ℕ} : ¬ (chosenCode t a jv).Writes B := by
  simp [chosenCode, Stmt.Writes]

/-- **The kept arcs**: `t + 2810` receives the bit of `chosen j`, in at most `12` operations. -/
theorem chosenCode_wp {t a jv A N j : ℕ} {D : PData} {σ : HState} (hD : D.At A N a σ)
    (hj : σ.var jv = j) (hjA : j < A) (hjv : jv < t + 2803 ∨ t + 2810 < jv) (hw : 2 < 2 ^ w) :
    WP w (chosenCode t a jv) (fun c τ => c ≤ 12 ∧
      τ.var (t + 2810) = if D.chosen j then 1 else 0) σ := by
  have e3 : jv ≠ t + 2803 := by omega
  have e4 : jv ≠ t + 2804 := by omega
  have e5 : jv ≠ t + 2805 := by omega
  have e6 : jv ≠ t + 2806 := by omega
  have e7 : jv ≠ t + 2807 := by omega
  have e8 : jv ≠ t + 2808 := by omega
  have hop := hD.opA j hjA
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  wp_simp [chosenCode, hj, hD.tl, hD.hd, hD.op, hD.ws, hD.st, hD.ps, getD_tab _ hjA,
    getD_tab _ hop, getD_tab _ (hD.tlN j hjA), getD_tab _ (hD.hdN j hjA), length_tab, e3, e4,
    e5, e6, e7, e8]
  refine ⟨hjA, hjA, by split_ifs <;> omega, ?_⟩
  unfold PData.chosen
  by_cases hl : D.tl j = D.hd j
  · simp only [hl, ↓reduceIte]
    refine ⟨hjA, hjA, hop, hjA, ?_⟩
    by_cases h1 : D.ws j = 0
    · simp [h1]
    · by_cases h2 : D.ws (D.op j) = 0
      · simp [h1, h2, hw0]
      · by_cases h3 : D.st j = 0 <;> simp [h1, h2, h3, hw0]
  · simp only [hl, ↓reduceIte]
    refine ⟨hD.tlN j hjA, hD.hdN j hjA, by split_ifs <;> omega, by omega, ?_⟩
    by_cases h : D.ps (D.tl j) < D.ps (D.hd j) <;> simp [h]

/-! ### The number of kept arcs -/

/-- The count of the kept arcs, into `t + 2800` (`A` in `t + 1000`). -/
def pcountPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2800) 0) <| forLoop (t + 2801) (t + 1000) (t + 2802) (t + 4) <|
    .seq (chosenCode t a (t + 2801))
      (.ite (t + 2810) (.alu .add (t + 2800) (t + 2800) (t + 4)) .skip)

theorem length_filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    ((List.range (k + 1)).filter p).length =
      ((List.range k).filter p).length + if p k then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : p k <;> simp [h]

/-- **The number of kept arcs**, in at most `17 A + 4` operations. -/
theorem pcountPass_wp {t a A N : ℕ} {D : PData} {σ : HState} (hD : D.At A N a σ)
    (hA : σ.var (t + 1000) = A) (h1 : σ.var (t + 4) = 1) (hw : A + 2 < 2 ^ w) :
    WP w (pcountPass t a) (fun c τ => c ≤ 17 * A + 4 ∧
      τ.var (t + 2800) = ((List.range A).filter D.chosen).length) σ := by
  rw [pcountPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const A (fun k ρ => ρ.var (t + 2800) = ((List.range k).filter D.chosen).length ∧
      D.At A N a ρ) 14
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [chosenCode, Stmt.Assigns]) (by simp [chosenCode, Stmt.Assigns])
    (by simp [chosenCode, Stmt.Assigns]) (by simp [hA]) (by simp [h1]) (by omega)
    (fun k ρ v h => ⟨by simpa using h.1, h.2.setVar _ _⟩)
    (fun k ρ v h => ⟨by simpa using h.1, h.2.setVar _ _⟩) ⟨by simp, hD.setVar _ _⟩
    (fun k ρ hk ⟨hP, hDρ⟩ hc _ hone => ?_) (fun c ρ hc ⟨hP, _⟩ _ _ _ _ => ⟨by omega, hP⟩)
  rw [wp_seq]
  refine ((chosenCode_wp hDρ hc hk (by omega) (by omega)).frame').mono
    fun c τ ⟨⟨hc', hres⟩, hf⟩ => ?_
  have hDτ : D.At A N a τ := hDρ.of_arr fun i _ => hf.arr _ chosenCode_writes
  have vP : τ.var (t + 2800) = ρ.var (t + 2800) :=
    hf.var _ fun h => by have := chosenCode_assigns h; omega
  have vo : τ.var (t + 4) = 1 := by
    rw [hf.var _ fun h => by have := chosenCode_assigns h; omega, hone]
  have hlen := length_filter_range_succ D.chosen k
  have hle : ((List.range k).filter D.chosen).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  rw [wp_ite]
  by_cases hck : D.chosen k = true
  · simp only [hres, hck, ↓reduceIte, one_ne_zero]
    wp_simp [vP, vo, hP]
    refine ⟨by omega, by omega, by simp [hlen, hck], hDτ.setVar _ _⟩
  · simp only [hres, hck]
    wp_simp
    refine ⟨by omega, by rw [vP, hP, hlen]; simp [hck], hDτ⟩

/-! ### The keys -/

/-- One round of the key pass for the arc `j` in `t + 2830`. -/
def keyRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 2832) (a + 1005) (t + 2830)) <| .seq (.load (t + 2833) (a + 1030) (t + 2832)) <|
  .seq (.store (a + 1110) (t + 2830) (t + 2833)) <|
  .seq (.load (t + 2834) (a + 1006) (t + 2830)) <| .seq (.load (t + 2835) (a + 1030) (t + 2834)) <|
  .store (a + 1111) (t + 2830) (t + 2835)

/-- The keys of the arcs: the positions of their tails and of their heads. -/
def keyPass (t a : ℕ) : Stmt := forLoop (t + 2830) (t + 1000) (t + 2831) (t + 4) (keyRound t a)

theorem set_tab_if {m k v : ℕ} {f g : ℕ → ℕ} (hv : v = f k) :
    (tab m fun i => if i < k then f i else g i).set k v =
      tab m fun i => if i < k + 1 then f i else g i := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  rw [Function.update_apply]
  by_cases h : i = k
  · subst h; simp [hv]
  · simp only [h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- **The keys**: `a + 1110` and `a + 1111` receive the positions of the tails and of the heads,
in `9 A + 3` operations. -/
theorem keyPass_wp {t a A N : ℕ} {D : PData} {σ : HState} (hD : D.At A N a σ)
    (hA : σ.var (t + 1000) = A) (h1 : σ.var (t + 4) = 1)
    (hK₁ : (σ.arr (a + 1110)).length = A) (hK₂ : (σ.arr (a + 1111)).length = A)
    (hw : A + 1 < 2 ^ w) :
    WP w (keyPass t a) (fun c τ => c ≤ 9 * A + 3 ∧
      τ.arr (a + 1110) = tab A (fun j => D.ps (D.tl j)) ∧
      τ.arr (a + 1111) = tab A (fun j => D.ps (D.hd j))) σ := by
  refine forLoop_wp_const A (fun k ρ => D.At A N a ρ ∧
      ρ.arr (a + 1110) = tab A (fun i => if i < k then D.ps (D.tl i)
        else (σ.arr (a + 1110))[i]?.getD 0) ∧
      ρ.arr (a + 1111) = tab A (fun i => if i < k then D.ps (D.hd i)
        else (σ.arr (a + 1111))[i]?.getD 0)) 6
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [keyRound, Stmt.Assigns]) (by simp [keyRound, Stmt.Assigns])
    (by simp [keyRound, Stmt.Assigns]) hA h1 hw
    (fun k ρ v h => ⟨h.1.setVar _ _, by simpa using h.2⟩)
    (fun k ρ v h => ⟨h.1.setVar _ _, by simpa using h.2⟩)
    ⟨hD, by simpa using eq_tab hK₁, by simpa using eq_tab hK₂⟩
    (fun k ρ hk ⟨hDρ, h10, h11⟩ hc _ _ => ?_)
    (fun c ρ hc ⟨_, h10, h11⟩ _ _ _ _ => ⟨by omega, ?_, ?_⟩)
  · have ht := hDρ.tlN k hk
    have hh := hDρ.hdN k hk
    wp_simp [keyRound, hc, hDρ.tl, hDρ.hd, hDρ.ps, h10, h11, getD_tab _ hk, getD_tab _ ht,
      getD_tab _ hh, length_tab]
    refine ⟨hk, ht, hk, hk, hh, hk, le_rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, hDρ.tlN, hDρ.hdN, hDρ.opA⟩,
      set_tab_if rfl, set_tab_if rfl⟩ <;> simp [hDρ.tl, hDρ.hd, hDρ.op, hDρ.ws, hDρ.st, hDρ.ps]
  · rw [h10]
    exact tab_congr fun i hi => by simp [hi]
  · rw [h11]
    exact tab_congr fun i hi => by simp [hi]

/-! ### The kept arcs in sorted order -/

/-- One round of the output pass for the position `i` in `t + 2840`: `j := OUT[i]`, and when
`j` is kept, `R[cnt] := j` and `cnt := cnt + 1`. -/
def outRound (t a : ℕ) : Stmt :=
  .seq (.load (t + 2842) (a + 1118) (t + 2840)) <| .seq (chosenCode t a (t + 2842)) <|
  .ite (t + 2810)
    (.seq (.store (a + 1034) (t + 2811) (t + 2842)) (.alu .add (t + 2811) (t + 2811) (t + 4)))
    .skip

/-- The kept entries of `OUT = a + 1118`, in order, into `R = a + 1034`. -/
def outPass (t a : ℕ) : Stmt :=
  .seq (.const (t + 2811) 0) (forLoop (t + 2840) (t + 1000) (t + 2841) (t + 4) (outRound t a))

theorem filter_take_succ (p : ℕ → Bool) {M : List ℕ} {k : ℕ} (hk : k < M.length) :
    (M.take (k + 1)).filter p = (M.take k).filter p ++ if p M[k] then [M[k]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
  by_cases h : p M[k] <;> simp [h]

/-- **The kept arcs in order**: `R` receives the kept entries of the list `M` in `OUT`, in at
most `19 A + 4` operations. -/
theorem outPass_wp {t a A N : ℕ} {D : PData} {M : List ℕ} {σ : HState} (hD : D.At A N a σ)
    (hA : σ.var (t + 1000) = A) (h1 : σ.var (t + 4) = 1) (hM : σ.arr (a + 1118) = M)
    (hMl : M.length = A) (hMA : ∀ x ∈ M, x < A)
    (hR : σ.arr (a + 1034) = List.replicate (M.filter D.chosen).length 0) (hw : A + 2 < 2 ^ w) :
    WP w (outPass t a) (fun c τ => c ≤ 19 * A + 4 ∧ τ.arr (a + 1034) = M.filter D.chosen) σ := by
  set L := (M.filter D.chosen).length with hL
  have hle : ∀ k, ((M.take k).filter D.chosen).length ≤ L := fun k =>
    ((List.take_sublist k M).filter _).length_le
  rw [outPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp_const A (fun k ρ => ρ.var (t + 2811) = ((M.take k).filter D.chosen).length ∧
      ρ.arr (a + 1034) = (M.take k).filter D.chosen ++
        List.replicate (L - ((M.take k).filter D.chosen).length) 0 ∧
      ρ.arr (a + 1118) = M ∧ D.At A N a ρ) 16
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [outRound, chosenCode, Stmt.Assigns]) (by simp [outRound, chosenCode, Stmt.Assigns])
    (by simp [outRound, chosenCode, Stmt.Assigns]) (by simp [hA]) (by simp [h1]) (by omega)
    (fun k ρ v h => ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1,
      h.2.2.2.setVar _ _⟩)
    (fun k ρ v h => ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1,
      h.2.2.2.setVar _ _⟩) ⟨by simp, by simp [hR], by simp [hM], hD.setVar _ _⟩
    (fun k ρ hk ⟨hcnt, hRk, hMk, hDρ⟩ hc _ hone => ?_)
    (fun c ρ hc ⟨_, hRk, _, _⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hkM : k < M.length := by omega
    have hxA : M[k] < A := hMA _ (List.getElem_mem hkM)
    have hsucc := filter_take_succ D.chosen hkM
    have hl1 := hle (k + 1)
    rw [outRound, wp_seq, wp_load]
    refine ⟨by rw [hMk, hc]; omega, ?_⟩
    rw [wp_seq]
    simp only [hMk, hc, List.getElem?_eq_getElem hkM, Option.getD_some]
    refine ((chosenCode_wp (j := M[k]) (hDρ.setVar _ _) (by simp) hxA (by omega)
      (by omega)).frame').mono fun c τ ⟨⟨hc', hres⟩, hf⟩ => ?_
    have nA : ∀ x, ¬ (t + 2803 ≤ x ∧ x ≤ t + 2810) → τ.var x = ρ.var x ∨ x = t + 2842 := by
      intro x hx
      by_cases hx2 : x = t + 2842
      · exact Or.inr hx2
      · left
        rw [hf.var _ fun h => hx (chosenCode_assigns h)]
        simp [hx2]
    have hDτ : D.At A N a τ := (hDρ.setVar _ _).of_arr fun i _ => hf.arr _ chosenCode_writes
    have vj : τ.var (t + 2842) = M[k] := by
      rw [hf.var _ fun h => by have := chosenCode_assigns h; omega]
      simp
    have vc : τ.var (t + 2811) = ((M.take k).filter D.chosen).length := by
      rcases nA (t + 2811) (by omega) with h | h
      · rw [h, hcnt]
      · omega
    have vo : τ.var (t + 4) = 1 := by
      rcases nA (t + 4) (by omega) with h | h
      · rw [h, hone]
      · omega
    have aR : τ.arr (a + 1034) = ρ.arr (a + 1034) := by
      rw [hf.arr _ chosenCode_writes]
      simp
    have aM : τ.arr (a + 1118) = M := by
      rw [hf.arr _ chosenCode_writes]
      simp [hMk]
    rw [wp_ite]
    by_cases hck : D.chosen M[k] = true
    · simp only [hres, hck, ↓reduceIte, one_ne_zero]
      rw [hck] at hsucc
      simp only [↓reduceIte] at hsucc
      rw [hsucc, List.length_append, List.length_singleton] at hl1
      wp_simp [vj, vc, vo, aR, hRk]
      have hkA : ((M.take k).filter D.chosen).length ≤ k :=
        (List.length_filter_le _ _).trans (by simp)
      refine ⟨by simp; omega, by omega, by omega, by simp [hsucc], ?_, aM, ?_⟩
      · rw [show L - ((M.take k).filter D.chosen).length =
          (L - ((M.take k).filter D.chosen).length - 1) + 1 by omega, set_append_replicate,
          hsucc]
        congr 2
        simp only [List.length_append, List.length_singleton]
        omega
      · refine (hDτ.of_arr fun i hi => ?_).setVar _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have hck' : D.chosen M[k] = false := by simpa using hck
      simp only [hres, hck', Bool.false_eq_true, ↓reduceIte]
      simp only [hck', Bool.false_eq_true, ↓reduceIte, List.append_nil] at hsucc
      wp_simp
      refine ⟨by omega, by rw [vc, hsucc], by rw [aR, hRk, hsucc], aM, hDτ⟩
  · rw [hRk, List.take_of_length_le (by omega), Nat.sub_self, List.replicate_zero,
      List.append_nil]

end GraphLinear.KernelMachine.PathSort
