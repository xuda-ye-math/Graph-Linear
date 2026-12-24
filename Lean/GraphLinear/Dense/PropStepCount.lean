import GraphLinear.Dense.PropStepFun
import GraphLinear.Routines.Keeps
import GraphLinear.Structured.ForLoop
import GraphLinear.Structured.Runs

/-!
# One propagation step on the word RAM: the cell sizes and the split of the active list

Two passes over the indices of the active list of a propagation step (`s` in the variable
`v + 7`, the vertices in the array `d + 5`, their colours in the array `d + 6`):

* `countPass`: the array `d + 20` of `s` cells receives the number of indices of every colour,
  `cnt key s` (`countPass_wp`, at most `7 s + 3` operations);
* `splitPass`: along the indices sorted by colour (array `d + 23`), the vertices of the
  singleton cells are appended to the names (array `d + 3`, after the `v + 6` names) and get
  the code `0`; the other vertices are listed with their colours in the arrays `d + 24`,
  `d + 25` and get the code `1 +` their position there (array `d + 4`) (`splitPass_wp`, at
  most `14 s + 5` operations). The variables `v + 43` and `v + 44` receive the numbers of the
  two kinds of vertices.
-/

namespace GraphLinear.Dense.PropStep

open Machine Structured Routines

variable {w : ℕ}

/-! ### The cell sizes -/

/-- `CNT[key i] += 1` for the index `i` in the variable `v + 30`. -/
def countRound (t v d : ℕ) : Stmt :=
  .seq (.load (v + 32) (d + 6) (v + 30)) <| .seq (.load (v + 33) (d + 20) (v + 32)) <|
    .seq (.alu .add (v + 33) (v + 33) (t + 4)) (.store (d + 20) (v + 32) (v + 33))

/-- The counts of the colours of the `s` indices. -/
def countPass (t v d : ℕ) : Stmt := forLoop (v + 30) (v + 7) (v + 31) (t + 4) (countRound t v d)

theorem countPass_core {t v d s : ℕ} {key : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1)
    (hkey : ∀ i < s, key i < s) (hK : ∀ i < s, (σ.arr (d + 6))[i]?.getD 0 = key i)
    (hlen : s ≤ (σ.arr (d + 6)).length) (hC : σ.arr (d + 20) = tab s fun _ => 0)
    (hw : s + 1 < 2 ^ w) :
    WP w (countPass t v d) (fun c τ => c ≤ 7 * s + 3 ∧ τ.arr (d + 20) = tab s (cnt key s)) σ := by
  refine forLoop_wp_const s (fun i ρ => ρ.arr (d + 6) = σ.arr (d + 6) ∧
      ρ.arr (d + 20) = tab s (cnt key i)) 4
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [countRound, Stmt.Assigns]) (by simp [countRound, Stmt.Assigns])
    (by simp [countRound, Stmt.Assigns]; omega) hs h1 hw
    (fun k ρ x h => by simpa using h) (fun k ρ x h => by simpa using h)
    ⟨rfl, by rw [hC]; exact tab_congr fun γ _ => (cnt_zero key γ).symm⟩
    (fun i ρ hi ⟨h6, hc⟩ hiv _ hone => ?_) (fun c ρ hc ⟨_, hC'⟩ _ _ _ _ => ⟨by omega, hC'⟩)
  have hki := hkey i hi
  have hcl : cnt key i (key i) ≤ i := (Finset.card_filter_le _ _).trans (by simp)
  have e28 : t ≠ v + 28 := by omega
  have e29 : t ≠ v + 29 := by omega
  wp_simp [countRound, hiv, h6, hK i hi, hc, hone, getD_tab _ hki, set_tab, e28, e29]
  refine ⟨by omega, by simpa using hki, by omega, by simpa using hki, le_rfl, ?_⟩
  refine tab_congr fun γ _ => ?_
  rw [cnt_succ, Function.update_apply]
  split_ifs with h₁ h₂ h₂
  · rw [h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

/-- **The cell sizes.** The array `d + 20` of `s` zeros receives the counts `cnt key s` of the
colours `key i < s` of the indices `i < s` (read from the array `d + 6`), in at most `7 s + 3`
operations; only the variables `v + 30, …, v + 33` and the array `d + 20` change. -/
theorem countPass_wp {t v d s : ℕ} {key : ℕ → ℕ} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1)
    (hkey : ∀ i < s, key i < s) (hK : ∀ i < s, (σ.arr (d + 6))[i]?.getD 0 = key i)
    (hlen : s ≤ (σ.arr (d + 6)).length) (hC : σ.arr (d + 20) = tab s fun _ => 0)
    (hw : s + 1 < 2 ^ w) :
    WP w (countPass t v d) (fun c τ => c ≤ 7 * s + 3 ∧ τ.arr (d + 20) = tab s (cnt key s) ∧
      Keeps (win v 30 34) (· = d + 20) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((countPass_core ht hs h1 hkey hK hlen hC hw).frame').used_frame
    fun B _ => by simp [countPass, forLoop, countRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hC'⟩, hf⟩, hu⟩ => ⟨hc, hC', hf.keeps (fun x h => by
        simp only [countPass, forLoop, countRound, Stmt.Assigns, or_false] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [countPass, forLoop, countRound, Stmt.Writes, false_or, or_false] at h; exact h)
      (by simp [countPass, forLoop, countRound, Stmt.Reads])
      (by simp [countPass, forLoop, countRound, Stmt.Prints])
      (by simp [countPass, forLoop, countRound, Stmt.Moves]), hf.live, hu⟩

/-! ### The split -/

/-- One index of the split: the index `i := OUT[p]`, its vertex `y` and its colour `g`. A vertex
of a singleton cell is appended to the names and gets the code `0`; another vertex is listed
with its colour and gets the code `1 +` its position in the list. -/
def splitRound (t v d : ℕ) : Stmt :=
  .seq (.load (v + 36) (d + 23) (v + 34)) <| .seq (.load (v + 37) (d + 5) (v + 36)) <|
  .seq (.load (v + 38) (d + 6) (v + 36)) <| .seq (.load (v + 39) (d + 20) (v + 38)) <|
  .seq (.alu .eq (v + 40) (v + 39) (t + 4)) <|
  .ite (v + 40)
    (.seq (.alu .add (v + 41) (v + 6) (v + 43)) <| .seq (.store (d + 3) (v + 41) (v + 37)) <|
      .seq (.const (v + 42) 0) <| .seq (.store (d + 4) (v + 37) (v + 42))
        (.alu .add (v + 43) (v + 43) (t + 4)))
    (.seq (.store (d + 24) (v + 44) (v + 37)) <| .seq (.store (d + 25) (v + 44) (v + 38)) <|
      .seq (.alu .add (v + 44) (v + 44) (t + 4)) (.store (d + 4) (v + 37) (v + 44)))

/-- The split of the `s` sorted indices. -/
def splitPass (t v d : ℕ) : Stmt :=
  .seq (.const (v + 43) 0) <| .seq (.const (v + 44) 0) <|
    forLoop (v + 34) (v + 7) (v + 35) (t + 4) (splitRound t v d)

section Split

variable (O : List ℕ) (cf key vtx : ℕ → ℕ)

/-- The vertices of the singleton cells among the first `p` sorted indices. -/
def wPre (p : ℕ) : List ℕ := ((O.take p).filter fun i => cf (key i) = 1).map vtx

/-- The vertices of the other cells among the first `p` sorted indices. -/
def kPre (p : ℕ) : List ℕ := ((O.take p).filter fun i => cf (key i) ≠ 1).map vtx

/-- The colours of the vertices of `kPre`. -/
def cPre (p : ℕ) : List ℕ := ((O.take p).filter fun i => cf (key i) ≠ 1).map key

/-- The codes after the first `p` sorted indices, from the codes `c0`. -/
def codePre (c0 : ℕ → ℕ) (p y : ℕ) : ℕ :=
  if y ∈ (O.take p).map vtx then stCode (kPre O cf key vtx p) y else c0 y

/-- The names after the first `p` sorted indices, from the array `old` with `nn` names. -/
def namePre (nn : ℕ) (old : ℕ → ℕ) (p j : ℕ) : ℕ :=
  if nn ≤ j ∧ j < nn + (wPre O cf key vtx p).length then (wPre O cf key vtx p).getD (j - nn) 0
  else old j

end Split

theorem getD_append_singleton (L : List ℕ) (x q : ℕ) :
    (L ++ [x]).getD q 0 = if q = L.length then x else L.getD q 0 := by
  rcases lt_trichotomy q L.length with h | rfl | h
  · rw [List.getD_append _ _ _ _ h]
    simp only [show q ≠ L.length by omega, ↓reduceIte]
  · simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp only [show q ≠ L.length by omega, ↓reduceIte]

theorem take_succ_getD {O : List ℕ} {p : ℕ} (hp : p < O.length) :
    O.take (p + 1) = O.take p ++ [O[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp]
  rfl

theorem not_mem_take_map {O : List ℕ} {vtx : ℕ → ℕ} (hnd : (O.map vtx).Nodup) {p : ℕ}
    (hp : p < O.length) : vtx O[p] ∉ (O.take p).map vtx := by
  intro h
  have hd : (O.map vtx) = (O.take p).map vtx ++ (O.drop p).map vtx := by
    rw [← List.map_append, List.take_append_drop]
  rw [hd] at hnd
  have hm : vtx O[p] ∈ (O.drop p).map vtx :=
    List.mem_map_of_mem (List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp⟩)
  exact List.disjoint_of_nodup_append hnd h hm

/-- The state of the split after `p` sorted indices. -/
structure SplitAt (v d n s nn : ℕ) (O : List ℕ) (cf key vtx c0 old : ℕ → ℕ) (σ : HState)
    (p : ℕ) (ρ : HState) : Prop where
  out : ρ.arr (d + 23) = σ.arr (d + 23)
  a5 : ρ.arr (d + 5) = σ.arr (d + 5)
  a6 : ρ.arr (d + 6) = σ.arr (d + 6)
  a20 : ρ.arr (d + 20) = σ.arr (d + 20)
  vnn : ρ.var (v + 6) = nn
  nw : ρ.var (v + 43) = (wPre O cf key vtx p).length
  nk : ρ.var (v + 44) = (kPre O cf key vtx p).length
  names : ρ.arr (d + 3) = tab n (namePre O cf key vtx nn old p)
  codes : ρ.arr (d + 4) = tab n (codePre O cf key vtx c0 p)
  kv : ρ.arr (d + 24) = tab s fun q => (kPre O cf key vtx p).getD q 0
  kc : ρ.arr (d + 25) = tab s fun q => (cPre O cf key p).getD q 0

theorem length_wPre_add (O : List ℕ) (cf key vtx : ℕ → ℕ) (p : ℕ) :
    (wPre O cf key vtx p).length + (kPre O cf key vtx p).length = min p O.length := by
  have h := List.length_eq_length_filter_add (l := O.take p) (fun i => decide (cf (key i) = 1))
  rw [List.length_take] at h
  have e : (O.take p).filter (fun i => !decide (cf (key i) = 1)) =
      (O.take p).filter fun i => cf (key i) ≠ 1 := List.filter_congr fun i _ => by simp
  rw [e] at h
  simp only [wPre, kPre, List.length_map]
  omega

section Steps

variable {O : List ℕ} {cf key vtx : ℕ → ℕ} {p : ℕ}

theorem kPre_subset (p : ℕ) : ∀ y ∈ kPre O cf key vtx p, y ∈ (O.take p).map vtx :=
  fun _ hy => (List.filter_sublist.map vtx).subset hy

theorem pre_succ_single (hpO : p < O.length) (hsg : cf (key O[p]) = 1) :
    wPre O cf key vtx (p + 1) = wPre O cf key vtx p ++ [vtx O[p]] ∧
      kPre O cf key vtx (p + 1) = kPre O cf key vtx p ∧
      cPre O cf key (p + 1) = cPre O cf key p := by
  have e : ([O[p]].filter fun i => decide (cf (key i) = 1)) = [O[p]] := by
    rw [List.filter_singleton]; simp [hsg]
  have e' : ([O[p]].filter fun i => decide (cf (key i) ≠ 1)) = [] := by
    rw [List.filter_singleton]; simp [hsg]
  simp only [wPre, kPre, cPre, take_succ_getD hpO, List.filter_append, e, e', List.append_nil,
    List.map_append, List.map_cons, List.map_nil, and_self]

theorem pre_succ_ns (hpO : p < O.length) (hsg : ¬ cf (key O[p]) = 1) :
    wPre O cf key vtx (p + 1) = wPre O cf key vtx p ∧
      kPre O cf key vtx (p + 1) = kPre O cf key vtx p ++ [vtx O[p]] ∧
      cPre O cf key (p + 1) = cPre O cf key p ++ [key O[p]] := by
  have e : ([O[p]].filter fun i => decide (cf (key i) = 1)) = [] := by
    rw [List.filter_singleton]; simp [hsg]
  have e' : ([O[p]].filter fun i => decide (cf (key i) ≠ 1)) = [O[p]] := by
    rw [List.filter_singleton]; simp [hsg]
  simp only [wPre, kPre, cPre, take_succ_getD hpO, List.filter_append, e, e', List.append_nil,
    List.map_append, List.map_cons, List.map_nil, and_self]

theorem length_cPre (p : ℕ) :
    (cPre O cf key p).length = (kPre O cf key vtx p).length := by
  simp [cPre, kPre]

theorem length_wPre_le (p : ℕ) :
    (wPre O cf key vtx p).length ≤ (O.filter fun i => cf (key i) = 1).length := by
  rw [wPre, List.length_map]
  exact ((List.take_sublist p O).filter _).length_le

theorem namePre_succ {nn : ℕ} {old : ℕ → ℕ} {y : ℕ}
    (hW : wPre O cf key vtx (p + 1) = wPre O cf key vtx p ++ [y]) (j : ℕ) :
    namePre O cf key vtx nn old (p + 1) j =
      Function.update (namePre O cf key vtx nn old p) (nn + (wPre O cf key vtx p).length) y j := by
  unfold namePre
  rw [hW, List.length_append, List.length_singleton, Function.update_apply]
  by_cases hj : j = nn + (wPre O cf key vtx p).length
  · subst hj
    simp
  · simp only [hj, ↓reduceIte, getD_append_singleton]
    by_cases h₁ : nn ≤ j ∧ j < nn + (wPre O cf key vtx p).length
    · simp only [show nn ≤ j ∧ j < nn + ((wPre O cf key vtx p).length + 1) from
        ⟨h₁.1, by omega⟩, h₁, show j - nn ≠ (wPre O cf key vtx p).length by omega, ↓reduceIte]
    · simp only [show ¬ (nn ≤ j ∧ j < nn + ((wPre O cf key vtx p).length + 1)) by omega, h₁,
        ↓reduceIte]

theorem namePre_succ_ns {nn : ℕ} {old : ℕ → ℕ}
    (hW : wPre O cf key vtx (p + 1) = wPre O cf key vtx p) :
    namePre O cf key vtx nn old (p + 1) = namePre O cf key vtx nn old p := by
  funext j
  unfold namePre
  rw [hW]

theorem codePre_succ {c0 : ℕ → ℕ} (hpO : p < O.length) (hny : vtx O[p] ∉ (O.take p).map vtx)
    {K' : List ℕ} (hK : kPre O cf key vtx (p + 1) = K')
    (hK' : K' = kPre O cf key vtx p ∨ K' = kPre O cf key vtx p ++ [vtx O[p]]) (y : ℕ) :
    codePre O cf key vtx c0 (p + 1) y = Function.update (codePre O cf key vtx c0 p) (vtx O[p])
      (stCode K' (vtx O[p])) y := by
  have hnk : vtx O[p] ∉ kPre O cf key vtx p := fun h => hny (kPre_subset p _ h)
  unfold codePre
  rw [take_succ_getD hpO, List.map_append, hK, Function.update_apply]
  by_cases hy : y = vtx O[p]
  · subst hy
    simp
  · have hm : y ∈ (O.take p).map vtx ++ [vtx O[p]] ↔ y ∈ (O.take p).map vtx := by simp [hy]
    have hs : stCode K' y = stCode (kPre O cf key vtx p) y := by
      rcases hK' with rfl | rfl
      · rfl
      · rw [stCode_append hnk]
        simp only [hy, ↓reduceIte]
    simp only [List.map_cons, List.map_nil, hm, hy, ↓reduceIte, hs]

end Steps

theorem splitRound_wp {t v d n s nn p : ℕ} {O : List ℕ} {cf key vtx c0 old : ℕ → ℕ}
    {σ ρ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hOl : O.length = s)
    (hOs : ∀ i ∈ O, i < s) (hnd : (O.map vtx).Nodup) (hsn : s ≤ n)
    (hvtx : ∀ i < s, (σ.arr (d + 5))[i]?.getD 0 = vtx i)
    (hkey : ∀ i < s, (σ.arr (d + 6))[i]?.getD 0 = key i)
    (hvn : ∀ i < s, vtx i < n) (hks : ∀ i < s, key i < s)
    (hcf : σ.arr (d + 20) = tab s cf) (hO : σ.arr (d + 23) = O)
    (hl5 : s ≤ (σ.arr (d + 5)).length) (hl6 : s ≤ (σ.arr (d + 6)).length)
    (hnW : nn + (O.filter fun i => cf (key i) = 1).length ≤ n) (hw : 2 * n + 2 < 2 ^ w)
    (hp : p < s) (h : SplitAt v d n s nn O cf key vtx c0 old σ p ρ) (hpv : ρ.var (v + 34) = p)
    (hone : ρ.var (t + 4) = 1) :
    WP w (splitRound t v d) (fun c ρ' => c ≤ 11 ∧
      SplitAt v d n s nn O cf key vtx c0 old σ (p + 1) ρ') ρ := by
  have hpO : p < O.length := by omega
  set i := O[p] with hi_def
  have his : i < s := hOs i (List.getElem_mem hpO)
  have hOi : (ρ.arr (d + 23))[p]?.getD 0 = i := by
    rw [h.out, hO, List.getElem?_eq_getElem hpO, Option.getD_some]
  have h5 : (ρ.arr (d + 5))[i]?.getD 0 = vtx i := by rw [h.a5]; exact hvtx i his
  have h6 : (ρ.arr (d + 6))[i]?.getD 0 = key i := by rw [h.a6]; exact hkey i his
  have h20 : (ρ.arr (d + 20))[key i]?.getD 0 = cf (key i) := by
    rw [h.a20, hcf, getD_tab _ (hks i his)]
  have hl23 : (ρ.arr (d + 23)).length = s := by rw [h.out, hO, hOl]
  have hl5' : s ≤ (ρ.arr (d + 5)).length := by rw [h.a5]; exact hl5
  have hl6' : s ≤ (ρ.arr (d + 6)).length := by rw [h.a6]; exact hl6
  have hl20 : (ρ.arr (d + 20)).length = s := by rw [h.a20, hcf, length_tab]
  have e32 : t ≠ v + 32 := by omega
  have e33 : t ≠ v + 33 := by omega
  have e34 : t ≠ v + 34 := by omega
  have e35 : t ≠ v + 35 := by omega
  have e36 : t ≠ v + 36 := by omega
  have e37 : t ≠ v + 37 := by omega
  have e38 : t ≠ v + 38 := by omega
  have e39 : t ≠ v + 39 := by omega
  have e40 : t ≠ v + 40 := by omega
  have hvy := hvn i his
  have hny := not_mem_take_map hnd hpO
  have htk := take_succ_getD hpO
  have hlen := length_wPre_add O cf key vtx p
  have hnk' : vtx i ∉ kPre O cf key vtx p := fun h' => hny (kPre_subset p _ h')
  have hki := hks i his
  by_cases hsg : cf (key i) = 1
  · obtain ⟨hW1, hK1, hC1⟩ := pre_succ_single (vtx := vtx) hpO hsg
    have hle := length_wPre_le (vtx := vtx) (cf := cf) (key := key) (O := O) (p + 1)
    rw [hW1, List.length_append, List.length_singleton] at hle
    wp_simp [splitRound, hpv, hOi, h5, h6, h20, hl23, hone, hsg, h.vnn, h.nw, h.names, h.codes,
      e32, e33, e34, e35, e36, e37, e38, e39, e40, set_tab]
    refine ⟨hp, by omega, by omega, by omega, by omega, by omega, by simp; omega,
      by simp; omega, by omega, le_rfl, ?_⟩
    refine ⟨by simp [h.out], by simp [h.a5], by simp [h.a6], by simp [h.a20], by simp [h.vnn],
      by simp [hW1], by simp [hK1, h.nk], ?_, ?_, by simp [hK1, h.kv], by simp [hC1, h.kc]⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte,
        show d + 3 ≠ d + 4 by omega]
      exact tab_congr fun j _ => (namePre_succ hW1 j).symm
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      refine tab_congr fun y _ => ?_
      rw [codePre_succ hpO hny hK1 (Or.inl rfl), stCode_of_not_mem hnk']
  · obtain ⟨hW1, hK1, hC1⟩ := pre_succ_ns (vtx := vtx) hpO hsg
    have hkp : (kPre O cf key vtx p).length < s := by
      have := hlen
      rw [Nat.min_eq_left hpO.le] at this
      omega
    wp_simp [splitRound, hpv, hOi, h5, h6, h20, hl23, hone, hsg, h.nk, h.kv, h.kc, h.codes,
      e32, e33, e34, e35, e36, e37, e38, e39, e40, set_tab]
    refine ⟨hp, by omega, by omega, by omega, by simp; omega, by simp; omega,
      by omega, by simp; omega, by omega, ?_⟩
    refine ⟨by simp [h.out], by simp [h.a5], by simp [h.a6], by simp [h.a20], by simp [h.vnn],
      by simp [hW1, h.nw], by simp [hK1], ?_, ?_, ?_, ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, show d + 3 ≠ d + 4 by omega,
        show d + 3 ≠ d + 24 by omega, show d + 3 ≠ d + 25 by omega, ↓reduceIte, h.names]
      rw [namePre_succ_ns hW1]
    · simp only [HState.setArr_arr, ↓reduceIte]
      refine tab_congr fun y _ => ?_
      rw [codePre_succ hpO hny hK1 (Or.inr rfl), stCode_append hnk', ← hi_def]
      simp
    · simp only [HState.setVar_arr, HState.setArr_arr, show d + 24 ≠ d + 4 by omega,
        show d + 24 ≠ d + 25 by omega, ↓reduceIte]
      refine tab_congr fun q _ => ?_
      rw [hK1, getD_append_singleton, Function.update_apply]
    · simp only [HState.setVar_arr, HState.setArr_arr, show d + 25 ≠ d + 4 by omega,
        ↓reduceIte]
      refine tab_congr fun q _ => ?_
      rw [hC1, getD_append_singleton, Function.update_apply, length_cPre (vtx := vtx), ← hi_def]

theorem SplitAt.setVar {v d n s nn : ℕ} {O : List ℕ} {cf key vtx c0 old : ℕ → ℕ} {σ ρ : HState}
    {p : ℕ} (h : SplitAt v d n s nn O cf key vtx c0 old σ p ρ) {x : ℕ} (h6 : x ≠ v + 6)
    (h43 : x ≠ v + 43) (h44 : x ≠ v + 44) (y : ℕ) :
    SplitAt v d n s nn O cf key vtx c0 old σ p (ρ.setVar x y) :=
  ⟨h.out, h.a5, h.a6, h.a20, by simp [Ne.symm h6, h.vnn], by simp [Ne.symm h43, h.nw],
    by simp [Ne.symm h44, h.nk], h.names, h.codes, h.kv, h.kc⟩

theorem splitPass_core {t v d n s nn : ℕ} {O : List ℕ} {cf key vtx c0 old : ℕ → ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hOl : O.length = s)
    (hOs : ∀ i ∈ O, i < s) (hnd : (O.map vtx).Nodup) (hsn : s ≤ n)
    (hvtx : ∀ i < s, (σ.arr (d + 5))[i]?.getD 0 = vtx i)
    (hkey : ∀ i < s, (σ.arr (d + 6))[i]?.getD 0 = key i)
    (hvn : ∀ i < s, vtx i < n) (hks : ∀ i < s, key i < s)
    (hcf : σ.arr (d + 20) = tab s cf) (hO : σ.arr (d + 23) = O)
    (hl5 : s ≤ (σ.arr (d + 5)).length) (hl6 : s ≤ (σ.arr (d + 6)).length)
    (hnW : nn + (O.filter fun i => cf (key i) = 1).length ≤ n) (hw : 2 * n + 2 < 2 ^ w)
    (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1) (hnn : σ.var (v + 6) = nn)
    (h3 : σ.arr (d + 3) = tab n old) (h4 : σ.arr (d + 4) = tab n c0)
    (h24 : σ.arr (d + 24) = tab s fun _ => 0) (h25 : σ.arr (d + 25) = tab s fun _ => 0) :
    WP w (splitPass t v d) (fun c τ => c ≤ 14 * s + 5 ∧
      SplitAt v d n s nn O cf key vtx c0 old σ s τ) σ := by
  rw [splitPass, wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  set σ₁ := (σ.setVar (v + 43) 0).setVar (v + 44) 0 with hσ₁
  have h0 : SplitAt v d n s nn O cf key vtx c0 old σ 0 σ₁ := by
    refine ⟨by simp [hσ₁], by simp [hσ₁], by simp [hσ₁], by simp [hσ₁], by simp [hσ₁, hnn],
      by simp [hσ₁, wPre], by simp [hσ₁, kPre], ?_, ?_, ?_, ?_⟩
    · rw [hσ₁, HState.setVar_arr, HState.setVar_arr, h3]
      exact tab_congr fun j _ => by simp [namePre, wPre]
    · rw [hσ₁, HState.setVar_arr, HState.setVar_arr, h4]
      exact tab_congr fun j _ => by simp [codePre]
    · rw [hσ₁, HState.setVar_arr, HState.setVar_arr, h24]
      exact tab_congr fun j _ => by simp [kPre]
    · rw [hσ₁, HState.setVar_arr, HState.setVar_arr, h25]
      exact tab_congr fun j _ => by simp [cPre]
  refine forLoop_wp_const s (fun p ρ => SplitAt v d n s nn O cf key vtx c0 old σ p ρ) 11
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [splitRound, Stmt.Assigns]) (by simp [splitRound, Stmt.Assigns])
    (by simp [splitRound, Stmt.Assigns]; omega)
    (by rw [hσ₁]; simp [hs]) (by rw [hσ₁]; simp [show t ≠ v + 39 by omega,
      show t ≠ v + 40 by omega, h1]) (by omega)
    (fun k ρ x h => h.setVar (by omega) (by omega) (by omega) x)
    (fun k ρ x h => h.setVar (by omega) (by omega) (by omega) x) h0
    (fun p ρ hp h hpv _ hone => splitRound_wp ht hOl hOs hnd hsn hvtx hkey hvn hks hcf hO hl5 hl6
      hnW hw hp h hpv hone)
    (fun c ρ hc h _ _ _ _ => ⟨by omega, h⟩)

/-- **The split** of the `s` indices sorted by colour (array `d + 23`) with the cell sizes `cf`
(array `d + 20`): the vertices of the singleton cells are written after the `nn` names (array
`d + 3`) and get the code `0`, the other vertices and their colours are listed in the arrays
`d + 24`, `d + 25` and get the code `1 +` their position (array `d + 4`), in at most `14 s + 5`
operations; only the variables `v + 34, …, v + 44` and the arrays `d + 3`, `d + 4`, `d + 24`,
`d + 25` change. -/
theorem splitPass_wp {t v d n s nn : ℕ} {O : List ℕ} {cf key vtx c0 old : ℕ → ℕ}
    {σ : HState} (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hOl : O.length = s)
    (hOs : ∀ i ∈ O, i < s) (hnd : (O.map vtx).Nodup) (hsn : s ≤ n)
    (hvtx : ∀ i < s, (σ.arr (d + 5))[i]?.getD 0 = vtx i)
    (hkey : ∀ i < s, (σ.arr (d + 6))[i]?.getD 0 = key i)
    (hvn : ∀ i < s, vtx i < n) (hks : ∀ i < s, key i < s)
    (hcf : σ.arr (d + 20) = tab s cf) (hO : σ.arr (d + 23) = O)
    (hl5 : s ≤ (σ.arr (d + 5)).length) (hl6 : s ≤ (σ.arr (d + 6)).length)
    (hnW : nn + (O.filter fun i => cf (key i) = 1).length ≤ n) (hw : 2 * n + 2 < 2 ^ w)
    (hs : σ.var (v + 7) = s) (h1 : σ.var (t + 4) = 1) (hnn : σ.var (v + 6) = nn)
    (h3 : σ.arr (d + 3) = tab n old) (h4 : σ.arr (d + 4) = tab n c0)
    (h24 : σ.arr (d + 24) = tab s fun _ => 0) (h25 : σ.arr (d + 25) = tab s fun _ => 0) :
    WP w (splitPass t v d) (fun c τ => c ≤ 14 * s + 5 ∧
      SplitAt v d n s nn O cf key vtx c0 old σ s τ ∧
      Keeps (win v 34 45) (fun B => B = d + 3 ∨ B = d + 4 ∨ B = d + 24 ∨ B = d + 25) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ :=
  (((splitPass_core ht hOl hOs hnd hsn hvtx hkey hvn hks hcf hO hl5 hl6 hnW hw hs h1 hnn h3 h4
    h24 h25).frame').used_frame
    fun B _ => by simp [splitPass, forLoop, splitRound, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, hS⟩, hf⟩, hu⟩ => ⟨hc, hS, hf.keeps (fun x h => by
        simp only [splitPass, forLoop, splitRound, Stmt.Assigns, or_false, false_or] at h
        simp only [win]; omega)
      (fun B h => by
        simp only [splitPass, forLoop, splitRound, Stmt.Writes, false_or, or_false] at h
        omega)
      (by simp [splitPass, forLoop, splitRound, Stmt.Reads])
      (by simp [splitPass, forLoop, splitRound, Stmt.Prints])
      (by simp [splitPass, forLoop, splitRound, Stmt.Moves]), hf.live, hu⟩

end GraphLinear.Dense.PropStep
