import GraphLinear.KernelMachine.Local
import GraphLinear.KernelMachine.SmallEmit
import GraphLinear.KernelMachine.SmallEvents
import GraphLinear.Routines.ListRank

/-!
# The small relation on the machine: the vertex colours

The second half of the stage `small`, run on the sorted events: the pass over the sorted events
(`emitLoop_wp`) writes the lists of the ambiguous vertices one after the other into a scratch
array and their offsets into another, and the shortlex ranks of these lists (`listRankBody_wp`)
are the vertex colours of the small relation, written into the array `1027` (`rankPart_wp`).
-/

namespace GraphLinear.KernelMachine.Small

open Finset Machine Structured Decomp HEGraph Kernel Routines SmallList Scatter

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {R : ℕ → List ℕ} {ℓ : ℕ}

/-- The emissions of the pass are those of the events. -/
theorem emitted_eq (l : List ℕ) :
    emitted (numAmbiguous G ℓ) (k1 G R ℓ) (k2 G R ℓ) (qn G ℓ) (ch G ℓ) (cr G) (hd G R) (np G ℓ)
      (rr G R) l = (runHeads (kk G R ℓ) l (numAmbiguous G ℓ + 1, 0)).flatMap (emitE G R ℓ) :=
  rfl

theorem lt_of_mem_sorted {e : ℕ} (he : e ∈ sorted G R ℓ) :
    e < numAmbiguous G ℓ + (arcs G R).length := by
  rw [sorted_eq] at he
  obtain ⟨ab, -, he⟩ := List.mem_flatMap.1 he
  simp only [grp, List.mem_filter, List.mem_range] at he
  exact he.1

theorem offs_qls_top : offs (qls G ℓ) (numAmbiguous G ℓ) = (qls G ℓ).flatten.length := by
  rw [offs_qls le_rfl, qls]

/-- The emissions before an ambiguous vertex in the sorted events: the lists of the vertices
before it. -/
theorem emitted_take (hR : Peel.IsRowsOf G R) {p : ℕ} (hp : p < (sorted G R ℓ).length)
    (hx : (sorted G R ℓ)[p] < numAmbiguous G ℓ) :
    ((runHeads (kk G R ℓ) ((sorted G R ℓ).take p) (numAmbiguous G ℓ + 1, 0)).flatMap
      (emitE G R ℓ)).length = offs (qls G ℓ) (sorted G R ℓ)[p] := by
  set x := (sorted G R ℓ)[p] with hxd
  obtain ⟨T, hT⟩ := sorted_split (R := R) hx
  set X := (pairs x ((namedList G ℓ).length + 1)).flatMap (grp G R ℓ) with hX
  have key : ∀ L : List ℕ, L = X ++ x :: T → ∀ hp : p < L.length, L[p] = x → L.take p = X := by
    rintro L rfl hp hx
    exact take_eq_of_getElem (hT ▸ nodup_sorted) hp hx
  rw [key _ hT hp rfl, emit_prefix hR hx.le, offs_qls hx.le]

/-- The program of the vertex colours: the pass over the sorted events `1107` with the keys
`1101`, `1102` into the offsets `1108` and the entries `1109`, then the list ranks into
`1027`. -/
def rankPart (t a : ℕ) : Stmt :=
  .seq (.alu .add (t + 2503) (t + 2592) (t + 2591)) <|
  .seq (.alu .add (t + 2511) (t + 2593) (t + 2591)) <|
  .seq (.const (t + 2512) 0) <| .seq (.const (t + 2513) 0) <| .seq (.const (t + 2518) 0) <|
  .seq (.const (t + 2519) 2) <|
  .scope (a + 1108) (t + 2593) <| .scope (a + 1109) (t + 2591) <|
  .seq (forLoop (t + 2500) (t + 2503) (t + 2501) (t + 2502)
    (emitBody (t + 2500) (a + 1107) (a + 1101) (a + 1102) (a + 1020) (a + 1016) (a + 1022)
      (a + 1006) (a + 1018) (a + 1026) (a + 1109) (a + 1108))) <|
  .seq (.store (a + 1108) (t + 1800) (t + 2518)) <|
  .seq (.alu .add (t + 2595) t (t + 1000)) <| .seq (.alu .add (t + 2595) (t + 2595) (t + 4)) <|
  listRankBody (t + 2560) (t + 1800) (t + 2518) (t + 2595) (a + 1108) (a + 1109) (a + 1120)
    (a + 1027)

/-- **The vertex colours of the small relation**, in at most `700 n + 520 A + 400` operations for
`A` kernel arcs. -/
theorem rankPart_wp (hR : Peel.IsRowsOf G R) {t a w : ℕ} {σ : HState}
    (v1 : σ.var (t + 2502) = 1) (vu : σ.var (t + 2504) = numAmbiguous G ℓ)
    (v0 : σ.var (t + 2591) = 0)
    (vN : σ.var (t + 2592) = numAmbiguous G ℓ + (arcs G R).length)
    (vU : σ.var (t + 2593) = numAmbiguous G ℓ + 1) (vn : σ.var t = n) (v4 : σ.var (t + 4) = 1)
    (vA : σ.var (t + 1000) = (arcs G R).length) (vq : σ.var (t + 1800) = numAmbiguous G ℓ)
    (hS : σ.arr (a + 1107) = sorted G R ℓ)
    (hK1 : σ.arr (a + 1101) = tab (numAmbiguous G ℓ + (arcs G R).length) (k1 G R ℓ))
    (hK2 : σ.arr (a + 1102) = tab (numAmbiguous G ℓ + (arcs G R).length) (k2 G R ℓ))
    (hQ : σ.arr (a + 1020) = tab (numAmbiguous G ℓ) (qn G ℓ))
    (hCH : σ.arr (a + 1016) = tab n (ch G ℓ)) (hCR : σ.arr (a + 1022) = tab n (cr G))
    (hHD : σ.arr (a + 1006) = tab (arcs G R).length (hd G R))
    (hNP : σ.arr (a + 1018) = tab n (np G ℓ))
    (hRR : σ.arr (a + 1026) = tab (arcs G R).length (rr G R))
    (hRES : (σ.arr (a + 1027)).length = numAmbiguous G ℓ)
    (hdead : ∀ B, a + 1108 ≤ B → B < a + 1140 → B ∉ σ.live)
    (hcap : σ.used + 100 * (n + (arcs G R).length + 1) < 2 ^ w)
    (hw : 8 * (n + (arcs G R).length + 1) < 2 ^ w) :
    WP w (rankPart t a) (fun c τ => c ≤ 700 * n + 520 * (arcs G R).length + 400 ∧
      τ.arr (a + 1027) = List.ofFn (qInst G ℓ).vc ∧
      Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
        (fun B => B = a + 1027 ∨ a + 1108 ≤ B ∧ B < a + 1140) σ τ ∧ τ.live = σ.live) σ := by
  have hun : numAmbiguous G ℓ ≤ n := numAmbiguous_le G ℓ
  have hL := length_flatten_qls_le (G := G) (ℓ := ℓ) hR
  have hSl := length_sorted (G := G) (R := R) (ℓ := ℓ)
  have d8 := hdead (a + 1108) le_rfl (by omega)
  have d9 := hdead (a + 1109) (by omega) (by omega)
  have hnn : (namedList G ℓ).length ≤ n := by
    rw [← card_named]
    exact (card_le_univ _).trans card_kVert_le_n
  unfold rankPart
  wp_simp [vN, v0, vU, d8]
  rw [HState.used_alloc]
  swap
  · simp [d8]
  refine ⟨by omega, by omega, by omega, by omega, d9, by simp; omega, ?_⟩
  refine (emitLoop_wp (w := w) (b := t + 2500) (OUT := a + 1107) (K1 := a + 1101)
    (K2 := a + 1102) (Q := a + 1020) (CH := a + 1016) (CR := a + 1022) (HD := a + 1006)
    (NP := a + 1018) (RR := a + 1026) (E := a + 1109) (OFF := a + 1108)
    (U := numAmbiguous G ℓ) (N := (arcs G R).length) (n := n) (S := sorted G R ℓ)
    (k1 := k1 G R ℓ) (k2 := k2 G R ℓ) (qf := qn G ℓ) (chf := ch G ℓ) (crf := cr G)
    (hdf := hd G R) (npf := np G ℓ) (rrf := rr G R) (o := offs (qls G ℓ))
    (by simp) (by simp) (by simp) (by simp [d9]) (by simp [v1]) (by simp [hSl]) (by simp [vu])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [hS]) (by simp [hK1])
    (by simp [hK2]) (by simp [hQ]) (by simp [hCH]) (by simp [hCR]) (by simp [hHD])
    (by simp [hNP]) (by simp [hRR]) (by simp) (by simp [replicate_eq_tab])
    (fun e he => lt_of_mem_sorted he) (fun e he => Nat.lt_succ_iff.1 (k_lt he).1)
    (fun e he => by have := (k_lt he).2; omega) (fun e he => (k_vertex he).1)
    (fun e he => by rw [qn_eq he]; exact Fin.is_lt _)
    (fun j hj => by rw [hd_eq hj]; exact Fin.is_lt _)
    (fun p hp hx _ => by rw [emitted_eq]; exact emitted_take hR hp hx)
    (by simp [HState.used_alloc, d8, d9]; omega) (by omega) (by omega)).mono
    fun c ρ ⟨hc, hE, hL18, hOFF, hK, hl, hus⟩ => ?_
  have kv : ∀ x, ¬ W20 (t + 2500) x → ρ.var x = σ.var x := fun x hx => by
    rw [hK.var x hx]
    simp only [W20] at hx
    simp only [HState.alloc_var, HState.setVar_apply]
    split_ifs <;> omega
  have ka : ∀ B, B ≠ a + 1109 → B ≠ a + 1108 → ρ.arr B = σ.arr B := fun B h9 h8 => by
    rw [hK.arr B (by tauto)]
    simp [h9, h8]
  have hq' : ρ.var (t + 1800) = numAmbiguous G ℓ := (kv _ (by simp only [W20]; omega)).trans vq
  have hn' : ρ.var t = n := (kv _ (by simp only [W20]; omega)).trans vn
  have hA' : ρ.var (t + 1000) = (arcs G R).length := (kv _ (by simp only [W20]; omega)).trans vA
  have h4' : ρ.var (t + 4) = 1 := (kv _ (by simp only [W20]; omega)).trans v4
  have hEq : emitted (numAmbiguous G ℓ) (k1 G R ℓ) (k2 G R ℓ) (qn G ℓ) (ch G ℓ) (cr G) (hd G R)
      (np G ℓ) (rr G R) (sorted G R ℓ) = (qls G ℓ).flatten := by
    rw [emitted_eq]
    exact emit_all hR
  rw [hEq] at hE hL18 hus
  have hL18' : ρ.var (t + 2518) = (qls G ℓ).flatten.length := by simpa [Nat.add_assoc] using hL18
  have hlive : ρ.live = (a + 1109) :: (a + 1108) :: σ.live := by simp [hl]
  rw [hq', hOFF, length_tab, hn', hA', h4', hL18']
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hM : ∀ l ∈ qls G ℓ, ∀ x ∈ l, x < n + (arcs G R).length + 1 := by
    intro l hl x hx
    simp only [qls, List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    simp only [qL, hi, ↓reduceDIte] at hx
    exact qList_lt hR _ x hx
  refine (listRankBody_wp (t := t + 2560) (nv := t + 1800) (lv := t + 2518) (mv := t + 2595)
    (OFF := a + 1108) (E := a + 1109) (a := a + 1120) (RES := a + 1027)
    (M := n + (arcs G R).length + 1) (ls := qls G ℓ) hM (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun B h1 h2 => by
      simp only [HState.setVar_live, HState.setArr_live, hlive, List.mem_cons, not_or]
      exact ⟨by omega, by omega, hdead B (by omega) (by omega)⟩)
    ?_ (by simp [hq', length_qls]) (by simp [hL18']) (by simp)
    ?_ (by simp [hE]) (by simp [ka, hRES, length_qls])).mono
    fun c' τ ⟨hc', hres, hK', hl', hu'⟩ => ?_
  · simp [HState.used_setArr, hOFF, hus, HState.used_alloc, d8, d9, length_qls]
    have := hL
    simp only [List.length_flatten] at this
    omega
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, length_qls, set_tab]
    refine tab_congr fun x hx => ?_
    by_cases hxu : x = numAmbiguous G ℓ
    · subst hxu
      simp [offs_qls_top]
    · rw [Function.update_of_ne hxu]
      have hxu' : x < numAmbiguous G ℓ := by omega
      have hm : x ∈ runHeads (fun e => (k1 G R ℓ e, k2 G R ℓ e)) (sorted G R ℓ)
          (numAmbiguous G ℓ + 1, 0) := mem_runHeads_sorted hxu'
      simp [hxu', hm]
  · have hres' : τ.arr (a + 1027) = List.ofFn (qInst G ℓ).vc := by
      rw [hres, length_qls, tab_lsRank]
    have Kρ : Keeps (fun x => t + 2500 ≤ x ∧ x < t + 2600)
        (fun B => B = a + 1027 ∨ a + 1108 ≤ B ∧ B < a + 1140) σ ρ :=
      ⟨fun x hx => kv x (by simp only [W20]; omega),
        fun B hB => ka B (by omega) (by omega), hK.inp.trans (by simp),
        hK.out.trans (by simp), hK.tape.trans (by simp), hK.head.trans (by simp)⟩
    have Kτ := (((Kρ.setArr (Or.inr ⟨le_rfl, by omega⟩) _).setVar ⟨by omega, by omega⟩ _).setVar
      ⟨by omega, by omega⟩ _).trans (hK'.mono (fun x h => by omega) (fun B h => by omega))
    rw [hSl] at hc
    rw [length_qls] at hc'
    refine ⟨by omega, by simp [hres'], (Kτ.free (Or.inr ⟨by omega, by omega⟩)).free
      (Or.inr ⟨le_rfl, by omega⟩), by simp [hl', hlive]⟩
end GraphLinear.KernelMachine.Small
