import GraphLinear.PhasesMachine.CompBfs

/-!
# The components of the cut matrix on the word RAM: a new component

The components of `E` ignoring loops are the components of the remaining vertices of the input
of the residual completion with no names (`noNames`), so the functional layer of the search of
the dense completion (`Dense.Comp.Found`) applies with the graph `offDiag E`. For a symmetric
`E` the neighbours of `y` in `offDiag E` are the entries of the row of `y` other than `y`
(`adj_noNames`). `comp_of_search`: when the search started at an unreached point `x` ends, the
points appended after the earlier components form the component of `x`.

`newComp_wp`: the routine `newComp` adds the component of `x` to the components found so far,
with its offset in `COFF` and its index in `CID` for each of its points (`cidOf`), in at most
`9` operations plus the growth of the gain `12 |F| + 11 ∑_{y ∈ F} |row y|` of the reached
points `F`.
-/

namespace GraphLinear.PhasesMachine.CompSearch

open Finset Blocks Structured Routines BlocksMachine Dense.Comp
open scoped Classical

variable {u : ℕ} {E : Mat u}

/-! ### The functional layer -/

/-- The input of the residual completion with no names: every point remains. -/
def noNames (u : ℕ) : Residual.Input u := ⟨[], fun _ => 0⟩

theorem mem_rest_noNames (x : Fin u) : x ∈ Residual.rest (noNames u) := by
  simp [Residual.rest, noNames]

/-- The neighbours of `a` among the remaining points are the points `b ≠ a` of its row. -/
theorem adj_noNames (hE : IsSymmOn E univ) (a b : Fin u) :
    (Residual.restGraph (offDiag E) (noNames u)).Adj a b ↔ a ≠ b ∧ E a b = true := by
  rw [Residual.restGraph_adj, Blocks.offDiag, SimpleGraph.fromRel_adj]
  have e : E b a = E a b := hE b (mem_univ _) a (mem_univ _)
  simp only [noNames, List.not_mem_nil, not_false_eq_true, and_true, e, or_self]

/-- The components of the remaining points are the components of `offDiag E`. -/
theorem components_noNames :
    Residual.components (offDiag E) (noNames u) = Components.comps (offDiag E) univ := by
  rw [Components.components_eq_comps]
  congr 1
  ext x
  simp [mem_rest_noNames]

/-- The points reachable from `s`, as numbers. -/
def ReachU (E : Mat u) (s : Fin u) (z : ℕ) : Prop :=
  ∃ hz : z < u, (Residual.restGraph (offDiag E) (noNames u)).Reachable s ⟨z, hz⟩

/-- Reachability passes to the entries of the rows. -/
theorem reachU_step (hE : IsSymmOn E univ) {s : Fin u} (y : ℕ) (hy : ReachU E s y) (z : ℕ)
    (hz : z ∈ rowN E y) : ReachU E s z := by
  obtain ⟨hy', hr⟩ := hy
  have hz' : z < u := lt_of_mem_rowN hz
  rw [rowN_of_lt E hy'] at hz
  obtain ⟨_, hE'⟩ := mem_rowL.1 hz
  by_cases e : y = z
  · subst e
    exact ⟨hy', hr⟩
  · refine ⟨hz', hr.trans (SimpleGraph.Adj.reachable ((adj_noNames hE _ _).2 ⟨?_, hE'⟩))⟩
    intro h
    exact e (congrArg Fin.val h)

/-- **The component found by the search.** -/
theorem comp_of_search (hE : IsSymmOn E univ) {x : ℕ} {Ts : List (List (Fin u))}
    (hF : Found (offDiag E) (noNames u) x Ts) (hx : x < u)
    (hsF : (⟨x, hx⟩ : Fin u) ∉ Ts.flatten)
    {Q : List ℕ} (hpre : Ts.flatten.map Fin.val ++ [x] <+: Q) (hnd : Q.Nodup)
    (hlt : ∀ z ∈ Q, z < u)
    (hP : ∀ z ∈ Q.drop (Ts.flatten.map Fin.val).length, ReachU E ⟨x, hx⟩ z)
    (hcl : ∀ k, (Ts.flatten.map Fin.val).length ≤ k → (hk : k < Q.length) →
      ∀ z ∈ rowN E Q[k], z ∈ Q) :
    (Ts ++ [toFin u (Q.drop (Ts.flatten.map Fin.val).length)]).flatten.map Fin.val = Q ∧
      Found (offDiag E) (noNames u) (x + 1)
        (Ts ++ [toFin u (Q.drop (Ts.flatten.map Fin.val).length)]) := by
  set F := Ts.flatten.map Fin.val with hFdef
  set cur := toFin u (Q.drop F.length) with hcur
  have hFQ : F <+: Q := (List.prefix_append F [x]).trans hpre
  have hQeq : Q = F ++ Q.drop F.length := by
    obtain ⟨t, rfl⟩ := hFQ
    simp
  have hdlt : ∀ z ∈ Q.drop F.length, z < u := fun z hz => hlt z (List.mem_of_mem_drop hz)
  have hcurv : cur.map Fin.val = Q.drop F.length := map_val_toFin hdlt
  have hflat : (Ts ++ [cur]).flatten.map Fin.val = Q := by
    rw [List.flatten_append, List.flatten_singleton, List.map_append, hcurv, ← hFdef, ← hQeq]
  refine ⟨hflat, hF.add hx (mem_rest_noNames _) ?_ ?_⟩
  · have e : Ts.flatten ++ cur = (Ts ++ [cur]).flatten := by simp
    rw [e]
    exact List.Nodup.of_map Fin.val (by rw [hflat]; exact hnd)
  · have hpos : ∀ z ∈ Q.drop F.length, ∃ k, F.length ≤ k ∧ ∃ hk : k < Q.length, Q[k] = z := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      exact ⟨F.length + i, by omega, by simp at hi; omega, by simp⟩
    have hxd : x ∈ Q.drop F.length := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.drop_append_of_le_length (by simp)]
      simp
    refine eq_compOf_of_closed (mem_toFin.2 hxd) (fun y hy => ?_) (fun y hy z hyz => ?_)
    · obtain ⟨_, hr⟩ := hP y.val (mem_toFin.1 hy)
      exact hr
    · have hyr : (Residual.restGraph (offDiag E) (noNames u)).Reachable ⟨x, hx⟩ y := by
        obtain ⟨_, hr⟩ := hP y.val (mem_toFin.1 hy)
        exact hr
      obtain ⟨-, hyz'⟩ := (adj_noNames hE y z).1 hyz
      have hzr : z.val ∈ rowN E y.val := by
        rw [rowN_of_lt E y.2]
        exact mem_rowL.2 ⟨z.2, hyz'⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := hpos y.val (mem_toFin.1 hy)
      have hzQ : z.val ∈ Q := hcl k hk1 hk2 z.val (by rw [hk3]; exact hzr)
      have hzF : z.val ∉ F := by
        intro hzF
        obtain ⟨z', hz', e⟩ := List.mem_map.1 hzF
        obtain rfl : z' = z := Fin.ext e
        exact hsF (hF.closed hz' (hyr.trans hyz.reachable).symm)
      rw [hQeq, List.mem_append] at hzQ
      exact mem_toFin.2 (hzQ.resolve_left hzF)

/-- The index of the component of `z` in the list `Ts` of components. -/
def cidOf (Ts : List (List (Fin u))) (z : ℕ) : ℕ :=
  Ts.findIdx fun T => decide (z ∈ T.map Fin.val)

/-- Growing the components keeps the indices of the points found earlier. -/
theorem cidOf_append_of_mem {Ts : List (List (Fin u))} (cur : List (Fin u)) {z : ℕ}
    (hz : z ∈ Ts.flatten.map Fin.val) : cidOf (Ts ++ [cur]) z = cidOf Ts z := by
  have hex : ∃ T ∈ Ts, decide (z ∈ T.map Fin.val) = true := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨T, hT, hyT⟩ := List.mem_flatten.1 hy
    exact ⟨T, hT, by simpa using ⟨y, hyT, rfl⟩⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  rw [cidOf, cidOf, List.findIdx_append]
  split_ifs with h
  · rfl
  · exact absurd hlt h

/-- The points of the new component get its index. -/
theorem cidOf_append_of_not_mem {Ts : List (List (Fin u))} {cur : List (Fin u)} {z : ℕ}
    (hz : z ∉ Ts.flatten.map Fin.val) (hzc : z ∈ cur.map Fin.val) :
    cidOf (Ts ++ [cur]) z = Ts.length := by
  have hno : ∀ T ∈ Ts, decide (z ∈ T.map Fin.val) = false := by
    intro T hT
    simp only [decide_eq_false_iff_not]
    intro hzT
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hzT
    exact hz (List.mem_map.2 ⟨y, List.mem_flatten.2 ⟨T, hT, hy⟩, rfl⟩)
  have hd : decide (z ∈ cur.map Fin.val) = true := decide_eq_true hzc
  rw [cidOf, List.findIdx_append, List.findIdx_eq_length_of_false hno, List.findIdx_singleton,
    hd]
  simp

/-- The queue with other component indices that agree on its points. -/
theorem QAt.cid_congr {v d : ℕ} {Q : List ℕ} {cid cid' : ℕ → ℕ} {ρ : HState}
    (h : QAt v d u Q cid ρ) (he : ∀ z ∈ Q, cid z = cid' z) : QAt v d u Q cid' ρ :=
  ⟨h.tl, h.cl, h.marks, fun z hz => by rw [h.cid z hz, he z hz], h.nodup, h.lt⟩

/-- The gain of the reached points `F`: `12 |F| + 11 ∑_{y ∈ F} |row y|`. -/
def gainN (E : Mat u) (F : List ℕ) : ℕ :=
  12 * F.length + 11 * (F.map fun y => (rowN E y).length).sum

/-! ### A new component on the machine -/

/-- The variables of a new component. -/
def WN (v : ℕ) (x : ℕ) : Prop := x = v + 214 ∨ WS v x

/-- The arrays of a new component. -/
def BN (d : ℕ) (B : ℕ) : Prop := B = d + 109 ∨ BS d B

/-- **A new component**, opened by the unreached point `x` (in `v + 1203`). -/
theorem newComp_wp {w v d : ℕ} (hE : IsSymmOn E univ) {x : ℕ} {Ts : List (List (Fin u))}
    {ρ : HState} (hC : Ctx w v d u E ρ) (hF : Found (offDiag E) (noNames u) x Ts)
    (hx : x < u) (hsF : (⟨x, hx⟩ : Fin u) ∉ Ts.flatten)
    (hq : QAt v d u (Ts.flatten.map Fin.val) (cidOf Ts) ρ)
    (h03 : ρ.var (v + 1203) = x) (h14 : ρ.var (v + 214) = Ts.length)
    (hco : (ρ.arr (d + 109)).take Ts.length = tab Ts.length (offs (Ts.map (List.map Fin.val)))) :
    WP w (newComp v d) (fun c ρ' => ∃ cur : List (Fin u),
      Found (offDiag E) (noNames u) (x + 1) (Ts ++ [cur]) ∧
      QAt v d u ((Ts ++ [cur]).flatten.map Fin.val) (cidOf (Ts ++ [cur])) ρ' ∧
      ρ'.var (v + 214) = Ts.length + 1 ∧
      (ρ'.arr (d + 109)).take (Ts.length + 1) =
        tab (Ts.length + 1) (offs ((Ts ++ [cur]).map (List.map Fin.val))) ∧
      c + gainN E (Ts.flatten.map Fin.val) ≤ 9 + gainN E ((Ts ++ [cur]).flatten.map Fin.val) ∧
      Fr (WN v) (BN d) ρ ρ') ρ := by
  set F := Ts.flatten.map Fin.val with hFdef
  have hxF : x ∉ F := fun h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    obtain rfl : y = ⟨x, hx⟩ := Fin.ext e
    exact hsF hy
  have hQ₀nd : (F ++ [x]).Nodup := List.nodup_append.2 ⟨hq.nodup, List.nodup_singleton x,
    fun a ha b hb e => by rw [List.mem_singleton] at hb; subst hb; subst e; exact hxF ha⟩
  have hFn : F.length < u := by
    have := length_le_of_nodup hQ₀nd fun z hz => by
      rcases List.mem_append.1 hz with h | h
      · exact hq.lt z h
      · rw [List.mem_singleton.1 h]; exact hx
    simp at this; omega
  have hTsF : Ts.length ≤ F.length := by
    rw [hFdef, List.length_map]; exact length_le_length_flatten fun T hT => hF.ne_nil hT
  obtain ⟨m1, -⟩ := hq.mark hx
  have hw := hC.word
  have hcl := hC.lcl
  have hci := hC.lcid
  have hco' := hC.lcoff
  set cid : ℕ → ℕ := fun z => if z ∈ F then cidOf Ts z else Ts.length with hcid
  have hq0 : QAt v d u F cid ρ := hq.cid_congr fun z hz => by simp [hcid, hz]
  rw [newComp]
  wp_simp [h14, hq.tl, h03, hC.one, Nat.mul_one]
  refine ⟨by omega, m1, by omega, by omega, by omega, by omega, by split_ifs <;> omega, ?_⟩
  set ρ₁ := (((((((ρ.setArr (d + 109) ((ρ.arr (d + 109)).set Ts.length F.length)).setArr
    (d + 300) ((ρ.arr (d + 300)).set x 1)).setArr (d + 110)
    ((ρ.arr (d + 110)).set F.length x)).setArr (d + 108)
    ((ρ.arr (d + 108)).set x Ts.length)).setVar (v + 1202) F.length).setVar (v + 1201)
    (F.length + 1)).setVar (v + 1215) (if F.length < F.length + 1 then 1 else 0)) with hρ₁
  have f1 : Fr (WN v) (BN d) ρ ρ₁ := by rw [hρ₁]; fr_close [WN, WS, BN, BS]
  have hC1 := hC.of_fr f1 (by simp [WN, WS]) (by simp [WN, WS]) (by simp [BN, BS])
    (by simp [BN, BS])
  have hq1 : QAt v d u (F ++ [x]) cid ρ₁ :=
    hq0.append hx hxF hcl hci (by simp [hρ₁]) (by simp [hρ₁]) (by simp [hρ₁])
      (by simp [hρ₁, hcid, hxF])
  refine (loop_wp (f := F.length) (Q₀ := F ++ [x]) (P := ReachU E ⟨x, hx⟩) hC1 hq1 (by simp)
    (by simp [hρ₁]) (by simp [hρ₁]) (fun z hz => ?_) ?_ (reachU_step hE)).mono
    fun c ρ' ⟨Q, hI, hc⟩ => ?_
  · have hzF : z ∉ F := fun h => hz (List.mem_append_left _ h)
    simp [hρ₁, hcid, hzF, h14]
  · intro z hz
    rw [List.drop_left] at hz
    rw [List.mem_singleton.1 hz]
    exact ⟨hx, .refl _⟩
  obtain ⟨hflat, hF'⟩ := comp_of_search hE hF hx hsF hI.pre hI.queue.nodup hI.queue.lt hI.prop
    (fun k hk₁ hk₂ => hI.closed k hk₁ hk₂ hk₂)
  rw [← hFdef] at hflat hF'
  set cur := toFin u (Q.drop F.length) with hcur
  have hQ : Q = F ++ Q.drop F.length := by
    obtain ⟨t, ht⟩ := hI.pre
    rw [← ht, List.append_assoc, List.drop_left]
  have e14 : ρ'.var (v + 214) = Ts.length := by
    rw [hI.fr.var _ (by simp [WS])]; simp [hρ₁, h14]
  have e04 : ρ'.var (v + 204) = 1 := hC1.of_fr hI.fr (by simp [WS]) (by simp [WS])
    (by simp [BS]) (by simp [BS]) |>.one
  wp_simp [e14, e04]
  refine ⟨by omega, cur, hF', ?_, ?_, ?_, ?_⟩
  · rw [hflat]
    refine (hI.queue.of_eq (by simp) (by simp) (by simp) (by simp)).cid_congr fun z hz => ?_
    by_cases hzF : z ∈ F
    · simp only [hcid, hzF, ite_true]
      exact (cidOf_append_of_mem cur hzF).symm
    · simp only [hcid, hzF, ite_false]
      have hzd : z ∈ Q.drop F.length := by
        rw [hQ, List.mem_append] at hz
        exact hz.resolve_left hzF
      rw [cidOf_append_of_not_mem hzF (by rw [hcur, map_val_toFin fun y hy =>
        hI.queue.lt y (List.mem_of_mem_drop hy)]; exact hzd)]
  · have e1 : (Ts.map (List.map Fin.val)).flatten.length = F.length := by
      rw [hFdef, List.map_flatten]
    have e13 := take_set_offs (A := ρ.arr (d + 109)) (ls := Ts.map (List.map Fin.val))
      (cur.map Fin.val) (by rw [List.length_map]; exact hco) (by rw [List.length_map]; omega)
    rw [List.length_map, e1] at e13
    rw [hI.fr.arr _ (by simp [BS]), hρ₁]
    simpa using e13
  · rw [hflat, gainN, gainN]
    conv_rhs => rw [hQ]
    rw [List.map_append, List.sum_append, List.length_append, List.length_drop]
    omega
  · exact (f1.trans (hI.fr.mono (fun x hx => Or.inr hx) fun B hB => Or.inr hB)).trans
      (Fr.setVar _ (by simp [WN]) _)

end GraphLinear.PhasesMachine.CompSearch
