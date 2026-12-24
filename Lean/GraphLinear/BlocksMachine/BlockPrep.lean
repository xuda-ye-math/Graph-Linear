import GraphLinear.BlocksMachine.BlockScan

/-!
# The preparation of the scan of a block change

The keys of the pairs (`keyPass_wp`): from a pair form `P` in the capacity arrays `S`, `D` and
the colours in `Q`, the cells `colK q P` of the columns into `e + 4` and the rows `rowK P` into
`e + 5`, in at most `8 N + 3` operations. The static data of the scan (`ctx_mk`): the sorted
points `sortIdx` by colour hold every cell `a` at the positions `en a - s, …, en a - 1`, with `s`
its size and `en a` the count of the colours at most `a`. A frame of a statement follows from
the unchanged variables and arrays, the live arrays and the lengths of the written arrays
(`Fr.of_keeps`).
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

variable {w v e u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)}

theorem prefix_getD {l L : List ℕ} (h : l <+: L) {i : ℕ} (hi : i < l.length) :
    i < L.length ∧ L[i]?.getD 0 = l[i]?.getD 0 := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_left hi]

theorem getD_map_fst {i : ℕ} (hi : i < P.length) : (P.map Prod.fst)[i]?.getD 0 = rowK P i := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, rowK, pr_eq hi]
  rfl

theorem getD_map_snd {i : ℕ} (hi : i < P.length) : (P.map Prod.snd)[i]?.getD 0 = (pr P i).2 := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, pr_eq hi]
  rfl

theorem colAt_getD {C : ℕ} {σ : HState} (h : ColAt q C σ) {y : ℕ} (hy : y < u) :
    y < (σ.arr C).length ∧ (σ.arr C)[y]?.getD 0 = natCol q y := by
  have h' := prefix_getD (i := y) h (by simpa using hy)
  refine ⟨h'.1, ?_⟩
  rw [h'.2, List.getElem?_ofFn]
  simp [natCol, hy]

/-- A statement keeping the variables outside `W` and the arrays outside `B`, the live arrays
and the lengths of the arrays of `B` runs inside the frame `Fr W B`. -/
theorem Fr.of_keeps {W B : ℕ → Prop} {σ τ : HState} (h : Keeps W B σ τ) (hl : τ.live = σ.live)
    (hlen : ∀ A, B A → (τ.arr A).length = (σ.arr A).length) : Fr W B σ τ where
  var := h.var
  arr := h.arr
  len A := by
    by_cases hA : B A
    · exact hlen A hA
    · rw [h.arr A hA]
  live := hl
  inp := h.inp
  out := h.out
  tape := h.tape
  head := h.head

theorem Keeps.of_fr {W B : ℕ → Prop} {σ τ : HState} (h : Fr W B σ τ) : Keeps W B σ τ :=
  ⟨h.var, h.arr, h.inp, h.out, h.tape, h.head⟩

/-- **The keys of the pairs**: `KQ[i] := Q[D[i]]` (the cell of the column) into `e + 4` and
`KS[i] := S[i]` (the row) into `e + 5`, for `i < N`. -/
theorem keyPass_core {M : Mat u} {S D Q : ℕ} {ρ : HState} (hP : PairsOf M P)
    (hone : ρ.var (v + 40) = 1) (hN : ρ.var (v + 48) = P.length)
    (hS : P.map Prod.fst <+: ρ.arr S) (hD : P.map Prod.snd <+: ρ.arr D) (hQ : ColAt q Q ρ)
    (h4 : (ρ.arr (e + 4)).length = P.length) (h5 : (ρ.arr (e + 5)).length = P.length)
    (hd : ∀ A ∈ [S, D, Q], A ≠ e + 4 ∧ A ≠ e + 5) (hw : P.length + 1 < 2 ^ w) :
    WP w (keyPass v e S D Q) (fun c τ => c ≤ 8 * P.length + 3 ∧
      τ.arr (e + 4) = tab P.length (colK q P) ∧ τ.arr (e + 5) = tab P.length (rowK P)) ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨hS4, hS5⟩, ⟨hD4, hD5⟩, ⟨hQ4, hQ5⟩⟩ := hd
  set g4 : ℕ → ℕ := fun i => (ρ.arr (e + 4))[i]?.getD 0
  set g5 : ℕ → ℕ := fun i => (ρ.arr (e + 5))[i]?.getD 0
  refine forLoop_wp_const P.length (fun k τ =>
      τ.arr (e + 4) = tab P.length (fun i => if i < k then colK q P i else g4 i) ∧
      τ.arr (e + 5) = tab P.length (fun i => if i < k then rowK P i else g5 i) ∧
      τ.arr S = ρ.arr S ∧ τ.arr D = ρ.arr D ∧ τ.arr Q = ρ.arr Q) 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns])
    hN hone hw (fun k τ x h => by simpa using h) (fun k τ x h => by simpa using h) ?_ ?_ ?_
  · refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [eq_tab h4]; exact tab_congr fun i _ => by simp [g4]
    · rw [eq_tab h5]; exact tab_congr fun i _ => by simp [g5]
  · rintro k τ hk ⟨t4, t5, tS, tD, tQ⟩ hi _ _
    have hkD := prefix_getD hD (i := k) (by simpa using hk)
    have hkS := prefix_getD hS (i := k) (by simpa using hk)
    have hy : (pr P k).2 < u := (hP.lt (pr_mem hk)).2
    have hQy := colAt_getD hQ hy
    rw [getD_map_snd hk] at hkD
    rw [getD_map_fst hk] at hkS
    wp_simp [hi, tD, tQ, tS, t4, t5, hkD.2, hQy.2, hkS.2, length_tab, set_tab, hS4, hS5, hD4,
      hD5, hQ4, hQ5, Ne.symm hS4, Ne.symm hS5, Ne.symm hD4, Ne.symm hD5, Ne.symm hQ4,
      Ne.symm hQ5]
    refine ⟨hkD.1, hQy.1, hk, hkS.1, hk, by omega, ?_, ?_⟩
    · refine tab_congr fun i _ => ?_
      rw [Function.update_apply]
      by_cases h : i = k
      · subst h; simp [colK]
      · simp only [h, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · refine tab_congr fun i _ => ?_
      rw [Function.update_apply]
      by_cases h : i = k
      · subst h; simp
      · simp only [h, ↓reduceIte]
        split_ifs <;> first | rfl | omega
  · rintro c τ hc ⟨t4, t5, -, -, -⟩ _ _ _ _
    refine ⟨by omega, ?_, ?_⟩
    · rw [t4]; exact tab_congr fun i hi => by simp [hi]
    · rw [t5]; exact tab_congr fun i hi => by simp [hi]

theorem keyPass_wp {M : Mat u} {S D Q : ℕ} {ρ : HState} (hP : PairsOf M P)
    (hone : ρ.var (v + 40) = 1) (hN : ρ.var (v + 48) = P.length)
    (hS : P.map Prod.fst <+: ρ.arr S) (hD : P.map Prod.snd <+: ρ.arr D) (hQ : ColAt q Q ρ)
    (h4 : (ρ.arr (e + 4)).length = P.length) (h5 : (ρ.arr (e + 5)).length = P.length)
    (hd : ∀ A ∈ [S, D, Q], A ≠ e + 4 ∧ A ≠ e + 5) (hw : P.length + 1 < 2 ^ w) :
    WP w (keyPass v e S D Q) (fun c τ => c ≤ 8 * P.length + 3 ∧
      τ.arr (e + 4) = tab P.length (colK q P) ∧ τ.arr (e + 5) = tab P.length (rowK P) ∧
      Keeps (win v 42 46) (fun A => A = e + 4 ∨ A = e + 5) ρ τ ∧ τ.live = ρ.live ∧
      τ.used = ρ.used) ρ :=
  (((keyPass_core hP hone hN hS hD hQ h4 h5 hd hw).frame').used_frame
    fun B _ => by simp [keyPass, forLoop, Stmt.Pushes]).mono
    fun _ _ ⟨⟨⟨hc, h4', h5'⟩, hf⟩, hu⟩ => ⟨hc, h4', h5', hf.keeps (fun x h => by
        simp only [keyPass, forLoop, Stmt.Assigns, or_false, false_or] at h
        simp only [win]; omega)
      (fun B h => by simpa [keyPass, forLoop, Stmt.Writes] using h)
      (by simp [keyPass, forLoop, Stmt.Reads]) (by simp [keyPass, forLoop, Stmt.Prints])
      (by simp [keyPass, forLoop, Stmt.Moves]), hf.live, hu⟩

/-- **The static data of the scan** from the arrays left by the sorting routines. -/
theorem ctx_mk {D : ℕ} {M : Mat u} (hq : ∀ x, q x < u) (hP : PairsOf M P) {key : ℕ → ℕ}
    (hk : ∀ i < u, key i = natCol q i) {ρ : HState} (h1 : ρ.var (v + 40) = 1)
    (hN : ρ.var (v + 48) = P.length)
    (ho : ρ.arr (e + 10) = sortIdx (fun i => rowK P i * u + colK q P i) (u * u) P.length)
    (hks : ρ.arr (e + 5) = tab P.length (rowK P)) (hkq : ρ.arr (e + 4) = tab P.length (colK q P))
    (hcs : ρ.arr e = tab u (Incidence.deg (keyed key (List.range u))))
    (hen : ρ.arr (e + 2) = tab u fun c => Incidence.off (keyed key (List.range u)) (c + 1))
    (hcl : ρ.arr (e + 3) = sortIdx key u u) (hD : P.map Prod.snd <+: ρ.arr D) :
    Ctx v e D q P (sortIdx (ckey q P) (u * u) P.length) (sortIdx key u u)
      (fun c => Incidence.off (keyed key (List.range u)) (c + 1)) ρ := by
  have hck : ∀ i < P.length, ckey q P i < u * u := fun i hi => ckey_lt hq hP hi
  have hperm := sortIdx_perm hck
  refine ⟨h1, hN, ho, hks, hkq, ?_, hen, hcl, fun a ha => ?_, fun i hi => ?_,
    length_sortIdx hck, fun i => by rw [hperm.mem_iff, List.mem_range], nodup_sortIdx hck,
    mono_of_pairwise pairwise_sortIdx⟩
  · rw [hcs]
    exact tab_congr fun a _ => deg_keyed_eq hk a
  · have hdeg : Incidence.deg (keyed key (List.range u)) a = (cellL q a).length :=
      deg_keyed_eq hk a
    have hoff := Incidence.off_succ (keyed key (List.range u)) a
    have hblk := csort_block (key := key) (K := u) (List.range u) ha
    have hcell : (List.range u).filter (fun x => key x = a) = cellL q a := by
      rw [cellL]
      exact List.filter_congr fun z hz => by rw [hk z (List.mem_range.1 hz)]
    rw [hcell] at hblk
    have hlen := congrArg List.length hblk
    rw [List.length_take, List.length_drop] at hlen
    refine ⟨by omega, fun i hi => ⟨?_, ?_⟩⟩
    · show Incidence.off (keyed key (List.range u)) (a + 1) - (cellL q a).length + i <
        (csort key u (List.range u)).length
      omega
    · show (csort key u (List.range u))[Incidence.off (keyed key (List.range u)) (a + 1) -
        (cellL q a).length + i]?.getD 0 = (cellL q a)[i]?.getD 0
      rw [show Incidence.off (keyed key (List.range u)) (a + 1) - (cellL q a).length + i =
          Incidence.off (keyed key (List.range u)) a + i by omega, ← hblk, List.getElem?_take,
        ite_eq_left (by omega), List.getElem?_drop]
  · have h := prefix_getD hD (i := i) (by simpa using hi)
    rw [getD_map_snd hi] at h
    exact h

end GraphLinear.BlocksMachine.BlockRun
