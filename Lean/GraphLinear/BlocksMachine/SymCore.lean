import GraphLinear.BlocksMachine.SymRun
import GraphLinear.BlocksMachine.SymPass
import GraphLinear.BlocksMachine.SymFill

/-!
# The core of the symmetrization: the pass, the radix sort and the output

`symCore v e S D Q OFF' ADJ' hO` runs, on two zeroed arrays `e`, `e + 1` of `2 N` cells, the
pass writing the pairs of `symPairs c P` (`symPass`), the radix sort of their indices by (row,
column) (`radix2Prog` with the scratch arrays `e + 2, …, e + 6`), and in its continuation the
entries (the columns in the sorted order `e + 6`), the count `hO` and the offsets (from the ends
of the row blocks in `e + 5`). Its result is the rows form of `symBy c U` (`symCore_wp`), by
`sortIdx_map_snd_eq_flatten` and `off_keyed_eq_offs`.
-/

namespace GraphLinear.BlocksMachine

open Finset Blocks Structured Routines

/-- The continuation of the radix sort: the entries, the count `hO := h' · 1`, the constant zero
in `v + 47` and the offsets. -/
def symOut (v e OFF' ADJ' hO : ℕ) : Stmt :=
  .seq (symAdj v (e + 6) (e + 1) ADJ') <| .seq (.alu .mul hO (v + 50) (v + 41)) <|
    .seq (.const (v + 47) 0) (symOffs v (e + 5) OFF')

/-- The pass over the pairs, the radix sort by (row, column) and the output. -/
def symCore (v e S D Q OFF' ADJ' hO : ℕ) : Stmt :=
  .seq (symPass v e (e + 1) S D Q) <|
    radix2Prog (v + 60) (v + 50) v v e (e + 1) (e + 2) (e + 3) (e + 4) (e + 5) (e + 6)
      (symOut v e OFF' ADJ' hO)

namespace SymCore

/-- A frame through the scopes of the radix sort: its scratch arrays are empty before and freed
after it. -/
theorem fr_radix {t IN C₁ OUT₁ C₂ OUT₂ K₁ K₂ N : ℕ} {k₁ k₂ : ℕ → ℕ} {W B : ℕ → Prop}
    {σ τ τ' : HState} (hR : Radix2Sorted t IN C₁ OUT₁ C₂ OUT₂ K₁ K₂ N k₁ k₂ σ τ)
    (hf : Fr W B τ τ') (hW : ∀ x, Scratch t x → W x)
    (hB : ∀ A, A = IN ∨ A = C₁ ∨ A = OUT₁ ∨ A = C₂ ∨ A = OUT₂ → B A)
    (h0 : ∀ A, A = IN ∨ A = C₁ ∨ A = OUT₁ ∨ A = C₂ ∨ A = OUT₂ → σ.arr A = []) :
    Fr W B σ (((((τ'.free C₂).free OUT₂).free C₁).free OUT₁).free IN) where
  var x hx := by
    simp only [HState.free_var]
    rw [hf.var x hx, hR.keeps.var x fun h => hx (hW x h)]
  arr A hA := by
    have h : ¬ (A = IN ∨ A = C₁ ∨ A = OUT₁ ∨ A = C₂ ∨ A = OUT₂) := fun h => hA (hB A h)
    simp only [not_or] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [HState.free_arr, h1, h2, h3, h4, h5, ↓reduceIte]
    rw [hf.arr A hA, hR.keeps.arr A (by simp only [not_or]; exact ⟨h1, h2, h3, h4, h5⟩)]
  len A := by
    by_cases h : A = IN ∨ A = C₁ ∨ A = OUT₁ ∨ A = C₂ ∨ A = OUT₂
    · rw [h0 A h]
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
    · have h' := h
      simp only [not_or] at h'
      obtain ⟨h1, h2, h3, h4, h5⟩ := h'
      simp only [HState.free_arr, h1, h2, h3, h4, h5, ↓reduceIte]
      rw [hf.len A, hR.keeps.arr A h]
  live := by simp [hf.live, hR.live]
  inp := by simp [hf.inp, hR.keeps.inp]
  out := by simp [hf.out, hR.keeps.out]
  tape := by simp [hf.tape, hR.keeps.tape]
  head := by simp [hf.head, hR.keeps.head]

/-- The table of a list of a given length, read cell by cell. -/
theorem tab_succ_cons (n : ℕ) (f : ℕ → ℕ) : tab (n + 1) f = f 0 :: tab n fun x => f (x + 1) := by
  simp [tab, List.range_succ_eq_map]

end SymCore

open SymCore in
/-- **The core of the symmetrization.** On two zeroed arrays `e`, `e + 1` of `2 N` cells, from a
pair list `P` of `U` (`N` pairs in `S`, `D`, the count in `v + 48`) and the colouring `c` in `Q`,
`symCore` writes the rows form of `symBy c U` into `OFF'`, `ADJ'` and its number of ones into
`hO`, in at most `110 N + 20 u + 43` operations, with the peak `6 N + 2 u` of the radix sort. -/
theorem symCore_wp {w v e S D Q OFF' ADJ' hO u : ℕ} {U : Mat u} {c : Fin u → ℕ}
    {P : List (ℕ × ℕ)} {ρ : HState} (hPU : PairsOf U P) (hu : ρ.var v = u)
    (h41 : ρ.var (v + 41) = 1) (h48 : ρ.var (v + 48) = P.length) (h50 : ρ.var (v + 50) = 0)
    (hS : P.map Prod.fst <+: ρ.arr S) (hD : P.map Prod.snd <+: ρ.arr D) (hQ : ColAt c Q ρ)
    (hA : ρ.arr e = List.replicate (2 * P.length) 0)
    (hB : ρ.arr (e + 1) = List.replicate (2 * P.length) 0)
    (hOFF : u + 1 ≤ (ρ.arr OFF').length) (hADJ : 2 * P.length ≤ (ρ.arr ADJ').length)
    (hOA : OFF' ≠ ADJ') (hout : ∀ X ∈ [S, D, Q, OFF', ADJ'], X < e ∨ e + 64 ≤ X)
    (hOv : hO ≠ v) (hOw : ¬ win v 40 200 hO)
    (hdead : ∀ i, 2 ≤ i → i < 7 → e + i ∉ ρ.live ∧ ρ.arr (e + i) = [])
    (hcap : ρ.used + 6 * P.length + 2 * u < 2 ^ w) (hw : 2 * P.length + 2 * u + 1 < 2 ^ w) :
    WP w (symCore v e S D Q OFF' ADJ' hO) (fun k τ => k ≤ 110 * P.length + 20 * u + 43 ∧
      RowsAt (symBy c U) OFF' ADJ' τ ∧ τ.var hO = onesOn (symBy c U) univ ∧
      Fr (fun x => x = hO ∨ win v 40 200 x) (fun X => X = OFF' ∨ X = ADJ' ∨ e ≤ X ∧ X < e + 64)
        ρ τ) ρ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨oS, oD, oQ, oO, oA⟩ := hout
  have hP' : PairsOf (symBy c U) (symPairs c P) := hPU.symPairs c
  have hh : (symPairs c P).length ≤ 2 * P.length := SymPass.length_symPairs_le c P
  have hones : (symPairs c P).length = onesOn (symBy c U) univ := hP'.length_eq
  have hlt : ∀ p ∈ P, p.1 < u ∧ p.2 < u := fun p hp => hPU.lt hp
  unfold symCore
  rw [wp_seq]
  refine (symPass_wp (c := c) h48 rfl h41 h50 hS hD hQ hlt (by rw [hA]; simp) (by rw [hB]; simp)
    (by omega) (by simp; omega) (by simp; omega) (by omega)).mono
    fun k₁ ρ₁ ⟨hk₁, t41, t50, tA, tB, tf⟩ => ?_
  set P' := symPairs c P with hP'def
  have l1 : (ρ₁.arr e).length = 2 * P.length := by rw [tf.len, hA]; simp
  have l2 : (ρ₁.arr (e + 1)).length = 2 * P.length := by rw [tf.len, hB]; simp
  have hk : ∀ i (hi : i < P'.length),
      P'[i] = ((ρ₁.arr e)[i]?.getD 0, (ρ₁.arr (e + 1))[i]?.getD 0) := by
    intro i hi
    obtain ⟨r, hr⟩ := tA
    obtain ⟨r', hr'⟩ := tB
    have a1 : (ρ₁.arr e)[i]? = some P'[i].1 := by
      rw [← hr, List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    have a2 : (ρ₁.arr (e + 1))[i]? = some P'[i].2 := by
      rw [← hr', List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    rw [a1, a2]
    rfl
  have hkey : ∀ i < P'.length, i < 2 * P.length ∧ (ρ₁.arr e)[i]?.getD 0 < u ∧
      (ρ₁.arr (e + 1))[i]?.getD 0 < u := fun i hi => by
    have h := hP'.lt (List.getElem_mem hi)
    rw [hk i hi] at h
    exact ⟨by omega, h⟩
  have hkey2 : ∀ i < P'.length,
      (ρ₁.arr e)[i]?.getD 0 * u + (ρ₁.arr (e + 1))[i]?.getD 0 < u * u := fun i hi => by
    have h := SymRun.key_lt (d := 0) (hkey i hi).2.2 (hkey i hi).2.1
    omega
  have wv : ∀ x, x < v + 40 ∨ v + 200 ≤ x → ¬ win v 40 200 x := fun x hx h => by
    simp only [win] at h
    omega
  have hρ₁v : ρ₁.var v = u := by rw [tf.var v (wv v (by omega)), hu]
  have nB : ∀ X, X ≠ e → X ≠ e + 1 → ¬ (X = e ∨ X = e + 1) := fun X h1 h2 h => h.elim h1 h2
  have aOFF : ρ₁.arr OFF' = ρ.arr OFF' := tf.arr OFF' (nB _ (by omega) (by omega))
  have aADJ : ρ₁.arr ADJ' = ρ.arr ADJ' := tf.arr ADJ' (nB _ (by omega) (by omega))
  have hd : ∀ i, 2 ≤ i → i < 7 → e + i ∉ ρ₁.live ∧ ρ₁.arr (e + i) = [] := fun i h1 h2 => by
    rw [tf.live, tf.arr (e + i) (nB _ (by omega) (by omega))]
    exact hdead i h1 h2
  refine radix2Prog_wp (t := v + 60) (k₁ := fun i => (ρ₁.arr e)[i]?.getD 0)
    (k₂ := fun i => (ρ₁.arr (e + 1))[i]?.getD 0) (m := 2 * P.length) (N := P'.length)
    (K₁ := u) (K₂ := u) hkey (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (by simp) (by simp) (by simp) (by rw [tf.used]; omega)
    ?_ t50 hρ₁v hρ₁v (eq_tab l1) (eq_tab l2) fun τ hR => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(hd 2 (by omega) (by omega)).1, (hd 3 (by omega) (by omega)).1,
      (hd 4 (by omega) (by omega)).1, (hd 5 (by omega) (by omega)).1,
      (hd 6 (by omega) (by omega)).1⟩
  have sc : ∀ x, x < v + 60 → ¬ Scratch (v + 60) x := fun x hx h => by
    unfold Scratch at h
    omega
  have nR : ∀ X, X < e + 2 ∨ e + 6 < X →
      ¬ (X = e + 2 ∨ X = e + 3 ∨ X = e + 4 ∨ X = e + 5 ∨ X = e + 6) := fun X hX h => by
    omega
  have τv : τ.var v = u := by rw [hR.keeps.var v (sc v (by omega)), hρ₁v]
  have τ41 : τ.var (v + 41) = 1 := by rw [hR.keeps.var _ (sc _ (by omega)), t41]
  have τ50 : τ.var (v + 50) = P'.length := by rw [hR.keeps.var _ (sc _ (by omega)), t50]
  have τB : τ.arr (e + 1) = ρ₁.arr (e + 1) := hR.keeps.arr _ (nR _ (by omega))
  have τOFF : τ.arr OFF' = ρ.arr OFF' := by rw [hR.keeps.arr _ (nR _ (by omega)), aOFF]
  have τADJ : τ.arr ADJ' = ρ.arr ADJ' := by rw [hR.keeps.arr _ (nR _ (by omega)), aADJ]
  have ho : τ.arr (e + 6) = sortIdx (fun i => (ρ₁.arr e)[i]?.getD 0 * u +
      (ρ₁.arr (e + 1))[i]?.getD 0) (u * u) P'.length := hR.out
  have hperm := sortIdx_perm hkey2
  have hol : (τ.arr (e + 6)).length = P'.length := by
    rw [ho, hperm.length_eq, List.length_range]
  have hoL : ∀ i ∈ τ.arr (e + 6), i < (ρ₁.arr (e + 1)).length := fun i hi => by
    rw [ho] at hi
    have := List.mem_range.1 (hperm.mem_iff.1 hi)
    omega
  unfold symOut
  rw [wp_seq]
  refine (symAdj_wp τ50 τ41 rfl hol τB hoL (by rw [τADJ]; omega) (by omega) (by omega)
    (by omega)).mono fun k₂ τ₂ ⟨hk₂, s50, s41, sA, sf⟩ => ?_
  rw [wp_seq, wp_alu]
  simp only [Machine.AluOp.eval, s50, s41, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  have h41O : v + 41 ≠ hO := fun h => hOw (by rw [← h]; simp only [win]; omega)
  have h47O : v + 47 ≠ hO := fun h => hOw (by rw [← h]; simp only [win]; omega)
  have s2v : τ₂.var v = u := by rw [sf.var v (wv v (by omega)), τv]
  have s5 : τ₂.arr (e + 5) = τ.arr (e + 5) := sf.arr _ (by omega)
  have s2O : τ₂.arr OFF' = ρ.arr OFF' := by rw [sf.arr _ hOA, τOFF]
  refine (symOffs_wp (u := u) (g := fun x => Incidence.off (keyed (fun i => (ρ₁.arr e)[i]?.getD 0)
      (sortIdx (fun i => (ρ₁.arr (e + 1))[i]?.getD 0) u P'.length)) (x + 1))
    (by simp [Ne.symm hOv, s2v]) (by simp [h41O, s41]) (by simp)
    (by simp only [HState.setVar_arr]; rw [s5]; exact hR.ends₂)
    (by simp only [HState.setVar_arr]; rw [s2O]; exact hOFF) (by omega) (by omega)).mono
    fun k₃ τ₅ ⟨hk₃, soff, sf'⟩ => ?_
  have fa : ∀ (τ' : HState) X, X < e + 2 ∨ e + 6 < X →
      (((((τ'.free (e + 5)).free (e + 6)).free (e + 3)).free (e + 4)).free (e + 2)).arr X =
        τ'.arr X := fun τ' X hX => by
    simp only [HState.free_arr]
    split_ifs <;> first | omega | rfl
  have h0 : ∀ A, A = e + 2 ∨ A = e + 3 ∨ A = e + 4 ∨ A = e + 5 ∨ A = e + 6 → ρ₁.arr A = [] := by
    rintro A (rfl | rfl | rfl | rfl | rfl)
    exacts [(hd 2 (by omega) (by omega)).2, (hd 3 (by omega) (by omega)).2,
      (hd 4 (by omega) (by omega)).2, (hd 5 (by omega) (by omega)).2,
      (hd 6 (by omega) (by omega)).2]
  have fτ : Fr (fun x => x = hO ∨ win v 40 200 x)
      (fun X => X = OFF' ∨ X = ADJ' ∨ e ≤ X ∧ X < e + 64) τ τ₅ :=
    ((sf.mono (fun x h => Or.inr h) fun X h => Or.inr (Or.inl h)).trans
      ((Fr.setVar _ (Or.inl rfl) _).trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _))).trans
      (sf'.mono (fun x h => Or.inr h) fun X h => Or.inl h)
  have fR := fr_radix hR fτ
    (fun x h => Or.inr (by unfold Scratch at h; exact ⟨by omega, by omega⟩))
    (fun A h => Or.inr (Or.inr (by rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by omega⟩))) h0
  have hk1 : ∀ i (hi : i < P'.length), P'[i].1 = (ρ₁.arr e)[i]?.getD 0 := fun i hi => by
    rw [hk i hi]
  have hperm2 : (sortIdx (fun i => (ρ₁.arr (e + 1))[i]?.getD 0) u P'.length).Perm
      (List.range P'.length) := sortIdx_perm fun i hi => (hkey i hi).2.2
  refine ⟨by omega, ⟨?_, ?_⟩, ?_, (tf.mono (fun x h => Or.inr h) fun X h => Or.inr (Or.inr
    (by rcases h with rfl | rfl <;> exact ⟨by omega, by omega⟩))).trans fR⟩
  · rw [fa _ _ (by omega), SymCore.tab_succ_cons]
    have e0 : offs (rowsOf (symBy c U)) 0 = 0 := by simp [offs]
    rw [e0]
    refine (List.prefix_cons_inj 0).2 ?_ |>.trans soff
    rw [tab_congr fun x hx => off_keyed_eq_offs hP' hk1 hperm2 (x := x + 1) (by omega)]
  · rw [fa _ _ (by omega), sf'.arr ADJ' (Ne.symm hOA)]
    simp only [HState.setVar_arr]
    have hfl := sortIdx_map_snd_eq_flatten hP' hk
    rw [ho] at sA
    rw [← hfl]
    exact sA
  · simp only [HState.free_var]
    rw [sf'.var hO hOw]
    simp [Ne.symm h47O, hones]

end GraphLinear.BlocksMachine
