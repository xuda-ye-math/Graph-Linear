import GraphLinear.BlocksMachine.BlockRun
import GraphLinear.BlocksMachine.Frames
import GraphLinear.BlocksMachine.Code
import GraphLinear.Routines.Radix

/-!
# The program of one block change on a pair form

`blockStage b v e nI S D Q nO S' D'` computes a pair form of `blockMat b M q` (refinement
lem::thin, lem::cut: "bucket nonzero entries by row and target cell") from a pair form
`(nI, S, D)` of `M` and the colours `q` in `Q`:

* the count `N` into `v + 48`; the cell sizes into the array `e` (`countPass`) after the points
  sorted by colour into `e + 3` (`sortIdxProg`, the ends of the cells in `e + 2`);
* the cells and rows of the pairs into `e + 4`, `e + 5` (`keyPass`), the pair indices sorted by
  (row, cell of the column) into `e + 10` (`radix2Prog`);
* a zero stamp array `e + 11` of `u` cells and one scan over the buckets (`scan`): a bucket of
  `k` pairs of the row `x` in the cell `a` of size `s` is complemented when `b` and `s ≤ 2 k`
  (its columns stamped with the position of the bucket plus one, then the cell listed against
  the stamps), dropped when `¬ b` and `k = s`, and copied otherwise.

The scan uses the variables `v + 80, …, v + 105` (`SW`), writes the arrays `S'`, `D'`, `e + 11`
(`SB`) and reads the static data described by `Ctx`; `Out` is the written prefix of the output
and `writeP_wp` the write of one pair.
-/

namespace GraphLinear.BlocksMachine.BlockRun

open Finset Blocks Structured Routines Machine

/-! ### The program -/

/-- Write the pair `(X, Z)` at the position `nO` of `S'`, `D'` and count it. -/
def writeP (v nO S' D' X Z : ℕ) : Stmt :=
  .seq (.store S' nO X) <| .seq (.store D' nO Z) (.alu .add nO nO (v + 40))

/-- The key test of the position `p` (`v + 87`): `g := [row = x ∧ cell = a]` for the pair
`O[p]`. -/
def keyTest (v e : ℕ) : Stmt :=
  .seq (.load (v + 89) (e + 10) (v + 87)) <| .seq (.load (v + 90) (e + 5) (v + 89)) <|
  .seq (.alu .eq (v + 91) (v + 90) (v + 85)) <| .seq (.load (v + 90) (e + 4) (v + 89)) <|
  .seq (.alu .eq (v + 92) (v + 90) (v + 86)) (.alu .mul (v + 88) (v + 91) (v + 92))

/-- `g := p < N`, and if so the key test. -/
def guardTest (v e : ℕ) : Stmt :=
  .seq (.alu .lt (v + 88) (v + 87) (v + 48)) (.ite (v + 88) (keyTest v e) .skip)

/-- The end `p` of the run of equal keys from the position `J`. -/
def runEnd (v e : ℕ) : Stmt :=
  .seq (.alu .add (v + 87) (v + 80) (v + 40)) <| .seq (guardTest v e) <|
  .loop (v + 88) (.seq (.alu .add (v + 87) (v + 87) (v + 40)) (guardTest v e))

/-- Stamp the columns of the bucket with the mark. -/
def stampLoop (v e D : ℕ) : Stmt :=
  forLoop (v + 100) (v + 93) (v + 101) (v + 40) <|
    .seq (.alu .add (v + 102) (v + 80) (v + 100)) <| .seq (.load (v + 103) (e + 10) (v + 102)) <|
    .seq (.load (v + 104) D (v + 103)) (.store (e + 11) (v + 104) (v + 83))

/-- List the cell and write the row with the unstamped points. -/
def listLoop (v e nO S' D' : ℕ) : Stmt :=
  forLoop (v + 100) (v + 94) (v + 101) (v + 40) <|
    .seq (.alu .add (v + 102) (v + 98) (v + 100)) <| .seq (.load (v + 103) (e + 3) (v + 102)) <|
    .seq (.load (v + 104) (e + 11) (v + 103)) <| .seq (.alu .eq (v + 105) (v + 104) (v + 83)) <|
    .ite (v + 105) .skip (writeP v nO S' D' (v + 85) (v + 103))

/-- Copy the pairs of the bucket. -/
def copyLoop (v e D nO S' D' : ℕ) : Stmt :=
  forLoop (v + 100) (v + 93) (v + 101) (v + 40) <|
    .seq (.alu .add (v + 102) (v + 80) (v + 100)) <| .seq (.load (v + 103) (e + 10) (v + 102)) <|
    .seq (.load (v + 104) D (v + 103)) (writeP v nO S' D' (v + 85) (v + 104))

/-- Complement the segment: the start of the cell, the stamps, the listing. -/
def complement (v e D nO S' D' : ℕ) : Stmt :=
  .seq (.load (v + 97) (e + 2) (v + 86)) <| .seq (.alu .sub (v + 98) (v + 97) (v + 94)) <|
  .seq (stampLoop v e D) (listLoop v e nO S' D')

/-- The output of a bucket of `k` pairs (`v + 93`) in a cell of size `s` (`v + 94`). -/
def decideB : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt
  | true, v, e, D, nO, S', D' =>
    .seq (.alu .add (v + 95) (v + 93) (v + 93)) <| .seq (.alu .lt (v + 96) (v + 95) (v + 94)) <|
    .ite (v + 96) (copyLoop v e D nO S' D') (complement v e D nO S' D')
  | false, v, e, D, nO, S', D' =>
    .seq (.alu .eq (v + 96) (v + 93) (v + 94)) (.ite (v + 96) .skip (copyLoop v e D nO S' D'))

/-- One bucket from the position `J` (`v + 80`): its mark, row and cell, its end, its output,
the next position. -/
def bucket (b : Bool) (v e D nO S' D' : ℕ) : Stmt :=
  .seq (.alu .add (v + 83) (v + 80) (v + 40)) <| .seq (.load (v + 84) (e + 10) (v + 80)) <|
  .seq (.load (v + 85) (e + 5) (v + 84)) <| .seq (.load (v + 86) (e + 4) (v + 84)) <|
  .seq (runEnd v e) <| .seq (.alu .sub (v + 93) (v + 87) (v + 80)) <|
  .seq (.load (v + 94) e (v + 86)) <| .seq (decideB b v e D nO S' D') <|
  .seq (.alu .add (v + 80) (v + 80) (v + 93)) (.alu .lt (v + 81) (v + 80) (v + 48))

/-- The scan over the buckets. -/
def scan (b : Bool) (v e D nO S' D' : ℕ) : Stmt :=
  .seq (.const nO 0) <| .seq (.const (v + 80) 0) <|
  .seq (.alu .lt (v + 81) (v + 80) (v + 48)) (.loop (v + 81) (bucket b v e D nO S' D'))

/-- The cells and the rows of the pairs: `KQ[i] := Q[D[i]]`, `KS[i] := S[i]` for `i < N`. -/
def keyPass (v e S D Q : ℕ) : Stmt :=
  forLoop (v + 43) (v + 48) (v + 42) (v + 40) <|
    .seq (.load (v + 44) D (v + 43)) <| .seq (.load (v + 45) Q (v + 44)) <|
    .seq (.store (e + 4) (v + 43) (v + 45)) <| .seq (.load (v + 44) S (v + 43))
      (.store (e + 5) (v + 43) (v + 44))

/-! ### The scan: its frame, its static data, its output -/

/-- The variables written by the scan. -/
def SW (v nO : ℕ) (x : ℕ) : Prop := x = nO ∨ win v 80 110 x

/-- The arrays written by the scan. -/
def SB (e S' D' : ℕ) (A : ℕ) : Prop := A = S' ∨ A = D' ∨ A = e + 11

/-- The layout of the arrays and of the count of a block change. -/
structure Lay (v e D nO S' D' : ℕ) : Prop where
  s' : S' < e ∨ e + 64 ≤ S'
  d' : D' < e ∨ e + 64 ≤ D'
  d : D < e ∨ e + 64 ≤ D
  ds : D ≠ S'
  dd : D ≠ D'
  sd : S' ≠ D'
  n : ¬ win v 40 200 nO

/-- The data read by the scan: the constants, the sorted pair indices `O` (a permutation of the
indices with weakly increasing keys), the rows and cells of the pairs, the cell sizes, the ends
`en` of the cells in the points sorted by colour `CL`, and the columns of the pairs in `D`. -/
structure Ctx (v e D : ℕ) {u : ℕ} (q : Fin u → ℕ) (P : List (ℕ × ℕ)) (O CL : List ℕ)
    (en : ℕ → ℕ) (σ : HState) : Prop where
  one : σ.var (v + 40) = 1
  n : σ.var (v + 48) = P.length
  o : σ.arr (e + 10) = O
  ks : σ.arr (e + 5) = tab P.length (rowK P)
  kq : σ.arr (e + 4) = tab P.length (colK q P)
  cs : σ.arr e = tab u fun a => (cellL q a).length
  ens : σ.arr (e + 2) = tab u en
  cl : σ.arr (e + 3) = CL
  cell : ∀ a < u, (cellL q a).length ≤ en a ∧ ∀ i < (cellL q a).length,
    en a - (cellL q a).length + i < CL.length ∧
      CL[en a - (cellL q a).length + i]?.getD 0 = (cellL q a)[i]?.getD 0
  d : ∀ i < P.length, i < (σ.arr D).length ∧ (σ.arr D)[i]?.getD 0 = (pr P i).2
  oLen : O.length = P.length
  oMem : ∀ i, i ∈ O ↔ i < P.length
  oNodup : O.Nodup
  oMono : Mono O (ckey q P)

/-- The static data survive the scan. -/
theorem Ctx.of_fr {v e D nO S' D' u : ℕ} {q : Fin u → ℕ} {P : List (ℕ × ℕ)} {O CL : List ℕ}
    {en : ℕ → ℕ} {σ ρ : HState} (h : Ctx v e D q P O CL en σ) (hL : Lay v e D nO S' D')
    (hf : Fr (SW v nO) (SB e S' D') σ ρ) : Ctx v e D q P O CL en ρ := by
  have hv : ∀ i, 40 ≤ i → i < 80 → ρ.var (v + i) = σ.var (v + i) := fun i h1 h2 =>
    hf.var _ fun h => by
      rcases h with h | h
      · exact hL.n (by subst h; simp only [win]; omega)
      · simp only [win] at h; omega
  have ha : ∀ A, (A < e ∨ e + 11 ≤ A → False) → A ≠ S' → A ≠ D' → ρ.arr A = σ.arr A :=
    fun A h1 h2 h3 => hf.arr A fun h => by
      rcases h with h | h | h
      · exact h2 h
      · exact h3 h
      · exact h1 (Or.inr (by omega))
  have hs := hL.s'
  have hd := hL.d'
  refine ⟨by rw [hv 40 (by omega) (by omega)]; exact h.one,
    by rw [hv 48 (by omega) (by omega)]; exact h.n, ?_, ?_, ?_, ?_, ?_, ?_, h.cell, ?_, h.oLen,
    h.oMem, h.oNodup, h.oMono⟩
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.o
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.ks
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.kq
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.cs
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.ens
  · rw [ha _ (by omega) (by omega) (by omega)]; exact h.cl
  · have e : ρ.arr D = σ.arr D := hf.arr D fun h' => by
      rcases h' with h' | h' | h'
      · exact hL.ds h'
      · exact hL.dd h'
      · have := hL.d; omega
    rw [e]
    exact h.d

/-- The written prefix of the output: `W` with its count in `nO`, its rows a prefix of `S'` and
its columns a prefix of `D'`. -/
structure Out (nO S' D' : ℕ) (W : List (ℕ × ℕ)) (ρ : HState) : Prop where
  n : ρ.var nO = W.length
  s : (ρ.arr S').take W.length = W.map Prod.fst
  d : (ρ.arr D').take W.length = W.map Prod.snd

theorem Out.setVar {nO S' D' : ℕ} {W : List (ℕ × ℕ)} {ρ : HState} (h : Out nO S' D' W ρ)
    {x : ℕ} (hx : x ≠ nO) (y : ℕ) : Out nO S' D' W (ρ.setVar x y) :=
  ⟨by simp [Ne.symm hx, h.n], h.s, h.d⟩

theorem Out.setArr {nO S' D' : ℕ} {W : List (ℕ × ℕ)} {ρ : HState} (h : Out nO S' D' W ρ)
    {A : ℕ} (h1 : A ≠ S') (h2 : A ≠ D') (L : List ℕ) : Out nO S' D' W (ρ.setArr A L) :=
  ⟨h.n, by simp [Ne.symm h1, h.s], by simp [Ne.symm h2, h.d]⟩

theorem fr_setVar {v nO e S' D' : ℕ} {σ ρ : HState} (h : Fr (SW v nO) (SB e S' D') σ ρ) {x : ℕ}
    (hx : win v 80 110 x) (y : ℕ) : Fr (SW v nO) (SB e S' D') σ (ρ.setVar x y) :=
  h.trans (Fr.setVar ρ (Or.inr hx) y)

/-- **The write of one pair.** -/
theorem writeP_wp {w v e nO S' D' D X Z : ℕ} {W : List (ℕ × ℕ)} {σ ρ : HState}
    (hL : Lay v e D nO S' D') (hX : X ≠ nO) (hZ : Z ≠ nO) (hone : ρ.var (v + 40) = 1)
    (ho : Out nO S' D' W ρ) (hf : Fr (SW v nO) (SB e S' D') σ ρ)
    (hS : W.length < (σ.arr S').length) (hD : W.length < (σ.arr D').length)
    (hw : W.length + 1 < 2 ^ w) :
    WP w (writeP v nO S' D' X Z) (fun k ρ' => k = 3 ∧
      Out nO S' D' (W ++ [(ρ.var X, ρ.var Z)]) ρ' ∧ Fr (SW v nO) (SB e S' D') σ ρ' ∧
      (∀ y, y ≠ nO → ρ'.var y = ρ.var y) ∧
      (∀ A, A ≠ S' → A ≠ D' → ρ'.arr A = ρ.arr A)) ρ := by
  have hn40 : nO ≠ v + 40 := fun h => hL.n (by subst h; simp only [win]; omega)
  have hsd := hL.sd
  have lS : (ρ.arr S').length = (σ.arr S').length := hf.len S'
  have lD : (ρ.arr D').length = (σ.arr D').length := hf.len D'
  unfold writeP
  rw [wp_seq, wp_store]
  refine ⟨by rw [ho.n, lS]; exact hS, ?_⟩
  rw [wp_seq, wp_store]
  simp only [HState.setArr_var, HState.setArr_arr, Ne.symm hsd, ↓reduceIte]
  refine ⟨by rw [ho.n, lD]; exact hD, ?_⟩
  rw [wp_alu]
  simp only [HState.setArr_var, AluOp.eval, ho.n, hone]
  refine ⟨hw, trivial, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp
  · simp only [HState.setVar_arr, HState.setArr_arr, hsd, ↓reduceIte, List.length_append,
      List.length_singleton, List.map_append, List.map_cons, List.map_nil]
    have h := Code.take_succ_set (l := ρ.arr S') (T := W.map Prod.fst ++ [ρ.var X])
      (n := W.length) (a := ρ.var X) (by rw [lS]; exact hS) (by simp) (by rw [ho.s]; simp)
    rwa [List.take_of_length_le (l := W.map Prod.fst ++ [ρ.var X]) (by simp)] at h
  · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, List.length_append,
      List.length_singleton, List.map_append, List.map_cons, List.map_nil]
    have h := Code.take_succ_set (l := ρ.arr D') (T := W.map Prod.snd ++ [ρ.var Z])
      (n := W.length) (a := ρ.var Z) (by rw [lD]; exact hD) (by simp) (by rw [ho.d]; simp)
    rwa [List.take_of_length_le (l := W.map Prod.snd ++ [ρ.var Z]) (by simp)] at h
  · have h1 := Code.fr_set hf (A := S') (Or.inl rfl) W.length (ρ.var X)
    have h2 := Code.fr_set h1 (A := D') (Or.inr (Or.inl rfl)) W.length (ρ.var Z)
    simp only [HState.setArr_arr, Ne.symm hsd, ↓reduceIte] at h2
    exact h2.trans (Fr.setVar _ (Or.inl rfl) _)
  · intro y hy
    simp [hy]
  · intro A h1 h2
    simp [h1, h2]

end GraphLinear.BlocksMachine.BlockRun
