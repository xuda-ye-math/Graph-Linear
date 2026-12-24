import GraphLinear.PhasesMachine.PieceEdges
import GraphLinear.PhasesMachine.PieceRowsPass
import GraphLinear.Structured.ExampleWP

/-!
# The edge list and the keys of the local instance on the word RAM

`edgePass v NOFF NADJ EDG RL COL2 KEY` runs over the rows `b < r` (`r` in `v + 208`) of the
compressed cut matrix `M` on the removed set, in the rows form `NOFF`, `NADJ`. For every entry
`c` of the row `b` it appends the pair `(b, c)` to `EDG` when `b < c` (the count of words in
`v + 209`) and counts the entries `c = b` (the loop bit); then it writes the key
`KEY[b] := 2 q b + loop bit`, with `q b = COL2[RL[b]]`. The result is the edge list
`upEdges M` of the graph of the local instance and the keys `Pieces.loopCol M q`
(`edgePass_wp`). Variables `v + 1280, …, v + 1295`.
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- The upper entries of a list of entries of the row `b`. -/
def upL (b : ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  (L.filter fun c => decide (b < c)).map fun c => (b, c)

/-- One row (`b` in `v + 1280`, start in `v + 1283`, length in `v + 1286`): the pairs `(b, c)`
with `b < c` appended to `EDG` at `v + 209`, the entries `c = b` counted in `v + 1287`. -/
def edgeInner (v NADJ EDG : ℕ) : Stmt :=
  forLoop (v + 1290) (v + 1286) (v + 1291) (v + 204) <|
    .seq (.alu .add (v + 1292) (v + 1283) (v + 1290)) <|
    .seq (.load (v + 1293) NADJ (v + 1292)) <|
    .seq (.alu .lt (v + 1294) (v + 1280) (v + 1293)) <|
    .seq (.ite (v + 1294) (.seq (.store EDG (v + 209) (v + 1280)) <|
        .seq (.alu .add (v + 209) (v + 209) (v + 204)) <|
        .seq (.store EDG (v + 209) (v + 1293)) (.alu .add (v + 209) (v + 209) (v + 204)))
      .skip) <|
    .seq (.alu .eq (v + 1295) (v + 1280) (v + 1293)) <|
    .alu .add (v + 1287) (v + 1287) (v + 1295)

namespace PieceEdgesPass

theorem upL_take_succ (b : ℕ) {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    upL b (L.take (j + 1)) = upL b (L.take j) ++ if b < L[j] then [(b, L[j])] else [] := by
  rw [upL, upL, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.filter_append, List.map_append]
  congr 1
  by_cases h : b < L[j] <;> simp [h]

theorem count_take_succ (b : ℕ) {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).count b = (L.take j).count b + if b = L[j] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.count_append]
  congr 1
  simp only [List.count_cons, List.count_nil, beq_iff_eq, Nat.zero_add]
  by_cases h : b = L[j]
  · simp [h]
  · simp [h, Ne.symm h]

theorem flat_prefix {l₁ l₂ : List (ℕ × ℕ)} (h : l₁ <+: l₂) : flat l₁ <+: flat l₂ := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨flat t, by simp [flat, List.flatMap_append]⟩

theorem upL_prefix (b : ℕ) (L : List ℕ) (j : ℕ) : upL b (L.take j) <+: upL b L := by
  obtain ⟨t, ht⟩ := List.take_prefix j L
  refine ⟨upL b t, ?_⟩
  rw [upL, upL, upL, ← List.map_append, ← List.filter_append, ht]

theorem fr_setArr {W B : ℕ → Prop} {ρ : HState} {X : ℕ} (hX : B X) (l : List ℕ)
    (hl : l.length = (ρ.arr X).length) {σ : HState} (hf : Fr W B σ ρ) :
    Fr W B σ (ρ.setArr X l) := hf.trans (SymPass.fr_setArr hX l hl)

theorem tab_if_step (n k : ℕ) (f : ℕ → ℕ) :
    (tab n fun x => if x < k then f x else 0).set k (f k) =
      tab n fun x => if x < k + 1 then f x else 0 := by
  rw [set_tab]
  refine tab_congr fun i _ => ?_
  by_cases h : i = k
  · subst h
    simp
  · rw [Function.update_of_ne h]
    by_cases h' : i < k
    · simp [h', show i < k + 1 by omega]
    · simp [h', show ¬ i < k + 1 by omega]

theorem upNat_succ {r : ℕ} (M : Mat r) (k : ℕ) :
    upNat M (k + 1) = upNat M k ++ upL k (rowN M k) := by
  rw [upNat, upNat, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  rfl

theorem upNat_prefix {r : ℕ} (M : Mat r) {k : ℕ} (hk : k ≤ r) : upNat M k <+: upNat M r := by
  have e : List.range k = (List.range r).take k := by rw [List.take_range, Nat.min_eq_left hk]
  rw [upNat, upNat, e]
  obtain ⟨t, ht⟩ := List.take_prefix k (List.range r)
  exact ⟨t.flatMap (upRow M), by rw [← List.flatMap_append, ht]⟩

end PieceEdgesPass

open PieceEdgesPass in
/-- **One row of the edge pass.** For the entries `L` of the row `b` at the position `s` of
`NADJ`, the pairs `upL b L` are appended to the pairs `P` already written into `EDG` and the
entries equal to `b` are added to the loop count `β`, in at most `14 |L| + 3` operations. -/
theorem edgeInner_wp {w v NADJ EDG b s β : ℕ} {L : List ℕ} {P : List (ℕ × ℕ)} {ρ : HState}
    (hdeg : ρ.var (v + 1286) = L.length) (hs : ρ.var (v + 1283) = s)
    (hb : ρ.var (v + 1280) = b) (h1 : ρ.var (v + 204) = 1)
    (hm : ρ.var (v + 209) = (flat P).length) (hP : flat P <+: ρ.arr EDG)
    (hbit : ρ.var (v + 1287) = β)
    (hadj : ∀ j < L.length, s + j < (ρ.arr NADJ).length ∧
      (ρ.arr NADJ)[s + j]?.getD 0 = L[j]?.getD 0)
    (hlen : (flat (P ++ upL b L)).length ≤ (ρ.arr EDG).length)
    (hw : s + L.length + (flat (P ++ upL b L)).length + β + 1 < 2 ^ w) (hEN : EDG ≠ NADJ) :
    WP w (edgeInner v NADJ EDG) (fun k τ => k ≤ 14 * L.length + 3 ∧
      τ.var (v + 209) = (flat (P ++ upL b L)).length ∧ flat (P ++ upL b L) <+: τ.arr EDG ∧
      τ.var (v + 1287) = β + L.count b ∧
      Fr (fun x => x = v + 209 ∨ x = v + 1287 ∨ v + 1290 ≤ x ∧ x < v + 1296) (· = EDG) ρ τ)
      ρ := by
  have hfull : ∀ j, (flat (P ++ upL b (L.take j))).length ≤ (flat (P ++ upL b L)).length :=
    fun j => (flat_prefix ((List.prefix_append_right_inj P).2 (upL_prefix b L j))).length_le
  refine forLoop_wp_const L.length (fun j τ =>
      τ.var (v + 209) = (flat (P ++ upL b (L.take j))).length ∧
      flat (P ++ upL b (L.take j)) <+: τ.arr EDG ∧ τ.var (v + 1287) = β + (L.take j).count b ∧
      Fr (fun x => x = v + 209 ∨ x = v + 1287 ∨ v + 1290 ≤ x ∧ x < v + 1296) (· = EDG) ρ τ) 11
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]) hdeg h1 (by omega)
    ?_ ?_ ?_ ?_ ?_
  · rintro j τ x ⟨a, b', c, f⟩
    exact ⟨by simpa using a, b', by simpa using c,
      f.trans (Fr.setVar _ (Or.inr (Or.inr ⟨by omega, by omega⟩)) _)⟩
  · rintro j τ x ⟨a, b', c, f⟩
    exact ⟨by simpa using a, b', by simpa using c,
      f.trans (Fr.setVar _ (Or.inr (Or.inr ⟨by omega, by omega⟩)) _)⟩
  · exact ⟨by simp [upL, hm], by simpa [upL] using hP, by simp [hbit], Fr.refl ρ⟩
  · rintro j τ hj ⟨hv', hW', hc', hf⟩ hi hlim hone
    have aN : τ.arr NADJ = ρ.arr NADJ := hf.arr _ (Ne.symm hEN)
    have lE : (τ.arr EDG).length = (ρ.arr EDG).length := hf.len _
    have ts : τ.var (v + 1283) = s := by rw [hf.var _ (by omega)]; exact hs
    have tb : τ.var (v + 1280) = b := by rw [hf.var _ (by omega)]; exact hb
    obtain ⟨la, ga⟩ := hadj j hj
    have gL : L[j]?.getD 0 = L[j] := by simp [hj]
    rw [gL] at ga
    have hfj := hfull (j + 1)
    have hcnt : (L.take j).count b ≤ L.length :=
      (List.count_le_length ..).trans (by rw [List.length_take]; omega)
    wp_simp [hi, ts, tb, aN, ga, hone, hv', hc']
    rw [upL_take_succ b hj, count_take_succ b hj]
    by_cases hlt : b < L[j]
    · have hne : b ≠ L[j] := hlt.ne
      simp only [hlt, hne, ↓reduceIte, one_ne_zero]
      have e1 : flat (P ++ (upL b (L.take j) ++ [(b, L[j])])) =
          flat (P ++ upL b (L.take j)) ++ [b] ++ [L[j]] := by
        simp [flat, List.flatMap_append]
      have hA : (flat (P ++ upL b (L.take j))).length + 2 ≤ (flat (P ++ upL b L)).length := by
        have h := hfull (j + 1)
        rw [upL_take_succ b hj] at h
        simp only [hlt, ↓reduceIte] at h
        rw [e1] at h
        simpa using h
      refine ⟨by omega, la, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by rw [e1]; simp, ?_, by omega, ?_⟩
      · rw [e1]
        exact SymPass.prefix_set (SymPass.prefix_set hW' rfl (by omega)) (by simp)
          (by simp; omega)
      · refine PieceSel.fr_step hf (fun x hx => ?_) (fun A hA => ?_) (fun A => ?_) (by simp)
          (by simp) (by simp) (by simp) (by simp)
        · simp only [HState.setVar_apply, HState.setArr_var]
          split_ifs <;> first | rfl | omega
        · simp only [HState.setVar_arr, HState.setArr_arr]
          split_ifs
          rfl
        · simp only [HState.setVar_arr, HState.setArr_arr]
          split_ifs with h <;> simp [h]
    · simp only [hlt, ↓reduceIte, List.append_nil]
      refine ⟨by omega, la, by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega,
        trivial, hW', by omega, ?_⟩
      · refine PieceSel.fr_step hf (fun x hx => ?_) (fun A hA => rfl) (fun A => rfl) (by simp)
          (by simp) (by simp) (by simp) (by simp)
        simp only [HState.setVar_apply]
        split_ifs <;> first | rfl | omega
  · rintro c τ hc ⟨hv', hW', hc', hf⟩ - - - -
    rw [List.take_of_length_le le_rfl] at hv' hW' hc'
    exact ⟨by omega, hv', hW', hc', hf⟩

/-- One row of the edge pass (`b` in `v + 1280`) with its key. -/
def edgeBody (v NOFF NADJ EDG RL COL2 KEY : ℕ) : Stmt :=
  .seq (.load (v + 1283) NOFF (v + 1280)) <|
  .seq (.alu .add (v + 1284) (v + 1280) (v + 204)) <|
  .seq (.load (v + 1285) NOFF (v + 1284)) <|
  .seq (.alu .sub (v + 1286) (v + 1285) (v + 1283)) <|
  .seq (.const (v + 1287) 0) <|
  .seq (edgeInner v NADJ EDG) <|
  .seq (.load (v + 1288) RL (v + 1280)) <|
  .seq (.load (v + 1289) COL2 (v + 1288)) <|
  .seq (.alu .add (v + 1289) (v + 1289) (v + 1289)) <|
  .seq (.alu .add (v + 1289) (v + 1289) (v + 1287)) <|
  .store KEY (v + 1280) (v + 1289)

/-- The edge pass over the rows `b < r` (`r` in `v + 208`). -/
def edgePass (v NOFF NADJ EDG RL COL2 KEY : ℕ) : Stmt :=
  forLoop (v + 1280) (v + 208) (v + 1281) (v + 204) (edgeBody v NOFF NADJ EDG RL COL2 KEY)

open PieceEdges PieceEdgesPass PieceRows in
/-- **The edge pass.** From the rows form of a symmetric compact matrix `M` of order `r` and the
colours `q b = COL2[RL[b]]`, the pass writes the edge list `upEdges M` of its graph into `EDG`
(at least `h` cells), twice its number of pairs into `v + 209` and the keys
`Pieces.loopCol M q` into the zeroed array `KEY` of `r` cells, in at most `16 r + 14 h + 3`
operations. -/
theorem edgePass_wp {w v NOFF NADJ EDG RL COL2 KEY r : ℕ} {M : Mat r} {q : Fin r → ℕ}
    {σ : HState} (hr : σ.var (v + 208) = r) (h1 : σ.var (v + 204) = 1)
    (h0 : σ.var (v + 209) = 0) (hrows : RowsAt M NOFF NADJ σ) (hM : IsSymmOn M univ)
    (hq : ∀ b < r, (σ.arr RL)[b]?.getD 0 < (σ.arr COL2).length ∧
      (σ.arr COL2)[(σ.arr RL)[b]?.getD 0]?.getD 0 = natCol q b)
    (hRL : r ≤ (σ.arr RL).length)
    (hkey : σ.arr KEY = List.replicate r 0) (hedg : onesOn M univ ≤ (σ.arr EDG).length)
    (hE : EDG ≠ NOFF ∧ EDG ≠ NADJ ∧ EDG ≠ RL ∧ EDG ≠ COL2 ∧ EDG ≠ KEY)
    (hK : KEY ≠ NOFF ∧ KEY ≠ NADJ ∧ KEY ≠ RL ∧ KEY ≠ COL2)
    (hw : r + 2 * onesOn M univ + 1 < 2 ^ w) (hqw : ∀ b, 2 * q b + 1 < 2 ^ w) :
    WP w (edgePass v NOFF NADJ EDG RL COL2 KEY) (fun k τ =>
      k ≤ 16 * r + 14 * onesOn M univ + 3 ∧ τ.var (v + 209) = 2 * (upEdges M).length ∧
      flat (Incidence.vals (upEdges M)) <+: τ.arr EDG ∧
      τ.arr KEY = tab r (natCol (Pieces.loopCol M q)) ∧
      Fr (fun x => x = v + 209 ∨ v + 1280 ≤ x ∧ x < v + 1296) (fun A => A = EDG ∨ A = KEY) σ τ)
      σ := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hE
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hfl : (rowsOf M).flatten.length = onesOn M univ := length_flatten_rowsOf M
  have hall : (flat (upNat M r)).length ≤ onesOn M univ := by
    rw [← vals_upEdges, length_flat, Incidence.vals, List.length_map]
    exact two_mul_length_upEdges_le hM
  have nB : ∀ A, A ≠ EDG → A ≠ KEY → ¬ (A = EDG ∨ A = KEY) := fun A h h' e => by tauto
  refine forLoop_wp (r) (fun k ρ =>
      ρ.var (v + 209) = (flat (upNat M k)).length ∧ flat (upNat M k) <+: ρ.arr EDG ∧
      ρ.arr KEY = tab r (fun i => if i < k then natCol (Pieces.loopCol M q) i else 0) ∧
      Fr (fun x => x = v + 209 ∨ v + 1280 ≤ x ∧ x < v + 1296) (fun A => A = EDG ∨ A = KEY) σ ρ)
    (fun k => 14 * (rowN M k).length + 13)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [edgeBody, edgeInner, forLoop, Stmt.Assigns])
    (by simp [edgeBody, edgeInner, forLoop, Stmt.Assigns])
    (by simp [edgeBody, edgeInner, forLoop, Stmt.Assigns]) hr h1 (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ x ⟨a, b, c, f⟩
    exact ⟨by simpa using a, b, c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · rintro k ρ x ⟨a, b, c, f⟩
    exact ⟨by simpa using a, b, c, f.trans (Fr.setVar _ (Or.inr ⟨by omega, by omega⟩) _)⟩
  · refine ⟨by simp [h0, upNat, flat], by simp [upNat, flat], ?_, Fr.refl σ⟩
    rw [hkey, replicate_eq_tab]
    exact tab_congr fun i _ => by simp
  · rintro k ρ hk ⟨hv', hW', hK', hf⟩ hi hlim hone
    have aO : ρ.arr NOFF = σ.arr NOFF := hf.arr _ (nB _ (Ne.symm e1) (Ne.symm k1))
    have aA : ρ.arr NADJ = σ.arr NADJ := hf.arr _ (nB _ (Ne.symm e2) (Ne.symm k2))
    have aR : ρ.arr RL = σ.arr RL := hf.arr _ (nB _ (Ne.symm e3) (Ne.symm k3))
    have aC : ρ.arr COL2 = σ.arr COL2 := hf.arr _ (nB _ (Ne.symm e4) (Ne.symm k4))
    have lE : (ρ.arr EDG).length = (σ.arr EDG).length := hf.len _
    have lK : (ρ.arr KEY).length = r := by rw [hK']; simp
    obtain ⟨l1, g0, g1, gadj⟩ := rows_read (hrows.of_eq aO aA) hk
    have hoffu : offs (rowsOf M) (k + 1) ≤ onesOn M univ := hfl ▸ PieceRowsPass.offs_le _ _
    have hoffs := offs_succ (ls := rowsOf M) (i := k) (by simpa using hk)
    rw [len_rowsOf] at hoffs
    have hnext : (flat (upNat M k ++ upL k (rowN M k))).length ≤ onesOn M univ := by
      rw [← upNat_succ]; exact ((flat_prefix (upNat_prefix M hk)).length_le).trans hall
    obtain ⟨hq1, hq2⟩ := hq k hk
    have hbit := count_rowN M ⟨k, hk⟩
    simp only at hbit
    have hqk := hqw ⟨k, hk⟩
    have hqn : natCol q k = q ⟨k, hk⟩ := natCol_val q ⟨k, hk⟩
    unfold edgeBody
    wp_simp [hi, g0, g1, hone]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    refine (edgeInner_wp (L := rowN M k) (P := upNat M k) (b := k) (s := offs (rowsOf M) k)
      (β := 0) (by simp) (by simp) (by simp [hi]) (by simp [hone]) (by simp [hv'])
      (by simpa using hW') (by simp) (fun j hj => by simpa [aA] using gadj j hj)
      (by simp; omega) (by simp; omega) e2).mono fun c τ ⟨hc, tv, tW, tbit, tf⟩ => ?_
    have tR : τ.arr RL = σ.arr RL := by rw [tf.arr _ (Ne.symm e3)]; simp [aR]
    have tC : τ.arr COL2 = σ.arr COL2 := by rw [tf.arr _ (Ne.symm e4)]; simp [aC]
    have tK : τ.arr KEY = ρ.arr KEY := by rw [tf.arr _ (Ne.symm e5)]; simp
    have t80 : τ.var (v + 1280) = k := by rw [tf.var _ (by omega)]; simp [hi]
    have t04 : τ.var (v + 204) = 1 := by rw [tf.var _ (by omega)]; simp [hone]
    rw [hbit] at tbit
    wp_simp [t80, tR, tC, tK, tbit, hq2, t04]
    have hval : (natCol q k + natCol q k + if M ⟨k, hk⟩ ⟨k, hk⟩ = true then 1 else 0) =
        natCol (Pieces.loopCol M q) k := by
      rw [show natCol (Pieces.loopCol M q) k = Pieces.loopCol M q ⟨k, hk⟩ from
        natCol_val _ ⟨k, hk⟩, hqn, Pieces.loopCol]
      omega
    have hfτ : Fr (fun x => x = v + 209 ∨ v + 1280 ≤ x ∧ x < v + 1296)
        (fun A => A = EDG ∨ A = KEY) σ τ :=
      PieceSel.fr_step hf (fun x hx => by
          rw [tf.var x (by omega)]
          simp only [HState.setVar_apply]
          split_ifs <;> first | rfl | omega)
        (fun A hA => by rw [tf.arr A (fun h => hA (Or.inl h))]; rfl) (fun A => by rw [tf.len]; rfl)
        (by rw [tf.live]; rfl) (by rw [tf.inp]; rfl) (by rw [tf.out]; rfl) (by rw [tf.tape]; rfl)
        (by rw [tf.head]; rfl)
    refine ⟨by omega, hq1, by omega, by split_ifs <;> omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [upNat_succ]; exact tv
    · rw [upNat_succ]; simpa [e5] using tW
    · rw [hK', hval]; exact tab_if_step r k _
    · refine PieceSel.fr_step hfτ (fun x hx => ?_) (fun A hA => ?_) (fun A => ?_) (by simp)
        (by simp) (by simp) (by simp) (by simp)
      · simp only [HState.setVar_apply, HState.setArr_var]
        split_ifs <;> first | rfl | omega
      · simp only [HState.setVar_arr, HState.setArr_arr,
          show A ≠ KEY from fun h => hA (Or.inr h), ↓reduceIte]
      · simp only [HState.setVar_arr, HState.setArr_arr]
        by_cases h : A = KEY
        · simp [h, tK]
        · simp [h]
  · rintro c ρ hc ⟨hv', hW', hK', hf⟩ - - - -
    rw [← vals_upEdges] at hv' hW'
    refine ⟨?_, by rw [hv', length_flat, Incidence.vals, List.length_map], hW', ?_, hf⟩
    · have e : ∑ k ∈ Finset.range r, (14 * (rowN M k).length + 13 + 3) =
          14 * onesOn M univ + 16 * r := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_length_rowN]
        simp [Nat.mul_comm]
        omega
      omega
    · rw [hK']
      exact tab_congr fun i hi => by simp [hi]

end GraphLinear.PhasesMachine
