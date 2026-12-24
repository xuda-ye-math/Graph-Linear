import GraphLinear.KernelMachine.FreePasses

/-!
# The block of the free trees: the output

The contract of the phase `freeOutPhase` (`freeOutPhase_wp`): for the first `nT` vertices `v`
of the order of the trees, the centres of the tree of `v` (`freeBlk`), each followed by its
traversal (`dfsProg`, along the children lists), are written one after the other into the
output array. The invariant `FreePasses.OutInv` records the output after the first `k` trees
(`FreePasses.freeOutPref`).
-/

namespace GraphLinear.KernelMachine

open Structured Routines

variable {w : ℕ}

namespace FreePasses

/-- The output after the first `k` trees of the order `ord`. -/
def freeOutPref (ord : List ℕ) (pt : ℕ → ℕ) (Tr : ℕ → List ℕ) (k : ℕ) : List ℕ :=
  ((ord.take k).flatMap (freeBlk pt)).flatMap Tr

theorem freeOutPref_succ {ord : List ℕ} {pt : ℕ → ℕ} {Tr : ℕ → List ℕ} {k : ℕ}
    (hk : k < ord.length) :
    freeOutPref ord pt Tr (k + 1) = freeOutPref ord pt Tr k ++ (freeBlk pt ord[k]).flatMap Tr := by
  rw [freeOutPref, freeOutPref, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]

theorem flatMap_freeBlk (pt : ℕ → ℕ) (Tr : ℕ → List ℕ) (v : ℕ) :
    (freeBlk pt v).flatMap Tr = Tr v ++ if pt v = 0 then [] else Tr (pt v - 1) := by
  unfold freeBlk
  split_ifs <;> simp

theorem freeOutPref_mono {ord : List ℕ} {pt : ℕ → ℕ} {Tr : ℕ → List ℕ} {k m : ℕ}
    (h : k ≤ m) : (freeOutPref ord pt Tr k).length ≤ (freeOutPref ord pt Tr m).length := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rfl
    · have := ih (by omega)
      by_cases hm : m < ord.length
      · rw [freeOutPref_succ hm, List.length_append]; omega
      · have e1 : freeOutPref ord pt Tr (m + 1) = freeOutPref ord pt Tr m := by
          rw [freeOutPref, freeOutPref, List.take_of_length_le (show ord.length ≤ m + 1 by omega),
            List.take_of_length_le (show ord.length ≤ m by omega)]
        rw [e1]; exact this

/-- The length of the output after the first `k` trees as a sum over the trees. -/
theorem length_freeOutPref {ord : List ℕ} {pt : ℕ → ℕ} {Tr : ℕ → List ℕ} :
    ∀ k, k ≤ ord.length → (freeOutPref ord pt Tr k).length =
      ∑ j ∈ Finset.range k, ((freeBlk pt (ord.getD j 0)).flatMap Tr).length
  | 0, _ => by simp [freeOutPref]
  | k + 1, hk => by
    rw [freeOutPref_succ (by omega), List.length_append, length_freeOutPref k (by omega),
      Finset.sum_range_succ, List.getD_eq_getElem _ _ (by omega)]

/-- The state of the output phase after the first `k` trees. -/
structure OutInv (t a : ℕ) (ord : List ℕ) (pt : ℕ → ℕ) (Tr : ℕ → List ℕ) (σ : HState) (k : ℕ)
    (ρ : HState) : Prop where
  pos : ρ.var (t + 3331) = (freeOutPref ord pt Tr k).length
  out : (ρ.arr (a + 1036)).take (freeOutPref ord pt Tr k).length = freeOutPref ord pt Tr k
  outl : (ρ.arr (a + 1036)).length = (σ.arr (a + 1036)).length
  stkl : (ρ.arr (a + 1112)).length = (σ.arr (a + 1112)).length
  keeps : Keeps (fun x => t + 3320 ≤ x ∧ x < t + 3340) (fun B => B = a + 1036 ∨ B = a + 1112)
    σ ρ
  live : ρ.live = σ.live

theorem OutInv.setVar {t a : ℕ} {ord : List ℕ} {pt : ℕ → ℕ} {Tr : ℕ → List ℕ} {σ ρ : HState}
    {k x : ℕ} (h : OutInv t a ord pt Tr σ k ρ) (hx : t + 3320 ≤ x ∧ x < t + 3340)
    (h1 : x ≠ t + 3331) (v : ℕ) : OutInv t a ord pt Tr σ k (ρ.setVar x v) :=
  ⟨by simp [Ne.symm h1, h.pos], by simpa using h.out, by simpa using h.outl,
    by simpa using h.stkl, h.keeps.setVar hx v, by simpa using h.live⟩

/-- A statement that does not push onto a live array keeps its length. -/
theorem wp_length_keep {s : Stmt} {Q : ℕ → HState → Prop} {σ : HState} (h : WP w s Q σ) {A : ℕ}
    (hA : A ∈ σ.live) (hs : ¬ s.Pushes A) :
    WP w s (fun c σ' => Q c σ' ∧ (σ'.arr A).length = (σ.arr A).length) σ := by
  obtain ⟨c, σ', he, hq⟩ := h
  exact ⟨c, σ', he, hq, he.length_frame hA hs⟩

variable {n t a : ℕ} {σ : HState}

set_option maxHeartbeats 1000000 in
/-- The tree of the `k`-th vertex of the order. -/
theorem outBody_free_wp {K Tr : ℕ → List ℕ} {CHL ENL ord : List ℕ} {nT : ℕ} {pt : ℕ → ℕ}
    (h1 : σ.var (t + 4) = 1) (hnT : nT ≤ ord.length) (hORD : σ.arr (a + 1109) = ord)
    (hPT : σ.arr (a + 1106) = tab n pt)
    (hblk : ∀ v ∈ ord.take nT, ∀ u ∈ freeBlk pt v, u < n)
    (hK : ChildTab K CHL ENL (· < n)) (hCH : σ.arr (a + 1110) = CHL)
    (hEN : σ.arr (a + 1111) = ENL) (hTr : ∀ v < n, Tr v = v :: (K v).flatMap Tr)
    (hO : (freeOutPref ord pt Tr nT).length ≤ (σ.arr (a + 1036)).length)
    (hS : ∀ v ∈ (ord.take nT).flatMap (freeBlk pt), (Tr v).length ≤ (σ.arr (a + 1112)).length)
    (hw : CHL.length + ENL.length + (σ.arr (a + 1036)).length + (σ.arr (a + 1112)).length +
      n + 1 < 2 ^ w) (hSl : a + 1112 ∈ σ.live) {k : ℕ} {ρ : HState} (hk : k < nT)
    (hI : OutInv t a ord pt Tr σ k ρ)
    (hi : ρ.var (t + 3320) = k) :
    WP w (freeOutBody t a) (fun c ρ' =>
      c ≤ 16 * ((freeBlk pt (ord.getD k 0)).flatMap Tr).length + 12 ∧
      OutInv t a ord pt Tr σ (k + 1) ρ') ρ := by
  have hk' : k < ord.length := by omega
  have eA : ∀ X, X ≠ a + 1036 → X ≠ a + 1112 → ρ.arr X = σ.arr X := fun X h1 h2 =>
    hI.keeps.arr X (by rintro (h | h) <;> contradiction)
  have hvm : ord[k] ∈ ord.take nT :=
    List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have hvn : ord[k] < n := hblk _ hvm _ (by simp [freeBlk])
  have hgo : ord[k]?.getD 0 = ord[k] := by rw [List.getElem?_eq_getElem hk']; rfl
  have hgd : ord.getD k 0 = ord[k] := List.getD_eq_getElem _ _ hk'
  have h1' : ρ.var (t + 4) = 1 := by rw [hI.keeps.var _ (by omega), h1]
  have eO : ρ.arr (a + 1109) = ord := by rw [eA _ (by omega) (by omega), hORD]
  have eP : ρ.arr (a + 1106) = tab n pt := by rw [eA _ (by omega) (by omega), hPT]
  have eC : ρ.arr (a + 1110) = CHL := by rw [eA _ (by omega) (by omega), hCH]
  have eE : ρ.arr (a + 1111) = ENL := by rw [eA _ (by omega) (by omega), hEN]
  have hpre := freeOutPref_succ (pt := pt) (Tr := Tr) hk'
  have hmono := freeOutPref_mono (ord := ord) (pt := pt) (Tr := Tr) (show k + 1 ≤ nT by omega)
  rw [hpre, List.length_append, flatMap_freeBlk] at hmono
  have hSv : (Tr ord[k]).length ≤ (σ.arr (a + 1112)).length :=
    hS _ (List.mem_flatMap.2 ⟨_, hvm, by simp [freeBlk]⟩)
  rw [hgd]
  wp_simp [freeOutBody, hi, eO, hgo, eP, getD_tab pt hvn, length_tab]
  simp only [List.length_append] at hmono
  have hI2 := (hI.setVar (x := t + 3330) ⟨by omega, by omega⟩ (by omega) ord[k]).setVar
    (x := t + 3323) ⟨by omega, by omega⟩ (by omega) (pt ord[k])
  have hnp : ¬ (dfsProg (t + 3330) (t + 4) (a + 1110) (a + 1111) (a + 1112) (a + 1036)).Pushes
      (a + 1112) := by simp [dfsProg, popRound, pushRound, Stmt.Pushes]
  refine ⟨hk', hvn, (wp_length_keep (dfsProg_wp (T := t + 3330) (one := t + 4) (CH := a + 1110)
    (EN := a + 1111)
    (STK := a + 1112) (OUT := a + 1036) (K := K) (Tr := Tr) (D := (· < n)) (L := CHL) (E := ENL)
    (A := freeOutPref ord pt Tr k) (r := ord[k]) hK (fun v hv => hTr v hv) hvn (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by simp [h1'])
    (by simp [eC]) (by simp [eE]) (by simp) (by simp [hI.pos]) (by simpa using hI.out)
    (by simp [hI.outl]; omega) (by simp [hI.stkl]; exact hSv)
    (by simp [hI.outl, hI.stkl]; omega)) (by simp [hI.live, hSl]) hnp).mono ?_⟩
  rintro c τ ⟨⟨hc, hp, hA, hl, hK', hlv, -⟩, hsl⟩
  have e23 : τ.var (t + 3323) = pt ord[k] := by rw [hK'.var _ (by omega)]; simp
  have e4 : τ.var (t + 4) = 1 := by rw [hK'.var _ (by omega)]; simp [h1']
  have K1 : Keeps (fun x => t + 3320 ≤ x ∧ x < t + 3340) (fun B => B = a + 1036 ∨ B = a + 1112)
      σ τ := hI2.keeps.trans (hK'.mono (fun x hx => ⟨by omega, by omega⟩) fun B hB => hB.symm)
  simp only [e23, e4]
  by_cases h0 : pt ord[k] = 0
  · simp only [h0, ↓reduceIte]
    have e : (freeBlk pt ord[k]).flatMap Tr = Tr ord[k] := by
      rw [flatMap_freeBlk]; simp [h0]
    refine ⟨by rw [e]; omega, ⟨?_, ?_, by rw [hl]; simp [hI.outl], ?_, K1,
      by rw [hlv]; simp [hI.live]⟩⟩
    · rw [hpre, e, List.length_append]; exact hp
    · rw [hpre, e, List.length_append]; exact hA
    · rw [hsl]; simp [hI.stkl]
  · simp only [h0, ↓reduceIte]
    have hm2 : pt ord[k] - 1 ∈ freeBlk pt ord[k] := by simp [freeBlk, h0]
    have hrn : pt ord[k] - 1 < n := hblk _ hvm _ hm2
    have hSr : (Tr (pt ord[k] - 1)).length ≤ (σ.arr (a + 1112)).length :=
      hS _ (List.mem_flatMap.2 ⟨_, hvm, hm2⟩)
    have e : (freeBlk pt ord[k]).flatMap Tr = Tr ord[k] ++ Tr (pt ord[k] - 1) := by
      rw [flatMap_freeBlk]; simp [h0]
    simp only [h0, ↓reduceIte] at hmono
    have tC : τ.arr (a + 1110) = CHL := by
      rw [K1.arr _ (by rintro (h | h) <;> omega), hCH]
    have tE : τ.arr (a + 1111) = ENL := by
      rw [K1.arr _ (by rintro (h | h) <;> omega), hEN]
    have tO : (τ.arr (a + 1036)).length = (σ.arr (a + 1036)).length := by
      rw [hl]; simp [hI.outl]
    have tS : (τ.arr (a + 1112)).length = (σ.arr (a + 1112)).length := by
      rw [hsl]; simp [hI.stkl]
    have tL : τ.live = σ.live := by rw [hlv]; simp [hI.live]
    refine ⟨by omega, (wp_length_keep (dfsProg_wp (T := t + 3330) (one := t + 4)
      (CH := a + 1110) (EN := a + 1111) (STK := a + 1112) (OUT := a + 1036) (K := K) (Tr := Tr)
      (D := (· < n)) (L := CHL) (E := ENL) (A := freeOutPref ord pt Tr k ++ Tr ord[k])
      (r := pt ord[k] - 1) hK (fun v hv => hTr v hv) hrn (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inl (by omega)) (by simp [e4]) (by simp [tC]) (by simp [tE])
      (by simp) (by simpa using hp) (by simpa using hA) (by simp [tO]; omega)
      (by simp [tS]; exact hSr) (by simp [tO, tS]; omega)) (by simp [tL, hSl]) hnp).mono ?_⟩
    rintro c' τ' ⟨⟨hc', hp', hA', hl', hK'', hlv', -⟩, hsl'⟩
    have hP1 : freeOutPref ord pt Tr (k + 1) =
        freeOutPref ord pt Tr k ++ Tr ord[k] ++ Tr (pt ord[k] - 1) := by
      rw [hpre, e, List.append_assoc]
    refine ⟨by rw [e, List.length_append]; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hP1]; simp only [List.length_append] at hp' ⊢; omega
    · rw [hP1]; simpa only [List.length_append] using hA'
    · rw [hl']; simp [tO]
    · rw [hsl']; simp [tS]
    · exact (K1.setVar ⟨by omega, by omega⟩ _).trans
        (hK''.mono (fun x hx => ⟨by omega, by omega⟩) fun B hB => hB.symm)
    · rw [hlv']; simp [tL]

/-- The output phase: its cost and its result. -/
theorem freeOut_core {K Tr : ℕ → List ℕ} {CHL ENL ord : List ℕ} {nT : ℕ} {pt : ℕ → ℕ}
    (h1 : σ.var (t + 4) = 1) (hT : σ.var (t + 3204) = nT)
    (hnT : nT ≤ ord.length) (hnTn : nT ≤ n) (hORD : σ.arr (a + 1109) = ord)
    (hPT : σ.arr (a + 1106) = tab n pt)
    (hblk : ∀ v ∈ ord.take nT, ∀ u ∈ freeBlk pt v, u < n)
    (hK : ChildTab K CHL ENL (· < n)) (hCH : σ.arr (a + 1110) = CHL)
    (hEN : σ.arr (a + 1111) = ENL) (hTr : ∀ v < n, Tr v = v :: (K v).flatMap Tr)
    (hO : (freeOutPref ord pt Tr nT).length ≤ (σ.arr (a + 1036)).length)
    (hS : ∀ v ∈ (ord.take nT).flatMap (freeBlk pt), (Tr v).length ≤ (σ.arr (a + 1112)).length)
    (hSl : a + 1112 ∈ σ.live)
    (hw : CHL.length + ENL.length + (σ.arr (a + 1036)).length + (σ.arr (a + 1112)).length +
      n + 1 < 2 ^ w) :
    WP w (freeOutPhase t a) (fun c τ =>
      c ≤ 16 * (freeOutPref ord pt Tr nT).length + 30 * nT + 10 ∧
      (τ.arr (a + 1036)).take (freeOutPref ord pt Tr nT).length = freeOutPref ord pt Tr nT ∧
      (τ.arr (a + 1036)).length = (σ.arr (a + 1036)).length) σ := by
  unfold freeOutPhase
  rw [wp_seq, wp_const]
  refine ⟨by omega, ?_⟩
  refine forLoop_wp nT (OutInv t a ord pt Tr σ)
    (fun k => 16 * ((freeBlk pt (ord.getD k 0)).flatMap Tr).length + 12) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by simp [freeOutBody, dfsProg, popRound, pushRound, Stmt.Assigns])
    (by simp [freeOutBody, dfsProg, popRound, pushRound, Stmt.Assigns])
    (by simp [freeOutBody, dfsProg, popRound, pushRound, Stmt.Assigns]) (by simp [hT])
    (by simp [h1]) (by omega)
    (fun k ρ v h => h.setVar ⟨le_refl _, by omega⟩ (by omega) v)
    (fun k ρ v h => h.setVar ⟨by omega, by omega⟩ (by omega) v)
    ⟨by simp [freeOutPref], by simp [freeOutPref], by simp, by simp,
      (Keeps.refl σ).setVar ⟨by omega, by omega⟩ 0, by simp⟩
    (fun k ρ hk hI hi _ _ => outBody_free_wp h1 hnT hORD hPT hblk hK hCH hEN hTr hO hS hw hSl
      hk hI hi) ?_
  rintro c τ hc hI - - - -
  have hs : ∑ k ∈ Finset.range nT, (16 * ((freeBlk pt (ord.getD k 0)).flatMap Tr).length + 12
      + 3) = 16 * (freeOutPref ord pt Tr nT).length + 15 * nT := by
    rw [length_freeOutPref nT hnT, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp
    ring
  exact ⟨by omega, hI.out, hI.outl⟩

end FreePasses

open FreePasses

variable {n t a : ℕ} {σ : HState}

/-- **[machine] The output**: the centres of the trees of the first `nT` vertices of `ord`, each
followed by its traversal. -/
theorem freeOutPhase_wp {K Tr : ℕ → List ℕ} {CHL ENL ord : List ℕ} {nT : ℕ} {pt : ℕ → ℕ}
    (hn : σ.var t = n) (h1 : σ.var (t + 4) = 1) (hT : σ.var (t + 3204) = nT)
    (hnT : nT ≤ ord.length) (hnTn : nT ≤ n) (hORD : σ.arr (a + 1109) = ord)
    (hPT : σ.arr (a + 1106) = tab n pt)
    (hblk : ∀ v ∈ ord.take nT, ∀ u ∈ freeBlk pt v, u < n)
    (hK : ChildTab K CHL ENL (· < n)) (hCH : σ.arr (a + 1110) = CHL)
    (hEN : σ.arr (a + 1111) = ENL) (hTr : ∀ v < n, Tr v = v :: (K v).flatMap Tr)
    (hO : (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length ≤
      (σ.arr (a + 1036)).length)
    (hS : ∀ v ∈ (ord.take nT).flatMap (freeBlk pt), (Tr v).length ≤ (σ.arr (a + 1112)).length)
    (hSl : a + 1112 ∈ σ.live)
    (hw : CHL.length + ENL.length + (σ.arr (a + 1036)).length + (σ.arr (a + 1112)).length +
      n + 1 < 2 ^ w) :
    WP w (freeOutPhase t a) (fun c τ =>
      c ≤ 16 * (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length + 30 * nT + 10 ∧
      (τ.arr (a + 1036)).take (((ord.take nT).flatMap (freeBlk pt)).flatMap Tr).length =
        ((ord.take nT).flatMap (freeBlk pt)).flatMap Tr ∧
      (τ.arr (a + 1036)).length = (σ.arr (a + 1036)).length ∧
      Keeps (freeOutV t) (fun B => B = a + 1036 ∨ B = a + 1112) σ τ ∧
      τ.live = σ.live ∧ τ.used = σ.used) σ := by
  have _ := hn
  obtain ⟨-, -, -, -, -, -, ⟨r, p, m, u⟩⟩ := freePhases_syn (t := t) (a := a)
  refine (wp_keeps (FreePasses.freeOut_core (n := n) h1 hT hnT hnTn hORD hPT hblk hK hCH hEN hTr
    hO hS hSl hw) (fun x hx => freeOutPhase_assigns hx) (fun B hB => freeOutPhase_writes hB) r
    p m u).mono ?_
  rintro c τ ⟨⟨hc, v1, v2⟩, hk, hl, hu⟩
  exact ⟨hc, v1, v2, hk, hl, hu⟩

end GraphLinear.KernelMachine
