import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.Functional
import GraphLinear.KernelMachine.Scatter

/-!
# The kernel procedure on the machine: the branch list

The stage `positions` writes the branch list (`kernel prop::completion` step 4): the named
vertices in the order of their colours, then the ambiguous vertices in the order of the local
canonization. Its program `positionsP` allocates the array `1030` of the positions (`n` cells)
and the array `1031` of the branch list (`#named + u` cells), copies the named list `1019` to the
front of `1031`, writes the ambiguous vertex of index `i` (the entry `i` of `1020`) at the
position `#named + λ(i)` for the labels `λ` of the local canonization (array `1029`), and
inverts the branch list into `1030`, in at most `14 n + 12` operations (`positions_spec`).
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Decomp HEGraph Kernel Routines Scatter

namespace Positions

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
  (loc : ∀ k : ℕ, Coloured k → Equiv.Perm (Fin k)) (ℓ : ℕ)

/-- The entry `j` of the branch list as a number (`0` beyond its end). -/
noncomputable def bnum (j : ℕ) : ℕ := ((branchList G loc ℓ).map (vnum G))[j]?.getD 0

/-- The position of a vertex in the branch list as a table entry (`0` off the kernel). -/
noncomputable def bpos (v : ℕ) : ℕ :=
  (ktab G fun x => (branchList G loc ℓ).idxOf x)[v]?.getD 0

theorem length_branchList :
    (branchList G loc ℓ).length = (namedList G ℓ).length + numAmbiguous G ℓ := by
  simp [branchList, qOrder]

theorem length_branchList_le : (branchList G loc ℓ).length ≤ n :=
  (branchList_nodup G loc ℓ).1.length_le_card.trans
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin n).le)

theorem named_eq_tab :
    (namedList G ℓ).map (vnum G) = tab (namedList G ℓ).length (bnum G loc ℓ) := by
  refine List.ext_getElem (by simp) fun j h1 _ => ?_
  rw [List.length_map] at h1
  have h1' : j < ((namedList G ℓ).map (vnum G)).length := by simpa using h1
  simp [tab, bnum, branchList, List.getElem?_append_left h1', h1]

theorem klist_eq_tab : klist G (ambiguousSet G ℓ) = tab (numAmbiguous G ℓ)
    (fun i => if h : i < numAmbiguous G ℓ then vnum G (qEnum G ℓ ⟨i, h⟩) else 0) := by
  refine List.ext_getElem (by simp [klist, numAmbiguous]) fun i h1 h2 => ?_
  rw [length_tab] at h2
  simp [klist, tab, h2, qEnum]
  rfl

theorem permWords_eq_tab {u : ℕ} (π : Equiv.Perm (Fin u)) :
    permWords π = tab u (fun i => if h : i < u then (π ⟨i, h⟩ : ℕ) else 0) := by
  refine List.ext_getElem (by simp [permWords]) fun i h1 h2 => ?_
  rw [length_tab] at h2
  simp [permWords, tab, h2]

theorem bnum_qpos (i : ℕ) (h : i < numAmbiguous G ℓ) :
    bnum G loc ℓ ((namedList G ℓ).length + (loc _ (qInst G ℓ) ⟨i, h⟩ : ℕ)) =
      vnum G (qEnum G ℓ ⟨i, h⟩) := by
  simp [bnum, branchList, qOrder]

theorem bnum_lt {j : ℕ} (hj : j < (branchList G loc ℓ).length) : bnum G loc ℓ j < n := by
  simp only [bnum, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, vnum]
  exact ((branchList G loc ℓ)[j]).1.2

theorem bpos_bnum {j : ℕ} (hj : j < (branchList G loc ℓ).length) :
    bpos G loc ℓ (bnum G loc ℓ j) = j := by
  have hv : bnum G loc ℓ j = ((branchList G loc ℓ)[j]).1.val := by
    simp [bnum, List.getElem?_eq_getElem hj, vnum]
  rw [bpos, hv, ktab, List.getElem?_ofFn]
  simp only [Fin.is_lt, ↓reduceDIte, Option.getD_some, Fin.eta, onKernel,
    (branchList G loc ℓ)[j].2, Option.getD_some]
  exact (branchList_nodup G loc ℓ).1.idxOf_getElem j hj

theorem ktab_eq_tab : ktab G (fun x => (branchList G loc ℓ).idxOf x) =
    tab n (fun v => if v ∈ (range (branchList G loc ℓ).length).image (bnum G loc ℓ)
      then bpos G loc ℓ v else 0) := by
  rw [eq_tab (show (ktab G fun x => (branchList G loc ℓ).idxOf x).length = n by simp [ktab])]
  refine tab_congr fun v hv => ?_
  split_ifs with hm
  · rfl
  · change bpos G loc ℓ v = 0
    by_contra hne
    have hk : (coreHE G).Kept ⟨v, hv⟩ := by
      by_contra hk
      apply hne
      simp [bpos, ktab, hv, onKernel, hk]
    have hmem := (branchList_nodup G loc ℓ).2 ⟨⟨v, hv⟩, hk⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hmem
    apply hm
    refine mem_image.2 ⟨j, mem_range.2 hj, ?_⟩
    simp [bnum, List.getElem?_eq_getElem hj, e, vnum]

theorem branch_eq_tab :
    tab (branchList G loc ℓ).length (fun j =>
      if j ∈ (range (numAmbiguous G ℓ)).image (fun i => (namedList G ℓ).length +
        (if h : i < numAmbiguous G ℓ then (loc _ (qInst G ℓ) ⟨i, h⟩ : ℕ) else 0))
      then bnum G loc ℓ j else if j < (namedList G ℓ).length then bnum G loc ℓ j else 0) =
    tab (branchList G loc ℓ).length (bnum G loc ℓ) := by
  refine tab_congr fun j hj => ?_
  rw [length_branchList] at hj
  split_ifs with hm hn
  · rfl
  · rfl
  · exfalso
    apply hm
    have hlt : j - (namedList G ℓ).length < numAmbiguous G ℓ := by omega
    refine mem_image.2 ⟨((loc _ (qInst G ℓ)).symm ⟨_, hlt⟩ : ℕ), mem_range.2 (Fin.is_lt _), ?_⟩
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    omega

end Positions

open Positions

/-- The program of the stage `positions`: the variable `2702` receives the length of the branch
list; the loops use the counter `2700`, the flag `2701` and the temporaries `2703`, `2704`. -/
def positionsP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .add (t + 2702) (t + 1802) (t + 1800)) <|
    .scope (a + 1030) t <| .scope (a + 1031) (t + 2702) <|
    .seq (forLoop (t + 2700) (t + 1802) (t + 2701) (t + 4)
      (copyBody (t + 2700) (t + 2703) (a + 1019) (a + 1031))) <|
    .seq (forLoop (t + 2700) (t + 1800) (t + 2701) (t + 4)
      (scatterBody (t + 2700) (t + 2703) (t + 2704) (t + 1802) (a + 1020) (a + 1029)
        (a + 1031))) <|
    .seq (forLoop (t + 2700) (t + 2702) (t + 2701) (t + 4)
      (invertBody (t + 2700) (t + 2703) (a + 1031) (a + 1030))) k

/-- The contract of the stage `positions`. -/
theorem positions_spec (R : Procs) (hR : R.positions = positionsP) :
    StageSpec (fun G _ es ℓ loc t a => positions G es ℓ loc R t a)
      fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes _ hw _ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, -⟩ := hp
  have h19 : σ.arr (a + 1019) = (namedList G ℓ).map (vnum G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [positions, positionsShape])
  have h20 : σ.arr (a + 1020) = klist G (ambiguousSet G ℓ) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [positions, positionsShape])
  have h29 : σ.arr (a + 1029) = permWords (loc _ (qInst G ℓ)) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [positions, positionsShape])
  have hn : σ.var t = n :=
    hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [positions, positionsShape])
  have h1 : σ.var (t + 4) = 1 :=
    hH.var_eq (x := 4) (by unfold VL; mem_tac) (by simp [positions, positionsShape])
  have hu : σ.var (t + 1800) = numAmbiguous G ℓ :=
    hH.var_eq (x := 1800) (by unfold VL; mem_tac) (by simp [positions, positionsShape])
  have hnn : σ.var (t + 1802) = (namedList G ℓ).length :=
    hH.var_eq (x := 1802) (by unfold VL; mem_tac) (by simp [positions, positionsShape])
  have d30 : a + 1030 ∉ σ.live :=
    hdead _ ⟨1030, Or.inr (by simp [positions, positionsShape]), rfl⟩
  have d31 : a + 1031 ∉ σ.live :=
    hdead _ ⟨1031, Or.inr (by simp [positions, positionsShape]), rfl⟩
  have hcap' : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  have hBl := length_branchList G loc ℓ
  have hBn := length_branchList_le G loc ℓ
  change WP w (R.positions t a k) _ σ
  rw [hR, positionsP, wp_seq, wp_alu]
  simp only [AluOp.eval, hnn, hu]
  refine ⟨by omega, ?_⟩
  set nn := (namedList G ℓ).length with hnn_def
  set u := numAmbiguous G ℓ with hu_def
  set B := (branchList G loc ℓ).length with hB_def
  set σ0 := σ.setVar (t + 2702) (nn + u) with hσ0
  have e0 : σ0.var t = n := by simp [hσ0, hn]
  have e2 : σ0.var (t + 2702) = nn + u := by simp [hσ0]
  have l0 : σ0.live = σ.live := rfl
  have u0 : σ0.used = σ.used := rfl
  rw [wp_scope, e0]
  refine ⟨by rw [l0]; exact d30, by omega, ?_⟩
  rw [wp_scope, HState.alloc_var, e2, HState.used_alloc _ (by rw [l0]; exact d30)]
  refine ⟨by simp [l0, d31], by omega, ?_⟩
  set ρ0 := (σ0.alloc (a + 1030) n).alloc (a + 1031) (nn + u) with hρ0
  have hw0 : n + 1 < 2 ^ w := by omega
  have r1802 : ρ0.var (t + 1802) = nn := by simp [hρ0, hσ0, hnn]
  have r1800 : ρ0.var (t + 1800) = u := by simp [hρ0, hσ0, hu]
  have r4 : ρ0.var (t + 4) = 1 := by simp [hρ0, hσ0, h1]
  have r2702 : ρ0.var (t + 2702) = B := by simp [hρ0, hσ0, hBl]
  have r19 : ρ0.arr (a + 1019) = tab nn (bnum G loc ℓ) := by
    simp [hρ0, hσ0, h19, named_eq_tab G loc ℓ]
    rfl
  have r20 : ρ0.arr (a + 1020) = tab u
      (fun i => if h : i < u then vnum G (qEnum G ℓ ⟨i, h⟩) else 0) := by
    simp [hρ0, hσ0, h20, klist_eq_tab]
    rfl
  have r29 : ρ0.arr (a + 1029) = tab u
      (fun i => if h : i < u then (loc _ (qInst G ℓ) ⟨i, h⟩ : ℕ) else 0) := by
    simp [hρ0, hσ0, h29, permWords_eq_tab]
    rfl
  have r31 : ρ0.arr (a + 1031) = tab (nn + u) (fun _ => 0) := by
    simp [hρ0, replicate_eq_tab]
  have r30 : ρ0.arr (a + 1030) = tab n (fun _ => 0) := by
    simp [hρ0, replicate_eq_tab]
  rw [wp_seq]
  refine (copyLoop_wp (i := t + 2700) (lim := t + 1802) (fl := t + 2701) (one := t + 4)
    (x := t + 2703) (S := a + 1019) (D := a + 1031) (N := nn) (B := nn + u)
    (s := bnum G loc ℓ) (g := fun _ => 0) (by simp) (by omega) r1802 r4 r19 r31
    (by omega) (by omega)).mono fun c1 ρ1 ⟨hc1, hD1, hK1, hl1, hu1⟩ => ?_
  have hπ : ∀ i (h : i < u), (loc _ (qInst G ℓ) ⟨i, h⟩ : ℕ) < u := fun i h => Fin.is_lt _
  rw [wp_seq]
  refine (scatterLoop_wp (i := t + 2700) (lim := t + 1800) (fl := t + 2701) (one := t + 4)
    (x := t + 2703) (p := t + 2704) (off := t + 1802) (S := a + 1020) (P := a + 1029)
    (D := a + 1031) (N := u) (B := nn + u) (o := nn)
    (s := fun i => if h : i < u then vnum G (qEnum G ℓ ⟨i, h⟩) else 0)
    (q := fun i => if h : i < u then (loc _ (qInst G ℓ) ⟨i, h⟩ : ℕ) else 0)
    (g := fun j => if j < nn then bnum G loc ℓ j else 0) (g' := bnum G loc ℓ)
    (by simp) (by omega) (by omega)
    ((hK1.var _ (by omega)).trans r1800) ((hK1.var _ (by omega)).trans r4)
    ((hK1.var _ (by omega)).trans r1802) ((hK1.arr _ (by simp)).trans r20)
    ((hK1.arr _ (by simp)).trans r29) hD1 (fun i hi => by simp [hi, hπ]) (fun i hi => by
      simp only [hi, ↓reduceDIte]; exact bnum_qpos G loc ℓ i hi) (by omega)
    (by omega)).mono fun c2 ρ2 ⟨hc2, hD2, hK2, hl2, hu2⟩ => ?_
  have hD2' : ρ2.arr (a + 1031) = tab B (bnum G loc ℓ) := by
    have e := branch_eq_tab G loc ℓ
    rw [length_branchList] at e
    rw [hD2, hBl]
    exact e
  rw [wp_seq]
  refine (invertLoop_wp (i := t + 2700) (lim := t + 2702) (fl := t + 2701) (one := t + 4)
    (x := t + 2703) (S := a + 1031) (D := a + 1030) (N := B) (B := n) (s := bnum G loc ℓ)
    (g := fun _ => 0) (h := bpos G loc ℓ) (by simp) (by omega)
    ((hK2.var _ (by omega)).trans ((hK1.var _ (by omega)).trans r2702))
    ((hK2.var _ (by omega)).trans ((hK1.var _ (by omega)).trans r4)) hD2'
    ((hK2.arr _ (by simp)).trans ((hK1.arr _ (by simp)).trans r30))
    (fun j hj => bnum_lt G loc ℓ hj) (fun j hj => bpos_bnum G loc ℓ hj)
    (by omega)).mono fun c3 ρ3 ⟨hc3, hD3, hK3, hl3, hu3⟩ => ?_
  have hD3' : ρ3.arr (a + 1030) = ktab G fun x => (branchList G loc ℓ).idxOf x := by
    rw [hD3, ktab_eq_tab]
  have hD31 : ρ3.arr (a + 1031) = (branchList G loc ℓ).map (vnum G) := by
    rw [hK3.arr _ (by omega), hD2']
    exact (eq_tab (List.length_map _)).symm
  have kv : ∀ x, ¬ win t 2700 2720 x → ρ3.var x = σ.var x := fun x hx => by
    simp only [win] at hx
    rw [hK3.var _ (by omega), hK2.var _ (by omega), hK1.var _ (by omega)]
    simp [hρ0, hσ0, show x ≠ t + 2702 by omega]
  have ka : ∀ B, B ≠ a + 1030 → B ≠ a + 1031 → ρ3.arr B = σ.arr B := fun B h0 h1 => by
    rw [hK3.arr _ h0, hK2.arr _ h1, hK1.arr _ h1]
    simp [hρ0, hσ0, h0, h1]
  have hl : ρ3.live = [a + 1031, a + 1030] ++ σ.live := by
    rw [hl3, hl2, hl1]
    rfl
  have hus : ρ3.used = σ.used + (n + B) := by
    rw [hu3, hu2, hu1, hρ0, HState.used_alloc _ (by simp [l0, d31]),
      HState.used_alloc _ (by rw [l0]; exact d30), u0, hBl]
    omega
  refine (hk (fun h => h) ρ3 ⟨⟨fun p hp hi => ?_, fun p hp hx => ?_⟩, ?_, ?_⟩).mono
    fun c τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1030 ∨ p.1 = 1031 := by simpa [positions, positionsShape] using hi
    rcases hi' with hi' | hi'
    · have hq : is 1030 (ktab G fun x => (branchList G loc ℓ).idxOf x) ∈ FL G es ℓ loc :=
        mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
      exact hD3'
    · have hq : is 1031 ((branchList G loc ℓ).map (vnum G)) ∈ FL G es ℓ loc :=
        mem_FLK (by unfold FLK; mem_tac)
      obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp hq hi'
      exact hD31
  · simp [positions, positionsShape] at hx
  · rw [hK3.inp, hK2.inp, hK1.inp]
    simp [hρ0, hσ0]
  · have ho : ρ3.out = σ.out := by
      rw [hK3.out, hK2.out, hK1.out]
      simp [hρ0, hσ0]
    have ht : ρ3.tape = σ.tape := by
      rw [hK3.tape, hK2.tape, hK1.tape]
      simp [hρ0, hσ0]
    have hh : ρ3.head = σ.head := by
      rw [hK3.head, hK2.head, hK1.head]
      simp [hρ0, hσ0]
    exact ⟨kv, fun B hB => ka B (fun h => hB ⟨1030, Or.inr (by simp [positions, positionsShape]),
      h⟩) (fun h => hB ⟨1031, Or.inr (by simp [positions, positionsShape]), h⟩), hl, hus, ho, ht,
      hh⟩
  · change _ ≤ 40 * (n + es.length + 1) + c
    omega

end GraphLinear.KernelMachine
