import GraphLinear.External.Hypotheses
import GraphLinear.KernelMachine.CycScan
import GraphLinear.KernelMachine.CycTrav
import GraphLinear.Routines.ListRankSpec
import GraphLinear.Structured.StageTests

/-!
# The block of the pure cycles as a function of the tables

The pure function that the stage `cycBlock` evaluates, and its correctness. Every cycle read by
the scan is turned to its canonical dihedral word of ranks: with the least starts `i` of a least
rotation of the word `w` and `j` of its reversal (`lrot`, the values of Shiloach's routine), the
reading is rotated by `i`, or reversed and rotated by `j`, whichever word is smaller
(`chooseRd`, `Necklace.dihedralMin_eq_min`). The readings are ordered by the shortlex ranks of
their words with a stable counting sort (`cycOrder`), and every cycle vertex is followed by the
traversal of its decorated tree (`cycOut`). The result is a block of the pure cycles
(`exists_isPartBlock_cycOut`), and its length is the number of vertices of the trees of the
decoration forest at the pure cycle vertices (`length_cycOut`).
-/

namespace GraphLinear.KernelMachine

open Finset Decomp Kernel Necklace Routines Structured

/-- The least start of a least rotation of a word (`0` for the empty word). -/
noncomputable def lrot (w : List ℕ) : ℕ := by
  classical exact if h : w ≠ [] then (External.exists_isLeastRotation h).choose else 0

theorem lrot_spec {w : List ℕ} (h : w ≠ []) : External.IsLeastRotation w (lrot w) := by
  unfold lrot
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (External.exists_isLeastRotation h).choose_spec

theorem lrot_eq {w : List ℕ} {s : ℕ} (h : External.IsLeastRotation w s) : lrot w = s :=
  (lrot_spec (List.ne_nil_of_length_pos (by have := h.1; omega))).unique h

theorem isLeastRotation_of_external {w : List ℕ} {s : ℕ} (h : External.IsLeastRotation w s) :
    Necklace.IsLeastRotation w s := by
  refine ⟨Or.inl h.1, fun j => ?_⟩
  rw [← List.rotate_mod w j]
  exact h.2.1 _ (Nat.mod_lt _ (by have := h.1; omega))

/-- The reading of a cycle that realizes its canonical dihedral word of the ranks `rk`. -/
noncomputable def chooseRd (rk : ℕ → ℕ) (c : List ℕ) : List ℕ :=
  if (c.map rk).rotate (lrot (c.map rk)) ≤ (c.map rk).reverse.rotate (lrot (c.map rk).reverse)
  then c.rotate (lrot (c.map rk)) else c.reverse.rotate (lrot (c.map rk).reverse)

/-- The indices of a family of words in nondecreasing order of their shortlex ranks (a stable
counting sort). -/
noncomputable def cycOrder (ws : List (List ℕ)) : List ℕ :=
  sortIdx (lsRank ws) ws.length ws.length

/-- The chosen readings in the order of their words. -/
noncomputable def cycSorted (rk : ℕ → ℕ) (cs : List (List ℕ)) : List (List ℕ) :=
  (cycOrder ((cs.map (chooseRd rk)).map (List.map rk))).map fun i =>
    (cs.map (chooseRd rk)).getD i []

/-- **The output of the stage `cycBlock`** as a function of the tables: the sorted chosen
readings, every vertex followed by its traversal `Tr`. -/
noncomputable def cycOut (R : ℕ → List ℕ) (cd kd rk : ℕ → ℕ) (N : ℕ) (Tr : ℕ → List ℕ) :
    List ℕ :=
  (cycSorted rk (cycScan R cd kd N)).flatMap fun c => c.flatMap Tr

namespace CycSpec

/-- A chosen reading realizes the canonical dihedral word. -/
theorem chooseRd_spec {n : ℕ} (rk : ℕ → ℕ) (f : Fin n → ℕ) {c : List (Fin n)}
    (hf : ∀ v ∈ c, rk v = f v) (hc : c ≠ []) :
    ∃ c' : List (Fin n), chooseRd rk (c.map Fin.val) = c'.map Fin.val ∧ DihedralEquiv c c' ∧
      dihedralMin (c'.map f) = c'.map f := by
  set w := c.map f
  have hw : (c.map Fin.val).map rk = w := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => hf v hv
  have hne : w ≠ [] := by simpa [w] using hc
  have hi := isLeastRotation_of_external (lrot_spec hne)
  have hj := isLeastRotation_of_external (lrot_spec (List.reverse_ne_nil_iff.2 hne))
  have hmin := dihedralMin_eq_min hi hj
  by_cases hle : w.rotate (lrot w) ≤ w.reverse.rotate (lrot w.reverse)
  · refine ⟨c.rotate (lrot w), ?_, ⟨_, Or.inl rfl⟩, ?_⟩
    · rw [chooseRd, hw, ite_eq_left hle, List.map_rotate]
    · rw [List.map_rotate, (dihedralMin_eq_iff _ _).2 ⟨lrot w, Or.inl rfl⟩ |>.symm, hmin,
        min_eq_left hle]
  · refine ⟨c.reverse.rotate (lrot w.reverse), ?_, ⟨_, Or.inr rfl⟩, ?_⟩
    · rw [chooseRd, hw, ite_eq_right hle, List.map_rotate, List.map_reverse]
    · rw [List.map_rotate, List.map_reverse,
        (dihedralMin_eq_iff _ _).2 ⟨lrot w.reverse, Or.inr rfl⟩ |>.symm, hmin,
        min_eq_right (le_of_not_ge hle)]

theorem flatMap_flatMap {α β : Type*} (f : α → List β) :
    ∀ cs : List (List α), cs.flatMap (fun c => c.flatMap f) = cs.flatten.flatMap f
  | [] => rfl
  | c :: cs => by simp [List.flatMap_append, flatMap_flatMap f cs]

end CycSpec

variable {n : ℕ} (G : Graph n) [DecidableRel G.Adj]

/-- The ranks of the decorated trees at the core vertices (the array `1022`). -/
noncomputable def coreRk : ℕ → ℕ := ext0 fun v => bit (v ∈ core G) * coreRank G v

theorem coreRk_eq {v : Fin n} (hv : v ∈ core G) : coreRk G v = coreRank G v := by
  simp [coreRk, ext0, bit, hv]

theorem coreRk_map {c : List (Fin n)} (hc : ∀ v ∈ c, v ∈ core G) :
    (c.map Fin.val).map (coreRk G) = c.map (coreRank G) := by
  rw [List.map_map]
  exact List.map_congr_left fun v hv => coreRk_eq G (hc v hv)

/-- **The sorted chosen readings are readings of the pure cycles** (`CycReadings`). -/
theorem exists_cycReadings {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    ∃ cs : List (List (Fin n)), CycReadings G cs ∧
      cycSorted (coreRk G) (cycScan R (ext0 (coreDeg G)) (ext0 (kind G)) n) =
        cs.map (List.map Fin.val) := by
  obtain ⟨csF, hcs, hnd, hmem, hc⟩ := cycScan_spec hR
  have hcore : ∀ c ∈ csF, ∀ v ∈ c, v ∈ core G := fun c hc' v hv =>
    ((hmem v).1 (List.mem_flatten.2 ⟨c, hc', hv⟩)).1
  obtain ⟨rsF, hrs⟩ := Forest.exists_forall₂ (R := fun (c c' : List (Fin n)) =>
      chooseRd (coreRk G) (c.map Fin.val) = c'.map Fin.val ∧ DihedralEquiv c c' ∧
        dihedralMin (c'.map (coreRank G)) = c'.map (coreRank G)) (l := csF) fun c hc' =>
    CycSpec.chooseRd_spec (coreRk G) (coreRank G) (fun v hv => coreRk_eq G (hcore c hc' v hv))
      (List.ne_nil_of_length_pos (by have := (hc c hc').2.1; omega))
  -- the chosen readings
  have hrs1 : (csF.map (List.map Fin.val)).map (chooseRd (coreRk G)) =
      rsF.map (List.map Fin.val) := by
    clear hcs hnd hmem hc hcore
    induction hrs with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h.1, ih]
  have hfp : rsF.flatten.Perm csF.flatten := by
    clear hcs hnd hmem hc hcore hrs1
    induction hrs with
    | nil => exact List.Perm.refl _
    | cons h _ ih => exact h.2.1.perm.append ih
  have hel : ∀ c' ∈ rsF, ∃ c ∈ csF, DihedralEquiv c c' ∧
      dihedralMin (c'.map (coreRank G)) = c'.map (coreRank G) := fun c' hc' => by
    obtain ⟨c, hc'', h⟩ := Forest.forall₂_exists_of_mem_right hrs hc'
    exact ⟨c, hc'', h.2⟩
  have hcore' : ∀ c' ∈ rsF, ∀ v ∈ c', v ∈ core G := fun c' hc' v hv => by
    obtain ⟨c, hcc, hd, -⟩ := hel c' hc'
    exact hcore c hcc v (hd.mem_iff.1 hv)
  -- the order
  set N := rsF.length
  set ws := (rsF.map (List.map Fin.val)).map (List.map (coreRk G))
  have hwsN : ws.length = N := by simp [ws, N]
  have hkey : ∀ i < N, lsRank ws i < N := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey (ws.getD j []))
      (l := List.range ws.length) (List.mem_range.2 (hwsN ▸ hi))
    exact lt_of_lt_of_eq this (by simp [hwsN])
  set ord := cycOrder ws
  have hord : ord.Perm (List.range N) := by
    have := sortIdx_perm (key := lsRank ws) (K := N) (N := N) hkey
    simpa [ord, cycOrder, hwsN] using this
  have hgetD : ∀ i, (rsF.map (List.map Fin.val)).getD i [] = (rsF.getD i []).map Fin.val :=
    fun i => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rsF[i]? <;> rfl
  have hword : ∀ i, ws.getD i [] = (rsF.getD i []).map (coreRank G) := fun i => by
    by_cases hi : i < N
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
      simp only [ws, List.getElem_map]
      exact coreRk_map G (hcore' _ (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl
  set cs := ord.map fun i => rsF.getD i []
  have hcsP : cs.Perm rsF := by
    have h1 := hord.map (fun i => rsF.getD i [])
    have h2 : (List.range N).map (fun i => rsF.getD i []) = rsF := by
      refine List.ext_getElem (by simp [N]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ h₂
    rwa [h2] at h1
  have hmemcs : ∀ c ∈ cs, c ∈ rsF := fun c hc' => hcsP.mem_iff.1 hc'
  refine ⟨cs, ⟨?_, fun v => ?_, fun c hc' => ?_, fun c hc' a ha b => ?_, fun c hc' => ?_, ?_⟩, ?_⟩
  · exact ((List.Perm.flatten hcsP).trans hfp).nodup_iff.2 hnd
  · rw [((List.Perm.flatten hcsP).trans hfp).mem_iff, hmem]
  · obtain ⟨c0, hc0, hd, -⟩ := hel c (hmemcs c hc')
    rw [hd.perm.length_eq]
    exact (hc c0 hc0).2.1
  · obtain ⟨c0, hc0, hd, -⟩ := hel c (hmemcs c hc')
    rw [cycAdj_of_dihedralEquiv hd]
    exact (hc c0 hc0).2.2 a (hd.mem_iff.1 ha) b
  · obtain ⟨-, -, -, h⟩ := hel c (hmemcs c hc')
    exact h
  · have hs := (pairwise_sortIdx (key := lsRank ws) (K := N) (N := N))
    have e : (cs.map fun c => Lists.shortlexKey (c.map (coreRank G))) =
        ord.map fun i => Lists.shortlexKey (ws.getD i []) := by
      simp only [cs, List.map_map, Function.comp_def, hword]
    rw [e, List.pairwise_map]
    have hs' : ord.Pairwise (ByKey (lsRank ws) (· < ·)) := by
      simpa [ord, cycOrder, hwsN] using hs
    refine hs'.imp_of_mem fun {x y} hx hy hxy => ?_
    have hxN := List.mem_range.1 (hord.mem_iff.1 hx)
    have hyN := List.mem_range.1 (hord.mem_iff.1 hy)
    have hle : lsRank ws x ≤ lsRank ws y := by
      rcases hxy with h | ⟨h, -⟩ <;> omega
    rw [← not_lt] at hle ⊢
    intro hlt
    exact hle ((rankBy_lt_iff (List.mem_range.2 (hwsN ▸ hyN))).2 hlt)
  · rw [cycSorted, hcs, hrs1]
    show (cycOrder ws).map (fun i => (rsF.map (List.map Fin.val)).getD i []) = _
    simp only [cs, List.map_map]
    exact List.map_congr_left fun i _ => hgetD i

/-- The output of the readings, as numbers. -/
theorem cycOut_eq {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    ∃ cs : List (List (Fin n)), CycReadings G cs ∧
      cycOut R (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G) =
        (cs.flatten.map Fin.val).flatMap (travOf G) := by
  obtain ⟨cs, hcs, he⟩ := exists_cycReadings G hR
  refine ⟨cs, hcs, ?_⟩
  rw [cycOut, he, CycSpec.flatMap_flatMap, List.map_flatten]

/-- **The output is a block of the pure cycles.** -/
theorem exists_isPartBlock_cycOut {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    ∃ L : List (Fin n), IsPartBlock G (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L ∧
      cycOut R (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G) = L.map Fin.val := by
  obtain ⟨cs, hcs, he⟩ := cycOut_eq G hR
  have htr : ∀ v : Fin n, ∃ τ : List (Fin n), v ∈ core G →
      τ.map Fin.val = travOf G v ∧ (decoForest G).IsCanonTrav v τ := fun v => by
    by_cases hv : v ∈ core G
    · obtain ⟨τ, h1, h2⟩ := exists_isCanonTrav_travOf G v (decoForest_parent_of_mem_core G hv)
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hv⟩
  choose tr htr using htr
  refine ⟨cs.flatMap fun c => c.flatMap tr,
    isPartBlock_of_readings G hcs fun v hv => (htr v hv).2, ?_⟩
  rw [he, CycSpec.flatMap_flatMap, List.flatMap_map, List.map_flatMap]
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun v hv => ?_)
  exact ((htr v ((hcs.mem v).1 hv).1).1).symm

/-- The output has one entry for every vertex of the part of the pure cycles. -/
theorem length_cycOut {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    (cycOut R (ext0 (coreDeg G)) (ext0 (kind G)) (coreRk G) n (travOf G)).length =
      #(cycPart G) := by
  obtain ⟨L, hL, he⟩ := exists_isPartBlock_cycOut G hR
  rw [he, List.length_map, hL.length_eq]

/-- The traversals of the vertices of kind `4` in increasing order have as many entries in all
as the part of the pure cycles has vertices (the count of the stage). -/
theorem length_cycCount {R : ℕ → List ℕ} (hR : Peel.IsRowsOf G R) :
    (((List.range n).filter fun v => ext0 (kind G) v = 4).flatMap (travOf G)).length =
      #(cycPart G) := by
  obtain ⟨cs, hcs, he⟩ := cycOut_eq G hR
  rw [← length_cycOut G hR, he]
  refine (List.Perm.flatMap_right _ ?_).length_eq
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    (hcs.nodup.map Fin.val_injective)).2 fun v => ?_
  rw [List.mem_filter, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨hv, h4⟩
    refine ⟨⟨v, hv⟩, (hcs.mem _).2 ((ext0_kind_eq_four_iff hv).1 (by simpa using h4)), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, by simpa using (ext0_kind_eq_four_iff u.2).2 ((hcs.mem u).1 hu)⟩

end GraphLinear.KernelMachine
