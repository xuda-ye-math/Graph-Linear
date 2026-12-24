import GraphLinear.KernelMachine.Contracts
import GraphLinear.KernelMachine.EmitMath

/-!
# The kernel procedure on the machine: the labelling

The program `emitP` of the stage `emit` sets the variables of its window (`t + 3540` zero, the
position `t + 3510` zero, `t + 3541` half the number of kernel arcs, which is the length of the
path list), allocates the array of the labels `a + 1037` and writes the labels of the traversal
of the kernel procedure (`Emit.body`), then runs its continuation.

`emit_spec_of`: the stage meets its contract, given the two statements about the traversals of
the decorated trees (`isCanonTrav_trav`: `trav` is a canonical traversal) and about the path list
(`isPathList_pathList`: the sorted representing arcs form an admissible path list), which are
taken as hypotheses. The traversal is then a traversal of the kernel procedure
(`isKernelTrav_emit`) that lists every vertex once (`Kernel.IsRestoration.nodup_mem`), and the
array holds the words of the labelling read off it, which is an output of the procedure.
-/

namespace GraphLinear.KernelMachine

open Finset Machine Input Structured Structured.Incidence Decomp HEGraph Kernel Routines Emit

/-- The program of the stage `emit`. -/
def emitP (t a : ℕ) (k : Stmt) : Stmt :=
  .seq (.const (t + 3540) 0) <| .seq (.const (t + 3510) 0) <| .seq (.const (t + 3542) 2) <|
  .seq (.alu .div (t + 3541) (t + 1000) (t + 3542)) <|
  .scope (a + 1037) t <| .seq (body t a) k

namespace Emit

variable {n : ℕ} {G : Graph n} [DecidableRel G.Adj]

/-- The internal vertices read through the path list. -/
theorem pathInts_length {R : ℕ → List ℕ} (hG : Peel.IsRowsOf G R) (P : List (KHalf G)) :
    ((P.map (arcIdx G R)).map fun p => (ints G R).getD p []).flatten.length =
      (P.map (interior G)).flatten.length := by
  rw [List.map_map, List.length_flatten, List.length_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp_apply, ints_getD_arcIdx G hG h, List.length_map]

omit [DecidableRel G.Adj] in
/-- A block of the output has one entry for every vertex of its part. -/
theorem IsPartBlock.length_eq {rel : ∀ k : ℕ, Forest.MGraph k → Equiv.Perm (Fin k) → Prop}
    {S : Finset (Fin n)} {L : List (Fin n)} (h : IsPartBlock G rel S L) : L.length = #S := by
  obtain ⟨hnd, hmem⟩ := h.nodup_mem
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [hmem]

end Emit

/-- **The contract of the stage `emit`**, for the statements of the canonical traversals of the
decorated trees and of the admissible path list. -/
theorem emit_spec_of
    (hT : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (v : Fin n),
      (decoForest G).IsCanonTrav v (trav (decoForest G) n v))
    (hP : ∀ {n : ℕ} (G : Graph n) [DecidableRel G.Adj] {R : ℕ → List ℕ}, Peel.IsRowsOf G R →
      ∀ {B : List (KVert G)}, (B.Nodup ∧ ∀ x, x ∈ B) → IsPathList G B (pathList G R B))
    (R : Procs) (hR : R.emit = emitP) :
    StageSpec (fun _ _ es _ _ t a => emit es R t a) fun G _ ℓ => KernelAccepts G ℓ := by
  intro n G _ es ℓ U loc t a w hes hacc hw hℓ k kN Q σ hQ hp hN hk
  obtain ⟨hH, hdead, hcap, hT', hh⟩ := hp
  -- the facts read by the stage
  have hn : σ.var t = n := hH.var_eq (x := 0) (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have h1 : σ.var (t + 4) = 1 := hH.var_eq (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have hA : σ.var (t + 1000) = (arcs G (rows es)).length :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have hNB : σ.var (t + 1001) = #(branchSet G) :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have hNC : σ.var (t + 2900) = #(cycPart G) :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have hND : σ.var (t + 3200) = #(freePart G) :=
    hH.var_eq (by unfold VL; mem_tac) (by simp [emit, emitShape])
  have a08 : σ.arr (a + 1008) =
      tab ((arcs G (rows es)).length + 1) (offs (ints G (rows es))) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have a09 : σ.arr (a + 1009) = (ints G (rows es)).flatten :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have a31 : σ.arr (a + 1031) = (branchList G loc ℓ).map (vnum G) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have a32 : σ.arr (a + 1032) = tab (n + 1) (offs (trs G)) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have a33 : σ.arr (a + 1033) = (trs G).flatten :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have a34 : σ.arr (a + 1034) =
      (pathList G (rows es) (branchList G loc ℓ)).map (arcIdx G (rows es)) :=
    hH.arr_eq (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  obtain ⟨Lc, hLc, a35⟩ := hH.1 (1035, fun l => ∃ L, IsPartBlock G
    (fun _ => Necklace.Necklaces.canonRel) (cycPart G) L ∧ l = L.map Fin.val)
    (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  obtain ⟨Lf, hLf, a36⟩ := hH.1 (1036, fun l => ∃ L, IsPartBlock G
    (fun _ => Forest.freeForestCanonRel) (freePart G) L ∧ l = L.map Fin.val)
    (mem_FLK (by unfold FLK; mem_tac)) (by simp [emit, emitShape])
  have hres : a + 1037 ∉ σ.live := hdead _ ⟨1037, Or.inr (by simp [emit, emitShape]), rfl⟩
  -- the traversal and the labelling
  have hG : Peel.IsRowsOf G (rows es) := Peel.isRowsOf_row_half hes
  have hB := branchList_nodup G loc ℓ
  have hPl : IsPathList G (branchList G loc ℓ) (pathList G (rows es) (branchList G loc ℓ)) :=
    hP G hG hB
  have hTc : ∀ v ∈ core G, (decoForest G).IsCanonTrav v (trav (decoForest G) n v) :=
    fun v _ => hT G v
  have hKT := isKernelTrav_emit G loc ℓ hTc hPl hLc hLf
  have hRes : IsRestoration G (branchList G loc ℓ) _ := ⟨_, _, Lc, Lf, hTc, hPl, hLc, hLf, rfl⟩
  obtain ⟨hnd, hall⟩ := hRes.nodup_mem hB
  obtain ⟨π, hπ⟩ := Forest.exists_travLabels hnd hall
  have hrel : kernelRel (lcOf loc) ℓ G π := (kernelRel_iff _ _ G π).2 ⟨hacc, _, hKT, hπ⟩
  have htrav := travOf_eq G hG (branchList G loc ℓ) (pathList G (rows es) (branchList G loc ℓ))
    Lc Lf
  have hlab := tab_labOf_eq_permWords hnd hπ
  rw [← htrav] at hlab
  have hlen := hnd.length_le_card
  rw [Fintype.card_fin, ← List.length_map (f := Fin.val), ← htrav] at hlen
  -- the sizes
  have hlenB : (branchList G loc ℓ).length = #(branchSet G) := length_branchList G loc ℓ
  have hBle : #(branchSet G) ≤ n := by simpa using Finset.card_le_univ (branchSet G)
  have hPlen := two_mul_length_pathList hG hPl
  have hAle := length_arcs_le G es
  have hIle := ints_flatten_le hG hPl
  have hTle := trs_flatten_le G hTc
  have hPI := pathInteriors_length_le hPl
  have hPI' := pathInts_length hG (pathList G (rows es) (branchList G loc ℓ))
  have hLcl := Emit.IsPartBlock.length_eq hLc
  have hLfl := Emit.IsPartBlock.length_eq hLf
  -- the program
  show WP w (R.emit t a k) (fun c τ' => Q c τ'.out) σ
  rw [hR]
  wp_simp [emitP, hn, hA]
  have hcap' : σ.used + 512 * (n + es.length + 1) < 2 ^ w := hcap
  refine ⟨by omega, by omega, hres, by omega, ?_⟩
  set σ₁ := (((σ.setVar (t + 3540) 0).setVar (t + 3510) 0).setVar (t + 3542) 2).setVar (t + 3541)
    ((arcs G (rows es)).length / 2) |>.alloc (a + 1037) n with hσ₁
  refine (((body_wp (n := n) (A := (arcs G (rows es)).length) (W := 8 * (n + es.length + 1))
    (Bs := (branchList G loc ℓ).map (vnum G))
    (Ps := (pathList G (rows es) (branchList G loc ℓ)).map (arcIdx G (rows es)))
    (C := Lc.map Fin.val) (D := Lf.map Fin.val) (ls := trs G) (is := ints G (rows es))
    (by simp [hσ₁, h1]) (by simp [hσ₁]) (by simp [hσ₁])
    (by simp [hσ₁, hNB, hlenB]) (by simp [hσ₁]; omega) (by simp [hσ₁, hNC, hLcl])
    (by simp [hσ₁, hND, hLfl]) (by simp [hσ₁, a31]) (by simp [hσ₁, a34])
    (by simp [hσ₁, a35]) (by simp [hσ₁, a36])
    (fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact x.1.2)
    (fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact x.2)
    (fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact x.2)
    (fun p hp => by obtain ⟨h, -, rfl⟩ := List.mem_map.1 hp; exact arcIdx_lt G hG h)
    (length_ints G _) (fun l hl u hu => lt_of_mem_ints G hl hu) (by simp [hσ₁, a08])
    (by simp [hσ₁, a09]) (length_trs G) (fun l hl v hv => lt_of_mem_trs G hl hv)
    (by simp [hσ₁, a32]) (by simp [hσ₁, a33]) (by simp [hσ₁, replicate_eq_tab])
    (by simp only [List.length_map]; omega) (by omega)).frame').used_frame
    (fun B _ => by simp [body, seg, trees, paths, forLoop, Stmt.Pushes])).mono
    fun c τ ⟨⟨⟨hc, hA', hV', hB'⟩, hf⟩, hu⟩ => ?_
  have hsyn : ¬ (body t a).Reads ∧ ¬ (body t a).Prints ∧ ¬ (body t a).Moves := by
    simp [body, seg, trees, paths, forLoop, Stmt.Reads, Stmt.Prints, Stmt.Moves]
  refine (hk (fun h => h) τ ⟨⟨fun p hp hi => ?_, fun p _ hx => ?_⟩, ?_, ?_⟩).mono
    fun c' τ' hq => hQ _ _ _ ?_ (by simpa using hq)
  · have hi' : p.1 = 1037 := by simpa [emit, emitShape] using hi
    obtain rfl := eq_of_fst_eq (FL_nodup G es ℓ loc) hp mem_pi hi'
    exact ⟨π, hrel, hA'.trans hlab⟩
  · simp [emit, emitShape] at hx
  · rw [hf.inp hsyn.1]
    simp [hσ₁]
  · refine ⟨fun x hx => ?_, fun B hB => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : ¬ (t + 3500 ≤ x ∧ x < t + 3600) := hx
      rw [hV' x (by omega)]
      simp [hσ₁, show x ≠ t + 3540 by omega, show x ≠ t + 3510 by omega,
        show x ≠ t + 3542 by omega, show x ≠ t + 3541 by omega]
    · have hB37 : B ≠ a + 1037 := fun h =>
        hB ⟨1037, Or.inr (by simp [emit, emitShape]), h⟩
      rw [hB' B hB37]
      simp [hσ₁, hB37]
    · rw [hf.live]
      simp [hσ₁, emit, emitShape, Shape.new]
    · rw [hu, hσ₁, HState.used_alloc _ (by simpa using hres)]
      simp [emit]
    · rw [hf.out hsyn.2.1]
      simp [hσ₁]
    · rw [(hf.tape hsyn.2.2).1]
      simp [hσ₁]
    · rw [(hf.tape hsyn.2.2).2]
      simp [hσ₁]
  · rw [hPI'] at hc
    simp only [List.length_map] at hc
    change _ ≤ 100 * (n + es.length + 1) + c'
    omega

end GraphLinear.KernelMachine
