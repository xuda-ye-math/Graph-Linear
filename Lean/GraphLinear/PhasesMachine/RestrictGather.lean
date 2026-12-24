import GraphLinear.PhasesMachine.PieceSel

/-!
# Gathering by an index list, and the survivors

`gather v nv SEL A B` writes `B[j] := A[SEL[j]]` for `j < N` (`N` in `nv`; variables
`v + 1250, …, v + 1253`) (`gather_wp`). The restriction to the survivors (components
def::phases step 3) gathers the last colours and the active set through the list of the
survivors in increasing order; the dense ranks of the gathered colours are the compressed
colours `rankIn (S.image q) (q (emb b))` of the contract (`ofFn_rankIn_eq_tab`), and the
gathered active set is the filtered one (`map_getD_ofFn_orderEmb`).
-/

namespace GraphLinear.PhasesMachine

open Finset Blocks Structured Routines BlocksMachine Machine
open scoped Classical

/-- `B[j] := A[SEL[j]]` for `j < N`. -/
def gather (v nv SEL A B : ℕ) : Stmt :=
  forLoop (v + 1250) nv (v + 1251) (v + 204) <|
    .seq (.load (v + 1252) SEL (v + 1250)) <|
    .seq (.load (v + 1253) A (v + 1252)) (.store B (v + 1250) (v + 1253))

/-- **Gathering by an index list.** With the indices `L` a prefix of `SEL` (`N = |L|` in `nv`),
all below the length of `A`, the values `A[x]` for `x ∈ L` become a prefix of `B`, in at most
`6 N + 3` operations. -/
theorem gather_wp {w v nv SEL A B : ℕ} {L : List ℕ} {σ : HState} (hN : σ.var nv = L.length)
    (h1 : σ.var (v + 204) = 1) (hL : L <+: σ.arr SEL) (hA : ∀ x ∈ L, x < (σ.arr A).length)
    (hB : L.length ≤ (σ.arr B).length) (hBS : B ≠ SEL) (hBA : B ≠ A)
    (hnv : nv < v + 1250 ∨ v + 1254 ≤ nv) (hw : L.length + 1 < 2 ^ w) :
    WP w (gather v nv SEL A B) (fun k τ => k ≤ 6 * L.length + 3 ∧
      L.map (fun x => (σ.arr A)[x]?.getD 0) <+: τ.arr B ∧
      Fr (win v 1250 1254) (· = B) σ τ) σ := by
  refine forLoop_wp_const L.length (fun j ρ =>
      (L.take j).map (fun x => (σ.arr A)[x]?.getD 0) <+: ρ.arr B ∧
      Fr (win v 1250 1254) (· = B) σ ρ) 3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp [Stmt.Assigns]) (by simp [Stmt.Assigns]; omega)
    (by simp [Stmt.Assigns]) hN h1 hw ?_ ?_ ?_ ?_ ?_
  · rintro j ρ x ⟨a, f⟩
    exact ⟨a, f.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · rintro j ρ x ⟨a, f⟩
    exact ⟨a, f.trans (Fr.setVar _ (by simp only [win]; omega) _)⟩
  · exact ⟨by simp, Fr.refl σ⟩
  · rintro j ρ hj ⟨hp, hf⟩ hi hlim hone
    have aS : ρ.arr SEL = σ.arr SEL := hf.arr _ (Ne.symm hBS)
    have aA : ρ.arr A = σ.arr A := hf.arr _ (Ne.symm hBA)
    have lB : (ρ.arr B).length = (σ.arr B).length := hf.len _
    obtain ⟨l1, g1⟩ := PieceSel.getD_of_prefix hL hj
    have gL : L[j]?.getD 0 = L[j] := by simp [hj]
    rw [gL] at g1
    have hx := hA _ (List.getElem_mem hj)
    wp_simp [hi, aS, aA, g1]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
        List.map_singleton]
      exact SymPass.prefix_set hp (by simp; omega) (by omega)
    · refine PieceSel.fr_step hf (fun x hx => ?_) (fun C hC => ?_) (fun C => ?_) (by simp)
        (by simp) (by simp) (by simp) (by simp)
      · simp only [HState.setVar_apply, HState.setArr_var]
        split_ifs <;> first | rfl | (simp only [win] at hx; omega)
      · simp only [HState.setVar_arr, HState.setArr_arr, show C ≠ B from hC, ↓reduceIte]
      · simp only [HState.setVar_arr, HState.setArr_arr]
        by_cases h : C = B
        · simp [h]
        · simp [h]
  · rintro c ρ hc ⟨hp, hf⟩ - - - -
    rw [List.take_of_length_le le_rfl] at hp
    exact ⟨by omega, hp, hf⟩

variable {u : ℕ}

namespace RestrictGather

/-- The dense ranks of the gathered colours of `S` are the compressed colours ranked in the
colours of `S`. -/
theorem ofFn_rankIn_eq_tab (q : Fin u → ℕ) (S : Finset (Fin u)) :
    List.ofFn (fun b : Fin #S => Rank.rankIn (S.image q) (q (S.orderEmbOfFin rfl b))) =
      tab #S (rankBy (natCol (compressCol q S rfl)) (List.range #S)) := by
  rw [ofFn_eq_tab_natCol]
  refine tab_congr fun i hi => ?_
  have e : ((List.range #S).toFinset.image (natCol (compressCol q S rfl))) = S.image q := by
    ext y
    simp only [mem_image, List.mem_toFinset, List.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨S.orderEmbOfFin rfl ⟨a, ha⟩, S.orderEmbOfFin_mem rfl _, ?_⟩
      simp [natCol, ha, compressCol]
    · rintro ⟨x, hx, rfl⟩
      rw [← image_orderEmbOfFin_univ S rfl, mem_image] at hx
      obtain ⟨b, -, rfl⟩ := hx
      exact ⟨b, b.2, by simp [natCol, compressCol]⟩
  rw [rankBy, e]
  simp [natCol, hi, compressCol]

/-- The gathered active set is the active set filtered to `S`. -/
theorem map_getD_ofFn_orderEmb {o T : List ℕ} (S : Finset (Fin u)) (ho : o.length = u)
    (hT : o <+: T) :
    (List.ofFn fun b : Fin #S => (S.orderEmbOfFin rfl b).val).map (fun x => T[x]?.getD 0) =
      ((List.finRange u).filter (· ∈ S)).map (fun a : Fin u => o.getD a.val 0) := by
  rw [← ofFn_orderEmb (rfl : #S = #S), List.map_ofFn, List.map_ofFn]
  congr 1
  funext b
  simp only [Function.comp_apply]
  obtain ⟨-, g⟩ := PieceSel.getD_of_prefix hT (i := (S.orderEmbOfFin rfl b).val)
    (by rw [ho]; exact (S.orderEmbOfFin rfl b).2)
  rw [g, List.getD_eq_getElem?_getD]

end RestrictGather

end GraphLinear.PhasesMachine
