import GraphLinear.PhasesMachine.HistEmit
import GraphLinear.PhasesMachine.Contracts
import GraphLinear.Routines.CountingSortRun
import GraphLinear.BlocksMachine.Code

/-!
# The component order histogram on the word RAM: the keys

The routine `hist` (`HistSpec`) writes the words `histWords E` (the number of components and
their orders in increasing order) into the log. From the components in the block (`CompsAt`,
the lists `Ts`) the order of the component `k` is `COFF[k + 1] - COFF[k] = len ls k` for the
family `ls` of the components as lists of numbers; `fillBody` writes these keys into the scoped
array `KEY = d + 300` (`fill_wp`, at most `8 nc + 3` operations). Sorting the indices
`0, …, nc - 1` by key (`Routines.sortIdxProg`) and reading the keys in that order gives the
sorted orders (`histWords_eq`): the multiset of the orders is `Pieces.hist E univ`
(`hist_eq_map`). `fr_sorted` is the frame of a sort with its continuation.
-/

namespace GraphLinear.PhasesMachine.HistRun

open Finset Blocks Structured Routines BlocksMachine
open scoped Classical

variable {u : ℕ}

/-! ### The functional layer -/

/-- The component order histogram is the multiset of the lengths of the found components. -/
theorem hist_eq_map {E : Mat u} {Ts : List (List (Fin u))} (h : IsCompList E Ts) :
    Pieces.hist E univ = ((Ts.map List.length : List ℕ) : Multiset ℕ) := by
  obtain ⟨hnd1, hnd, hiff⟩ := h
  have hc : Components.comps (offDiag E) univ = (Ts.map List.toFinset).toFinset := by
    ext T; rw [hiff, List.mem_toFinset]
  rw [Pieces.hist, hc, List.toFinset_val, List.dedup_eq_self.2 hnd, Multiset.map_coe,
    List.map_map]
  congr 1
  refine List.map_congr_left fun T hT => ?_
  exact List.toFinset_card_of_nodup (hnd1 T hT)

/-- There are at most `u` components. -/
theorem length_le_of_isCompList {E : Mat u} {Ts : List (List (Fin u))} (h : IsCompList E Ts) :
    Ts.length ≤ u := by
  obtain ⟨-, hnd, hiff⟩ := h
  have e : Ts.length = #(Ts.map List.toFinset).toFinset := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [e]
  refine (card_le_card (t := Components.comps (offDiag E) univ) fun T hT => ?_).trans
    ((Components.card_comps_le (offDiag E) univ).trans (by simp))
  exact (hiff T).2 (List.mem_toFinset.1 hT)

/-- The family of the components as lists of numbers. -/
abbrev famOf (Ts : List (List (Fin u))) : List (List ℕ) := Ts.map (List.map Fin.val)

/-- Every component has at most `u` points. -/
theorem len_famOf_le {E : Mat u} {Ts : List (List (Fin u))} (h : IsCompList E Ts) (i : ℕ) :
    len (famOf Ts) i ≤ u := by
  rw [len]
  by_cases hi : i < Ts.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.length_map]
    have := (h.1 Ts[i] (List.getElem_mem hi)).length_le_card
    simpa using this
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp

/-- The orders of the components, index by index. -/
theorem map_len_famOf (Ts : List (List (Fin u))) :
    (List.range Ts.length).map (len (famOf Ts)) = Ts.map List.length := by
  have e := range_map_getD (ls := famOf Ts)
  rw [List.length_map] at e
  have e2 := congrArg (List.map List.length) e
  rw [List.map_map] at e2
  rw [show len (famOf Ts) = List.length ∘ fun i => (famOf Ts).getD i [] from rfl, e2,
    List.map_map]
  exact List.map_congr_left fun T _ => by simp

/-- **The words of the histogram** are the count and the keys read in the sorted order of the
indices. -/
theorem histWords_eq {E : Mat u} {Ts : List (List (Fin u))} (h : IsCompList E Ts) :
    histWords E = Ts.length ::
      (sortIdx (len (famOf Ts)) (u + 1) Ts.length).map (len (famOf Ts)) := by
  have hm := hist_eq_map h
  rw [histWords, hm, Multiset.coe_card, List.length_map, sortIdx,
    map_csort fun x hx => Nat.lt_succ_of_le (len_famOf_le h x), map_len_famOf]
  rfl

/-! ### The keys on the machine -/

/-- The key of the index `k` (in `v + 1231`): `KEY[k] := COFF[k + 1] - COFF[k]`. -/
def fillBody (v d : ℕ) : Stmt :=
  .seq (.load (v + 1233) (d + 109) (v + 1231)) <|
  .seq (.alu .add (v + 1235) (v + 1231) (v + 204)) <|
  .seq (.load (v + 1234) (d + 109) (v + 1235)) <|
  .seq (.alu .sub (v + 1234) (v + 1234) (v + 1233)) (.store (d + 300) (v + 1231) (v + 1234))

/-- The variables of the keys. -/
def WK (v : ℕ) (x : ℕ) : Prop := v + 1231 ≤ x ∧ x ≤ v + 1235

open Code in
/-- **The keys**: from the offsets of the family `ls` (`nc` lists) in `COFF`, the table of the
lengths `len ls` in the array `KEY` of `nc` cells, in at most `8 nc + 3` operations. -/
theorem fill_wp {w v d nc : ℕ} {ls : List (List ℕ)} {σ : HState} (hls : ls.length = nc)
    (hco : tab (nc + 1) (offs ls) <+: σ.arr (d + 109)) (h14 : σ.var (v + 214) = nc)
    (h1 : σ.var (v + 204) = 1) (hK : (σ.arr (d + 300)).length = nc) (hw : nc + 1 < 2 ^ w)
    (hlw : ∀ i, len ls i < 2 ^ w) :
    WP w (forLoop (v + 1231) (v + 214) (v + 1232) (v + 204) (fillBody v d)) (fun c τ =>
      c ≤ 8 * nc + 3 ∧ τ.arr (d + 300) = tab nc (len ls) ∧ Fr (WK v) (· = d + 300) σ τ) σ := by
  obtain ⟨r, hr⟩ := hco
  have hCl : nc + 1 ≤ (σ.arr (d + 109)).length := by
    rw [← hr, List.length_append, length_tab]; omega
  have hC : ∀ i, i ≤ nc → (σ.arr (d + 109))[i]?.getD 0 = offs ls i := fun i hi => by
    rw [← hr, List.getElem?_append_left (by rw [length_tab]; omega), getD_tab _ (by omega)]
  refine forLoop_wp_const nc (fun k ρ => (ρ.arr (d + 300)).take k = (tab nc (len ls)).take k ∧
      Fr (WK v) (· = d + 300) σ ρ) 5 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [fillBody, Stmt.Assigns]) (by simp [fillBody, Stmt.Assigns])
    (by simp [fillBody, Stmt.Assigns]) h14 h1 hw
    (fun k ρ x ⟨a, b⟩ => ⟨a, b.trans (Fr.setVar _ (by simp [WK]) _)⟩)
    (fun k ρ x ⟨a, b⟩ => ⟨a, b.trans (Fr.setVar _ (by simp [WK]) _)⟩) ⟨by simp, Fr.refl σ⟩
    (fun k ρ hk ⟨ht, hf⟩ hi _ hone => ?_) (fun c ρ hc ⟨ht, hf⟩ _ _ _ _ => ?_)
  · have hCρ : ρ.arr (d + 109) = σ.arr (d + 109) := hf.arr _ (by omega)
    have hs : offs ls (k + 1) = offs ls k + len ls k := offs_succ (by omega)
    have hKl : (ρ.arr (d + 300)).length = nc := by rw [hf.len, hK]
    wp_simp [fillBody, hi, hone, hCρ, hC k hk.le, hC (k + 1) hk, hs, Nat.add_sub_cancel_left]
    and_intros
    all_goals try omega
    · exact hlw k
    · exact take_succ_set (by omega) (getElem?_tab _ hk) ht
    · exact hf.trans (by fr_close [WK])
  · refine ⟨by omega, ?_, hf⟩
    rw [List.take_of_length_le (by rw [hf.len, hK]),
      List.take_of_length_le (by rw [length_tab])] at ht
    exact ht

/-- **The frame of a sort with its continuation**: the scratch variables of the sort and the
arrays `IN`, `C`, `OUT` (dead and empty before, freed after) are inside the frame. -/
theorem fr_sorted {t IN C OUT K N : ℕ} {key : ℕ → ℕ} {σ τ τ' : HState} {W B : ℕ → Prop}
    (hs : IdxSorted t IN C OUT K N key σ τ) (hf : Fr W B τ τ')
    (hW : ∀ x, Scratch t x → W x) (hBI : B IN) (hBC : B C) (hBO : B OUT)
    (hI : σ.arr IN = []) (hC : σ.arr C = []) (hO : σ.arr OUT = []) :
    Fr W B σ (((τ'.free C).free OUT).free IN) where
  var x hx := by
    simp only [HState.free_var]
    rw [hf.var x hx, hs.keeps.var x fun h => hx (hW x h)]
  arr A hA := by
    have h1 : A ≠ IN := fun e => hA (e ▸ hBI)
    have h2 : A ≠ C := fun e => hA (e ▸ hBC)
    have h3 : A ≠ OUT := fun e => hA (e ▸ hBO)
    simp only [HState.free_arr, h1, h2, h3, ite_false]
    rw [hf.arr A hA, hs.keeps.arr A (by simp only [not_or]; exact ⟨h1, h2, h3⟩)]
  len A := by
    simp only [HState.free_arr]
    by_cases h1 : A = IN
    · subst h1; simp [hI]
    by_cases h3 : A = OUT
    · subst h3; simp [hO]
    by_cases h2 : A = C
    · subst h2; simp [hC]
    simp only [h1, h2, h3, ite_false]
    rw [hf.len, hs.keeps.arr A (by simp only [not_or]; exact ⟨h1, h2, h3⟩)]
  live := by simp [hf.live, hs.live]
  inp := by simp [hf.inp, hs.keeps.inp]
  out := by simp [hf.out, hs.keeps.out]
  tape := by simp [hf.tape, hs.keeps.tape]
  head := by simp [hf.head, hs.keeps.head]

end GraphLinear.PhasesMachine.HistRun
