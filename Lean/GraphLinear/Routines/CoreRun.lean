import GraphLinear.Routines.Peel
import GraphLinear.Core.Decomposition
import GraphLinear.Structured.EdgesToRows

/-!
# The `2`-core of an edge stream on the word RAM

A complete program on the word RAM built from the routines of the structured layer:
`edgesToCore` reads an edge stream `n, u₀, v₀, …, n` (`Format.edges`), stores it while counting
the edges, builds the compressed incidence lists (`Incidence.build`), peels to the `2`-core
(`Peel.peel` with threshold two) and writes the indicator of the `2`-core, one word per vertex.

* `edgesToCore_wp`: at most `76 (n + m + 1)` structured operations;
* `edgesToCore_run`: on words of `wordSize κ n` bits for `κ ≥ 5`, for every graph `G` on `[n]`,
  every edge-stream presentation of `G` followed by any words, and every initial memory, the
  compiled program halts within `532 (n + m + 1)` machine steps and writes `1` for the vertices
  of the `2`-core `core G` and `0` for the others.

This is the first step of `kernel def::decomposition` ("use counters and a queue for peeling") as
a theorem about the machine of the project.
-/

namespace GraphLinear.Routines.Peel

open Structured Machine Incidence

variable {w : ℕ}

/-! ### Writing the indicator of the core

Inside `peel 6 4 3 2`: `n` is in `6`, the constant one in `8`, the state codes in the array `5`.
Variables: `12` the vertex, `11` its flag, `18` and `19` scratch values. -/

/-- Write `1` for a vertex of state code `0` and `0` otherwise, and advance. -/
def outCoreRound : Stmt :=
  .seq (.load 18 5 12) <| .seq (.alu .lt 19 18 8) <| .seq (.write 19) <|
    .seq (.alu .add 12 12 8) (.alu .lt 11 12 6)

/-- Write the indicator of the vertices of state code `0`. -/
def outCore : Stmt := .seq (.const 12 0) <| .seq (.alu .lt 11 12 6) (.loop 11 outCoreRound)

theorem outCore_wp {n : ℕ} {st : ℕ → ℕ} (hn : n < 2 ^ w) {τ : HState} (h6 : τ.var 6 = n)
    (h8 : τ.var 8 = 1) (h5 : τ.arr 5 = tab n st) :
    WP w outCore (fun c τ' => c = 6 * n + 3 ∧
      τ'.out = τ.out ++ (List.range n).map fun v => if st v < 1 then 1 else 0) τ := by
  wp_simp [outCore, h6]
  refine ⟨by split_ifs <;> omega, ?_⟩
  refine wp_loop_count_const n (fun i ρ => ρ.var 12 = i ∧ ρ.var 11 = (if i < n then 1 else 0) ∧
      ρ.var 6 = n ∧ ρ.var 8 = 1 ∧ ρ.arr 5 = tab n st ∧
      ρ.out = τ.out ++ (List.range i).map fun v => if st v < 1 then 1 else 0) 5 ?_ ?_ ?_ ?_
  · rintro i ρ hi ⟨-, g11, -⟩
    rw [g11]; split_ifs <;> simp <;> omega
  · rintro i ρ hi ⟨g12, g11, g6, g8, g5, gout⟩
    wp_simp [outCoreRound, g12, g6, g8, g5, getD_tab _ hi, length_tab, gout]
    refine ⟨hi, by split_ifs <;> omega, by omega, by split_ifs <;> omega, ?_⟩
    simp [List.range_succ]
  · rintro ρ ⟨-, -, -, -, -, gout⟩
    exact ⟨by ring, gout⟩
  · exact ⟨by simp, by simp, by simp [h6], by simp [h8], by simp [h5], by simp⟩

/-! ### The whole program -/

/-- Read an edge stream `n, u₀, v₀, …, n`, store it, build the incidence lists, peel to the
`2`-core and write its indicator. -/
def edgesToCore : Stmt :=
  .seq storeInit <| .seq (.const 4 0) <| .scope 0 5 <| .seq (.loop 2 storeCountBody) <|
    .seq (.alu .add 6 0 5) <| .seq (.alu .add 7 4 4) <|
    build 6 0 (.seq (.const 7 2) (peel 6 4 3 2 outCore))

/-- The offsets of the incidence lists are the offsets of their rows. -/
theorem ofs_row (H : List (ℕ × ℕ)) : ofs (row H) = off H := rfl

/-- **The `2`-core of an edge stream.** On the edge stream of an edge list of `G` with `m`
edges (followed by any words), `edgesToCore` writes the indicator of the `2`-core of `G`, in at
most `76 (n + m + 1)` operations. -/
theorem edgesToCore_wp {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {es : List (Fin n × Fin n)}
    (hes : Input.IsEdgeList G es) (rest : List ℕ) (hw : 8 * (n + es.length + 1) < 2 ^ w) :
    WP w edgesToCore (fun c σ' => c ≤ 76 * (n + es.length + 1) ∧
      σ'.out = List.ofFn fun v : Fin n => if v ∈ Decomp.core G then 1 else 0)
      (HState.start (n :: flat (vals es) ++ n :: rest)) := by
  set es' := vals es with hes'
  have hlen : es'.length = es.length := by simp [hes', vals]
  have hes2 : ∀ e ∈ es', e.1 < n ∧ e.2 < n := by
    intro e he; simp only [hes', vals, List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he; exact ⟨f.1.2, f.2.2⟩
  have hinp : n :: flat es' ++ n :: rest = n :: front n es' :: after n rest es' := by
    rw [← stream_eq]; rfl
  have hf := front_drop_le (i := 0) hes2
  have hR := isRowsOf_row_half hes
  have hofs : ofs (row (half es')) n = 2 * es.length := by
    rw [ofs_row, off_eq_length (fst_mem_half hes2), length_half, hlen]
  wp_simp [edgesToCore, storeInit, hinp]
  have hn : n < 2 ^ w := by omega
  refine ⟨hn, by omega, by simpa using hf.trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
  refine ((storeCountLoop_wp (rest := rest) hn hes2 (by omega) (by simp) (by simp) (by simp)
    (by simp) (by simp) ?_ (by simp) (by simp)).frame').mono
    fun c σ₁ ⟨⟨hc, ha₁, hL₁, h4₁⟩, hf₁⟩ => ?_
  · simpa using flag_drop (i := 0) hes2
  have v0 : σ₁.var 0 = n := by
    rw [hf₁.var 0 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have v5 : σ₁.var 5 = 0 := by
    rw [hf₁.var 5 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have o1 : σ₁.out = [] := by
    rw [hf₁.out (by simp [Stmt.Prints, storeCountBody, storeBody])]; simp
  have u1 : σ₁.used = 2 * es.length := by
    simp [HState.used, usedOf, hL₁, ha₁, length_flat, hlen]
  refine ⟨by omega, by omega, ?_⟩
  refine build_wp (t := 6) (a := 0) (n := n) (es := es') hes2 (by simp [u1, hlen]; omega)
    (by simp [v0, v5]) (by simp [h4₁]; ring) (by simp [ha₁]) (by simp [hL₁]) (by simp [hL₁])
    (by simp [hL₁]) fun τ hb => ?_
  have t6 : τ.var 6 = n := by rw [hb.var 6 (by omega)]; simp [v0, v5]
  have tu : τ.used = 2 * n + 4 * es.length + 1 := by rw [hb.used]; simp [u1, hlen]; ring
  wp_simp
  refine ⟨by omega, ?_⟩
  refine peel_wp (R := row (half es')) (k := 2) hR.symRows (by simp [tu, hofs]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [t6]) (by simp) (by rw [ofs_row]; simpa using hb.offs)
    (fun v hv j hj => by simpa [ofs_row] using hb.placed.2.2 v hv j hj)
    (by simp [hb.live, hL₁]) (by simp [hb.live, hL₁]) (by simp [hb.live, hL₁])
    (by simp [hb.live, hL₁]) fun τ₂ hP => ?_
  obtain ⟨d, par, hd, -, -, hst, -⟩ := hP.exists_isMaxPeel
  obtain ⟨d', hP'⟩ := hP.peel
  refine (outCore_wp hn hP'.env.var_n hP'.env.var_one hst).mono fun c₂ τ' ⟨hc₂, hout⟩ => ?_
  intro c₀ hc₀
  refine ⟨?_, ?_⟩
  · rw [hc, hc₂, hofs, hlen] at *
    omega
  · simp only [HState.free_out, hout, hP.out, HState.setVar_out, hb.out, o1, List.nil_append]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    have hi : (⟨i, h₁⟩ : Fin n) ∈ Decomp.core G ↔ i ∉ d := mem_kCore_iff hR hd
    by_cases hid : i ∈ d
    · simp [hid, List.getElem_ofFn, hi]
    · simp [hid, List.getElem_ofFn, hi]

theorem input_edges' {n : ℕ} (es : List (Fin n × Fin n)) (y : List ℕ) :
    (n :: Input.pairWords es ++ [n]) ++ y = n :: flat (vals es) ++ n :: y := by
  simp [pairWords_eq, vals]

/-- **The `2`-core on the word RAM.** With words of `wordSize κ n` bits for `κ ≥ 5`, on every
edge-stream presentation `x` of every graph `G` on `[n]` with `m` edges, followed by any words
`y`, and from every initial memory, the compiled `edgesToCore` halts within `532 (n + m + 1)`
steps, and its output is the indicator of the `2`-core: `1` for the vertices of `core G` and `0`
for the others, in the order of the vertices. -/
theorem edgesToCore_run {κ : ℕ} (hκ : 5 ≤ κ) {n : ℕ} {G : Graph n} [DecidableRel G.Adj] {x : List ℕ}
    (hx : Input.Presents .edges n G x) (y : List ℕ) (g : Garbage (wordSize κ n)) :
    ∃ t s, HaltsIn (wordSize κ n) (compile edgesToCore) (init _ (x ++ y) g) t s ∧
      t ≤ 532 * (n + Input.edgeCount G + 1) ∧
      s.out = List.ofFn fun v : Fin n => if v ∈ Decomp.core G then 1 else 0 := by
  obtain ⟨es, hes, rfl⟩ := hx
  have hlen : es.length ≤ n * n := by
    simpa using (List.Nodup.of_map _ hes.1).length_le_card
  have hw := linear_lt_two_pow_wordSize (C := 8) (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ κ - 2))) hlen
  rw [input_edges']
  obtain ⟨c, σ', t, s, ⟨hc, hout⟩, ht, hle, hs⟩ :=
    (edgesToCore_wp (es := es) hes y hw).compile_run g
  refine ⟨t, s, ht, ?_, ?_⟩
  · rw [← hes.length_eq]; omega
  · rw [hs, hout]

end GraphLinear.Routines.Peel
