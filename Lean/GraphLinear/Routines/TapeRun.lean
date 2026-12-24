import GraphLinear.Routines.TapeOutput
import GraphLinear.Structured.EdgesToRows

/-!
# Canonization of an input graph by the tape program on the word RAM

A complete program on the word RAM built from the routines of the structured layer:
`canonProg W` reads a graph `G` on `[n]` as an edge stream `n, u₀, v₀, …, n` (`Format.edges`),
stores it, builds its compressed incidence lists (`Incidence.build`), writes its encoding on
the tape, calls the tape program `W` of the Wiebking hypothesis (`model lem::relations`), reads
the canonical labelling `π` that `W` writes, and outputs the sorted edge list of the canonical
copy `F n G = π • G` with its marker `n` and the images `π 0, …, π (n - 1)`: the canonical part
of the required output (`Input.OutputSpec`). This is the fallback branch of the algorithm of
`linear def::algorithm`, which canonizes the whole graph by the external canonization.

* `canonProg_wp`: exactly `tapeTime w W G + regBound W + 31 n² + 65 n + 60 m + 69` structured
  operations for `m` edges, where `tapeTime w W G ≤ f A j n`;
* `canonProg_run`: on words of `wordSize κ n` bits with `κ ≥ max 5 κW`, for every graph `G`
  on `[n]`, every edge-stream presentation of `G` followed by any words, and every initial
  memory, the compiled program halts within `7 (f A j n + regBound W) + 1092 (n² + 1)` machine
  steps with the output `edgeWords (F n G) ++ permWords π` for an isomorphism `π : G ≅ F n G`;
* `canonProg_time`: the same bound for `T(G, H)` and `T(G)`.
-/

namespace GraphLinear.Routines.Tape

open Machine External Structured Incidence

variable {w : ℕ} {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

/-- Read an edge stream, store it while counting the edges, build the incidence lists, and
canonize with the tape program `W`: write the sorted edge list of the canonical copy and the
numbering. Variables `0, …, 5` serve the storing, `6, …, 14` the incidence lists and
`15, …, 27` the canonization; the arrays are `0` (the stored words), `1, 2, 3` (the incidence
lists) and `4, 5, 6` (the permutation, its inverse and the marks). -/
def canonProg (W : Program) : Stmt :=
  .seq storeInit <| .seq (.const 4 0) <| .scope 0 5 <| .seq (.loop 2 storeCountBody) <|
    .seq (.alu .add 6 0 5) <| .seq (.alu .add 7 4 4) <|
      build 6 0 (.seq (.alu .add 15 6 5) (canonOut W 15 0))

/-- An edge list of a graph on `[n]` has at most `n²` entries. -/
theorem IsEdgeList.length_le {n : ℕ} {G : Graph n} {es : List (Fin n × Fin n)}
    (h : Input.IsEdgeList G es) : es.length ≤ n * n := by
  simpa using (List.Nodup.of_map _ h.1).length_le_card

/-- **Canonization of an edge stream by the tape program.** On the edge stream of an edge list
`es` of `G` on `[n]` (followed by any words), with an admissible word length for `W` and
`8 (n² + n + 1)` a word, `canonProg W` writes the sorted edge list of the canonical copy
`F n G` and the images of the isomorphism `G ≅ F n G` computed by `W`, in exactly
`tapeTime w W G + regBound W + 31 n² + 65 n + 60 |es| + 69` operations. -/
theorem canonProg_wp (hW : WiebkingSpec A j W κW F) {n : ℕ} {G : Graph n}
    {es : List (Fin n × Fin n)} (hG : Input.IsEdgeList G es) (rest : List ℕ)
    (hwW : κW * Scales.b n ≤ w) (hw : 8 * (n * n + n + 1) < 2 ^ w) :
    WP w (canonProg W) (fun c σ' => c = tapeTime w W G + Program.regBound W + 31 * n * n +
        65 * n + 60 * es.length + 69 ∧
      σ'.out = Input.edgeWords (F n G) ++ Input.permWords (hW.labelIso hwW G))
      (HState.start (n :: flat (vals es) ++ n :: rest)) := by
  set es' := vals es with hes'
  have hlen : es'.length = es.length := by simp [hes', vals]
  have hes : ∀ e ∈ es', e.1 < n ∧ e.2 < n := vals_lt es
  have hm := IsEdgeList.length_le hG
  have hinp : n :: flat es' ++ n :: rest = n :: front n es' :: after n rest es' := by
    rw [← stream_eq]; rfl
  have hf := front_drop_le (i := 0) hes
  have hn : n < 2 ^ w := by nlinarith
  wp_simp [canonProg, storeInit, hinp]
  refine ⟨hn, by omega, by simpa using hf.trans_lt hn, by split_ifs <;> omega, by omega, ?_⟩
  refine ((storeCountLoop_wp (rest := rest) hn hes (by omega) (by simp) (by simp) (by simp)
    (by simp) (by simp) ?_ (by simp) (by simp)).frame').mono
    fun c σ₁ ⟨⟨hc, ha₁, hL₁, h4₁⟩, hf₁⟩ => ?_
  · simpa using flag_drop (i := 0) hes
  have v0 : σ₁.var 0 = n := by
    rw [hf₁.var 0 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have v5 : σ₁.var 5 = 0 := by
    rw [hf₁.var 5 (by simp [Stmt.Assigns, storeCountBody, storeBody])]; simp
  have o1 : σ₁.out = [] := by
    rw [hf₁.out (by simp [Stmt.Prints, storeCountBody, storeBody])]; simp
  have a6 : σ₁.arr 6 = [] := by
    rw [hf₁.arr 6 (by simp [Stmt.Writes, storeCountBody, storeBody])]; simp
  have t1 := hf₁.tape (by simp [Stmt.Moves, storeCountBody, storeBody])
  have u1 : σ₁.used = 2 * es.length := by
    simp [HState.used, usedOf, hL₁, ha₁, length_flat, hlen]
  refine ⟨by omega, by omega, ?_⟩
  refine build_wp (t := 6) (a := 0) (n := n) (es := es') hes (by simp [u1, hlen]; omega)
    (by simp [v0, v5]) (by simp [h4₁]; ring) (by simp [ha₁]) (by simp [hL₁]) (by simp [hL₁])
    (by simp [hL₁]) fun τ hb => ?_
  have e6 : τ.var 6 = n := by rw [hb.var 6 (by omega)]; simp [v0, v5]
  have e5 : τ.var 5 = 0 := by rw [hb.var 5 (by omega)]; simp [v5]
  wp_simp [e6, e5]
  refine ⟨hn, ?_⟩
  refine (canonOut_wp (v := 15) (a := 0) (σ := τ.setVar 15 n) hW hG hwW (by nlinarith)
    (by omega)
    (by rw [HState.used_setVar, hb.used, HState.used_setVar, HState.used_setVar, u1]; nlinarith)
    (by simp) hb.offs hb.placed
    (by simp [hb.live, hL₁]) (by simp [hb.live, hL₁]) (by simp [hb.live, hL₁])
    (by rw [HState.setVar_arr, hb.arr _ (by omega) (by omega) (by omega)]; simp [a6])
    (by rw [HState.setVar_tape, hb.tape, HState.setVar_tape, HState.setVar_tape, t1.1]; rfl)
    (by rw [HState.setVar_head, hb.head, HState.setVar_head, HState.setVar_head, t1.2]; rfl)).mono
    fun c' τ' ⟨hc', ho, _, _⟩ => ?_
  refine ⟨?_, by simp [ho, hb.out, o1]⟩
  rw [hc, hc', hlen]
  ring

/-- The word-size conditions of `canonProg` on words of `wordSize κ n` bits: the word length is
admissible for `W` once `κ ≥ κW`, and `8 (n² + n + 1)` is a word once `κ ≥ 5`. -/
theorem canonProg_wordSize {κ n : ℕ} (hκ : 5 ≤ κ) (hκW : κW ≤ κ) :
    κW * Scales.b n ≤ wordSize κ n ∧ 8 * (n * n + n + 1) < 2 ^ wordSize κ n := by
  refine ⟨Nat.mul_le_mul_right _ hκW, lt_two_pow_wordSize_of_lt_pow ?_⟩
  have h8 : 8 ≤ (n + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc 8 * (n * n + n + 1) < 8 * (n + 2) ^ 2 := by nlinarith
    _ ≤ (n + 2) ^ 3 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ h8
    _ = (n + 2) ^ 5 := by ring
    _ ≤ (n + 2) ^ κ := Nat.pow_le_pow_right (by omega) hκ

/-- **Canonization by the tape program on the word RAM.** With words of `wordSize κ n` bits for
`κ ≥ max 5 κW`, on every edge-stream presentation `x` of every graph `G` on `[n]` with `m`
edges, followed by any words `y`, and from every initial memory, the compiled `canonProg W`
halts within `7 (f A j n + regBound W + 31 n² + 65 n + 60 m + 69)` steps, which is at most
`7 (f A j n + regBound W) + 1092 (n² + 1)`, and its output is the sorted edge list of the
canonical copy `F n G` followed by the images of an isomorphism `π : G ≅ F n G`. -/
theorem canonProg_run (hW : WiebkingSpec A j W κW F) {κ : ℕ} (hκ : 5 ≤ κ) (hκW : κW ≤ κ)
    {n : ℕ} {G : Graph n} {x : List ℕ} (hx : Input.Presents .edges n G x) (y : List ℕ)
    (g : Garbage (wordSize κ n)) :
    ∃ t s, HaltsIn (wordSize κ n) (compile (canonProg W)) (init _ (x ++ y) g) t s ∧
      t ≤ 7 * (Scales.f A j n + Program.regBound W + 31 * n * n + 65 * n +
        60 * Input.edgeCount G + 69) ∧
      t ≤ 7 * (Scales.f A j n + Program.regBound W) + 1092 * (n * n + 1) ∧
      ∃ π : G ≃g F n G, s.out = Input.edgeWords (F n G) ++ Input.permWords π := by
  obtain ⟨es, hes, rfl⟩ := hx
  obtain ⟨hwW, hw⟩ := canonProg_wordSize (n := n) hκ hκW
  have hm := IsEdgeList.length_le hes
  have hf := (hW.writes hwW G).2.1
  rw [input_edges]
  obtain ⟨c, σ', t, s, ⟨hc, hout⟩, ht, hle, hs⟩ := (canonProg_wp hW hes y hwW hw).compile_run g
  refine ⟨t, s, ht, ?_, ?_, hW.labelIso hwW G, by rw [hs, hout]⟩
  · rw [← hes.length_eq]; omega
  · have : n ≤ n * n + 1 := by nlinarith
    nlinarith

/-- **Canonization by the tape program against `T(G, H)` and `T(G)`.** -/
theorem canonProg_time (hW : WiebkingSpec A j W κW F) {κ : ℕ} (hκ : 5 ≤ κ) (hκW : κW ≤ κ)
    {n : ℕ} (G H : Graph n) :
    Input.Time .edges κ (compile (canonProg W)) G H ≤
        ((7 * (Scales.f A j n + Program.regBound W + 31 * n * n + 65 * n +
          60 * Input.edgeCount G + 69) : ℕ) : ℕ∞) ∧
      Input.TimeSup .edges κ (compile (canonProg W)) G ≤
        ((7 * (Scales.f A j n + Program.regBound W + 31 * n * n + 65 * n +
          60 * Input.edgeCount G + 69) : ℕ) : ℕ∞) := by
  refine time_le_of_wp_edgeCount (fun n m => Scales.f A j n + Program.regBound W + 31 * n * n +
    65 * n + 60 * m + 69) (fun n G H x y hx _ => ?_) G H
  obtain ⟨es, hes, rfl⟩ := hx
  obtain ⟨hwW, hw⟩ := canonProg_wordSize (n := n) hκ hκW
  have hf := (hW.writes hwW G).2.1
  rw [input_edges]
  refine (canonProg_wp hW hes y hwW hw).mono fun c _ h => ?_
  rw [h.1, ← hes.length_eq]
  omega

end GraphLinear.Routines.Tape
