import GraphLinear.Naming.SidesFacts
import GraphLinear.Refine.Cost
import GraphLinear.Input.Format

/-!
# The counted work of the naming and the data compared on a second graph

propagation prop::names ("costs `O(N + m)` on every input") and anchors def::sides ("`O(n + m)`
time even if it declines"), as counted quantities: one unit per vertex, incidence or cell
scanned. `deg` is the degree in the whole graph, whose incidence lists are scanned; a send does
not scan the unused set.

* `sendWork G S = 1 + |S| + ∑_{x ∈ S} deg x`, the work of one send with the ranking of the words
  and the scan for the next prefix; `sent` lists the batches for which a send is made, also on a
  declining run; they are disjoint (`sent_disjoint`), which pays for all sends
  (`sum_sendWork_le`);
* `batchesWork`, `sideWork`, `sidesWork`, with `sidesWork G ≤ 12 (n + m + 1)` on every graph
  (`sidesWork_le`) and isomorphism invariance (`sidesWork_iso`);
* `sidesData G`, the data recorded on the first graph and compared on the second one (linear
  def::algorithm, step 4): the decline flag and, on success, the order and the size of `J`.
-/

namespace GraphLinear.Naming

open Finset GraphLinear.Refine GraphLinear.Random
open scoped Classical

variable {n : ℕ}

/-- The counted work of one send of the batch `S`, with the ranking of the words and the scan
for the next prefix: `1 + |S| + ∑_{x ∈ S} deg x`. -/
noncomputable def sendWork (G : Graph n) (S : Cells n) : ℕ :=
  1 + size S + ∑ x ∈ verts S, deg G x

/-- The batches for which `Send` is called along the pairs `l` from the state `st`, in order,
also on a declining run. -/
noncomputable def sent (G : Graph n) (N : ℕ) : State n → List (ℕ × ℕ) → List (Cells n)
  | _, [] => []
  | st, p :: l =>
    match prefixCells N p.1 p.2 st.Q with
    | none => []
    | some S => S :: match send G N st.U S with
      | none => []
      | some st' => sent G N st' l

/-- The counted work of `Batches(G, W, P, N)`: the test of `N`; if it passes, the marking of the
unused set `W`, the scan of the initial cells and all sends. -/
noncomputable def batchesWork (G : Graph n) (W : Finset (Fin n)) (P : Cells n) (N : ℕ) : ℕ :=
  if Nat.log 2 N / 16 ≤ r₀ then 1 else
    1 + #W + P.length + ((sent G N ⟨W, P⟩ (schedule N)).map (sendWork G)).sum

/-- The counted work on one side `S`: three passes over the incidence lists of `S` (the internal
parities, the degrees in `G[B]`, the degrees into `B₀`, each with its ranking and prefix), then
the naming procedure if the tests pass. -/
noncomputable def sideWork (G : Graph n) (S : Finset (Fin n)) : ℕ :=
  3 * (#S + ∑ x ∈ S, deg G x) +
    if SizesOK G S ∧ CellsOK G S then batchesWork G (sideW G S) (sideP G S) #S else 0

/-- The counted work of `Name(G)`: the degree parities; then the first side; the second side if
the first one returns names; the initial colours (one pass over the incidence lists) on success. -/
noncomputable def sidesWork (G : Graph n) : ℕ :=
  (n + ∑ v, deg G v) +
    if OuterOK G then
      sideWork G (sideSet G 0) +
        if (sideNames G (sideSet G 0)).isSome then
          sideWork G (sideSet G 1) +
            if (sideNames G (sideSet G 1)).isSome then n + ∑ v, deg G v else 0
        else 0
    else 0

theorem sent_nil (G : Graph n) (N : ℕ) (st : State n) : sent G N st [] = [] := by
  simp [sent]

theorem sent_cons_none {G : Graph n} {N : ℕ} {st : State n} {p : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : prefixCells N p.1 p.2 st.Q = none) : sent G N st (p :: l) = [] := by
  simp [sent, h]

theorem sent_cons_some_none {G : Graph n} {N : ℕ} {st : State n} {p : ℕ × ℕ}
    {l : List (ℕ × ℕ)} {S : Cells n} (h : prefixCells N p.1 p.2 st.Q = some S)
    (h' : send G N st.U S = none) : sent G N st (p :: l) = [S] := by
  simp [sent, h, h']

theorem sent_cons_some_some {G : Graph n} {N : ℕ} {st st' : State n} {p : ℕ × ℕ}
    {l : List (ℕ × ℕ)} {S : Cells n} (h : prefixCells N p.1 p.2 st.Q = some S)
    (h' : send G N st.U S = some st') : sent G N st (p :: l) = S :: sent G N st' l := by
  simp [sent, h, h']

/-- prop::names (cost), step 1: the batches sent are pairwise disjoint sets of vertices of `W`
("disjointness pays for all scans, including on a declined attempt"). -/
theorem sent_disjoint {G : Graph n} {N : ℕ} {W : Finset (Fin n)} {st : State n}
    (hst : Inv W st) (l : List (ℕ × ℕ)) :
    (sent G N st l).Pairwise (fun S T => Disjoint (verts S) (verts T)) ∧
      ∀ S ∈ sent G N st l, S.Pairwise Disjoint ∧ verts S ⊆ st.U := by
  induction l generalizing st with
  | nil => simp [sent_nil]
  | cons p l ih =>
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · rw [sent_cons_none hS]
      simp
    · have hb := prefixCells_isBatch hst hS
      have hSU : verts S ⊆ st.U := fun v hv => by
        obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
        exact hb.cells C hC hvC
      rcases hs : send G N st.U S with _ | st'
      · rw [sent_cons_some_none hS hs]
        simp only [List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
        exact ⟨hb.disjoint, hSU⟩
      · have hr : round G N st p = some st' := by
          rw [round, hS]
          exact hs
        have hU : st'.U = st.U \ verts S := (send_eq_some_iff.1 hs).2.1
        obtain ⟨ih1, ih2⟩ := ih (round_inv hst hr)
        rw [sent_cons_some_some hS hs]
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        refine ⟨⟨fun T hT => ?_, ih1⟩, ⟨hb.disjoint, hSU⟩, fun T hT => ⟨(ih2 T hT).1, ?_⟩⟩
        · rw [disjoint_left]
          intro v hv hv'
          have h3 := (ih2 T hT).2 hv'
          rw [hU, mem_sdiff] at h3
          exact h3.2 hv
        · exact ((ih2 T hT).2).trans (by rw [hU]; exact sdiff_subset)

/-- prop::names (cost), step 2: every batch sent is nonempty when `N ≥ 1`. -/
theorem sent_size_pos {G : Graph n} {N : ℕ} (hN : 0 < N) (st : State n) (l : List (ℕ × ℕ)) :
    ∀ S ∈ sent G N st l, 0 < size S := by
  induction l generalizing st with
  | nil => simp [sent_nil]
  | cons p l ih =>
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · rw [sent_cons_none hS]
      simp
    · have hpos : 0 < size S := by
        obtain ⟨-, -, hlo, -⟩ := prefixCells_spec hS
        by_contra hc
        have h0 : size S = 0 := by omega
        rw [h0, mul_zero] at hlo
        omega
      rcases hs : send G N st.U S with _ | st'
      · rw [sent_cons_some_none hS hs]
        simpa using hpos
      · rw [sent_cons_some_some hS hs]
        intro T hT
        rcases List.mem_cons.1 hT with rfl | hT
        · exact hpos
        · exact ih st' T hT

/-- prop::names (cost), step 3: the sends cost at most `2 |U| + ∑_{x ∈ U} deg x`. -/
theorem sum_sendWork_le {G : Graph n} {N : ℕ} (hN : 0 < N) {W : Finset (Fin n)} {st : State n}
    (hst : Inv W st) (l : List (ℕ × ℕ)) :
    ((sent G N st l).map (sendWork G)).sum ≤ 2 * #st.U + ∑ x ∈ st.U, deg G x := by
  induction l generalizing st with
  | nil => simp [sent_nil]
  | cons p l ih =>
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · rw [sent_cons_none hS]
      simp
    · have hb := prefixCells_isBatch hst hS
      have hSU : verts S ⊆ st.U := fun v hv => by
        obtain ⟨C, hC, hvC⟩ := mem_verts.1 hv
        exact hb.cells C hC hvC
      have hpos : 0 < size S := by
        by_contra hc
        have h0 : size S = 0 := by omega
        have hlo := hb.lower
        rw [h0, mul_zero] at hlo
        omega
      have hcard : #(verts S) = size S := card_groupUnion hb.disjoint
      have hsum : ∑ x ∈ st.U \ verts S, deg G x + ∑ x ∈ verts S, deg G x =
          ∑ x ∈ st.U, deg G x := sum_sdiff hSU
      have hc : #(st.U \ verts S) + #(verts S) = #st.U := card_sdiff_add_card_eq_card hSU
      rcases hs : send G N st.U S with _ | st'
      · rw [sent_cons_some_none hS hs]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sendWork]
        omega
      · have hr : round G N st p = some st' := by
          rw [round, hS]
          exact hs
        have hU : st'.U = st.U \ verts S := (send_eq_some_iff.1 hs).2.1
        have h1 := ih (round_inv hst hr)
        rw [hU] at h1
        rw [sent_cons_some_some hS hs, List.map_cons, List.sum_cons, sendWork]
        omega

/-- **prop::names, linear work**: on every input (also on a decline) the counted work of the
naming procedure is at most `1 + |P| + 3 |W| + ∑_{x ∈ W} deg x`, for cells inside `W` (so at
most `1 + 4 N + 2 m` when the cells are nonempty and `|W| ≤ N`). -/
theorem batchesWork_le (G : Graph n) {W : Finset (Fin n)} {P : Cells n} (N : ℕ)
    (hP : ∀ C ∈ P, C ⊆ W) (hd : P.Pairwise Disjoint) :
    batchesWork G W P N ≤ 1 + P.length + 3 * #W + ∑ x ∈ W, deg G x := by
  unfold batchesWork
  split_ifs with h1
  · omega
  · have hN : 0 < N := by
      by_contra hc
      have h0 : N = 0 := by omega
      subst h0
      simp at h1
    have hinv : Inv W (⟨W, P⟩ : State n) := ⟨Finset.Subset.refl W, hP, hd⟩
    have h2 : ((sent G N ⟨W, P⟩ (schedule N)).map (sendWork G)).sum ≤
        2 * #W + ∑ x ∈ W, deg G x := sum_sendWork_le (G := G) hN hinv (schedule N)
    omega

/-- def::sides (cost of one side): at most `7 |S| + 4 ∑_{x ∈ S} deg x + 1`. -/
theorem sideWork_le (G : Graph n) (S : Finset (Fin n)) :
    sideWork G S ≤ 7 * #S + 4 * ∑ x ∈ S, deg G x + 1 := by
  unfold sideWork
  split_ifs with h1
  · have hP : ∀ C ∈ sideP G S, C ⊆ sideW G S := fun C hC v hv => by
      rw [← verts_sideP]
      exact mem_verts.2 ⟨C, hC, hv⟩
    have hb := batchesWork_le G #S hP (sideP_pairwise_disjoint G S)
    have hlen : (sideP G S).length ≤ #(sideW G S) := by
      have hc : #(verts (sideP G S)) = size (sideP G S) :=
        card_groupUnion (sideP_pairwise_disjoint G S)
      rw [← verts_sideP, hc]
      refine length_le_size fun C hC => ?_
      have hC' : C ∈ cellsA G S := List.mem_of_mem_drop hC
      exact keyCells_nonempty hC'
    have hW := card_le_card (sideW_subset G S)
    have hdeg : ∑ x ∈ sideW G S, deg G x ≤ ∑ x ∈ S, deg G x :=
      sum_le_sum_of_subset (sideW_subset G S)
    omega
  · omega

/-- **def::sides, linear work on every input**: the counted work of `Name(G)` is at most
`12 (n + m + 1)`, also when it declines. -/
theorem sidesWork_le (G : Graph n) : sidesWork G ≤ 12 * (n + Input.edgeCount G + 1) := by
  have hm := sum_deg_eq G
  have hc := card_sideSet_add G
  have hs : ∑ x ∈ sideSet G 0, deg G x + ∑ x ∈ sideSet G 1, deg G x = ∑ v, deg G v := by
    rw [← sum_union (disjoint_sideSet G), sideSet_union]
  have h0 := sideWork_le G (sideSet G 0)
  have h1 := sideWork_le G (sideSet G 1)
  unfold sidesWork
  split_ifs <;> omega

private theorem sum_deg_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    ∑ v, deg (σ • G) v = ∑ v, deg G v := by
  rw [sum_deg_eq, sum_deg_eq, ← Input.edgeCount_iso (smulIso σ G)]

private theorem sum_deg_map_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n)) :
    ∑ x ∈ S.map σ.toEmbedding, deg (σ • G) x = ∑ x ∈ S, deg G x := by
  rw [sum_map]
  exact sum_congr rfl fun x _ => deg_iso (smulIso σ G) x

theorem sendWork_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Cells n) :
    sendWork (σ • G) (mapCells σ S) = sendWork G S := by
  rw [sendWork, sendWork, size_mapCells, verts_mapCells, sum_deg_map_smul]

/-- The batches sent are carried by every relabelling. -/
theorem sent_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (N : ℕ) (st : State n)
    (l : List (ℕ × ℕ)) :
    sent (σ • G) N (st.map σ) l = (sent G N st l).map (mapCells σ) := by
  induction l generalizing st with
  | nil => simp [sent_nil]
  | cons p l ih =>
    have hpre : prefixCells N p.1 p.2 (st.map σ).Q =
        (prefixCells N p.1 p.2 st.Q).map (mapCells σ) := prefixCells_mapCells σ N p.1 p.2 st.Q
    rcases hS : prefixCells N p.1 p.2 st.Q with _ | S
    · rw [hS] at hpre
      simp only [sent_cons_none hS, sent_cons_none hpre, List.map_nil]
    · rw [hS] at hpre
      have hsend : send (σ • G) N (st.map σ).U (mapCells σ S) =
          (send G N st.U S).map (State.map σ) := send_smul σ G N st.U S
      rcases hs : send G N st.U S with _ | st'
      · rw [hs] at hsend
        simp only [sent_cons_some_none hS hs, sent_cons_some_none hpre hsend, List.map_cons,
          List.map_nil]
      · rw [hs] at hsend
        simp only [sent_cons_some_some hS hs, sent_cons_some_some hpre hsend, ih, List.map_cons]

theorem batchesWork_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (W : Finset (Fin n))
    (P : Cells n) (N : ℕ) :
    batchesWork (σ • G) (W.map σ.toEmbedding) (mapCells σ P) N = batchesWork G W P N := by
  unfold batchesWork
  have h1 : sent (σ • G) N ⟨W.map σ.toEmbedding, mapCells σ P⟩ (schedule N) =
      (sent G N ⟨W, P⟩ (schedule N)).map (mapCells σ) := sent_smul σ G N ⟨W, P⟩ (schedule N)
  have h2 : (sendWork (σ • G) ∘ mapCells σ) = sendWork G :=
    funext fun S => sendWork_smul σ G S
  rw [h1, card_map, length_mapCells, List.map_map, h2]

theorem sideWork_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) (S : Finset (Fin n)) :
    sideWork (σ • G) (S.map σ.toEmbedding) = sideWork G S := by
  obtain ⟨hW, hP, hS1, hC1⟩ := side_smul σ G S
  unfold sideWork
  rw [hW, hP, card_map, sum_deg_map_smul, batchesWork_smul]
  by_cases hs : SizesOK G S ∧ CellsOK G S
  · have hs' : SizesOK (σ • G) (S.map σ.toEmbedding) ∧ CellsOK (σ • G) (S.map σ.toEmbedding) :=
      ⟨hS1.2 hs.1, hC1.2 hs.2⟩
    simp only [hs.1, hs.2, hs'.1, hs'.2, and_self, ↓reduceIte]
  · have hs' : ¬ (SizesOK (σ • G) (S.map σ.toEmbedding) ∧
        CellsOK (σ • G) (S.map σ.toEmbedding)) := fun hc => hs ⟨hS1.1 hc.1, hC1.1 hc.2⟩
    simp only [hs, hs', ↓reduceIte]

/-- The counted work is an isomorphism invariant. -/
theorem sidesWork_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    sidesWork (σ • G) = sidesWork G := by
  have ho : OuterOK (σ • G) ↔ OuterOK G := by
    simp only [OuterOK, sideSet_smul, card_map]
  unfold sidesWork
  rw [sum_deg_smul, sideSet_smul, sideSet_smul, sideWork_smul, sideWork_smul, sideNames_smul,
    sideNames_smul]
  simp only [Option.isSome_map]
  by_cases h1 : OuterOK G
  · simp only [h1, ho.2 h1, ↓reduceIte]
  · have h1' : ¬ OuterOK (σ • G) := fun hc => h1 (ho.1 hc)
    simp only [h1, h1', ↓reduceIte]

/-- The counted work is the same on isomorphic graphs. -/
theorem sidesWork_iso {G G' : Graph n} (φ : G ≃g G') : sidesWork G' = sidesWork G := by
  rw [← φ.toEquiv_smul, sidesWork_smul]

/-! ### The data compared on a second graph (linear def::algorithm, step 4) -/

/-- The data of the naming recorded on the first graph and compared on the second one: the
outcome flag (`none` on a decline) and, on success, the order and the size of `J`. -/
noncomputable def sidesData (G : Graph n) : Option (ℕ × ℕ) :=
  (sides G).map fun I => (#(Residual.rest I), Input.edgeCount (Residual.restGraph G I))

/-- The compared data are isomorphism invariants. -/
theorem sidesData_smul (σ : Equiv.Perm (Fin n)) (G : Graph n) :
    sidesData (σ • G) = sidesData G := by
  unfold sidesData
  rw [sides_smul]
  rcases sides G with _ | I
  · rfl
  · show some (#(Residual.rest (σ • I)), Input.edgeCount (Residual.restGraph (σ • G) (σ • I))) =
      some (#(Residual.rest I), Input.edgeCount (Residual.restGraph G I))
    rw [Residual.rest_smul, card_map, Residual.restGraph_smul,
      ← Input.edgeCount_iso (smulIso σ (Residual.restGraph G I))]

/-- A mismatch of the compared data refutes isomorphism. -/
theorem not_iso_of_sidesData_ne {G H : Graph n} (h : sidesData G ≠ sidesData H) :
    ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩
  apply h
  rw [← φ.toEquiv_smul, sidesData_smul]

/-- The flag is the decline flag of def::sides. -/
theorem sidesData_eq_none_iff (G : Graph n) : sidesData G = none ↔ sides G = none := by
  simp [sidesData]

end GraphLinear.Naming
