import GraphLinear.NamingMachine.SendFam

/-!
# The scan of the batch and the rest of the send on the word RAM

The part of `Procs.send` after the retirement: the scopes of `PL`, `PC`, `RV` (`d + 30`,
`d + 31`, `d + 32`, `D` cells each, `D` the degree sum of the batch), the scan of the rows of the
batch (`scanPairs`), the stable sort of the incidences by the local index of the receiver
(`sortIdxProg`) and the rest (`fam_wp`). `scan_wp`: the new cells are the classes of the
receivers by the shortlex rank of their words (`CellsOut` with the receivers `recvL` and the
ranks of the family `famL`), in at most `30 (nq + |S|) + 161 · #S + 468 D + 274` operations
(`nq` current cells, `#S` cells in the batch), with at most `44 D + 16 · #S + 17` cells
allocated at a time.
-/

namespace GraphLinear.NamingMachine.SendScan

open Finset Input Structured Structured.Incidence Routines GraphLinear.Refine
  GraphLinear.NamingMachine
open SendFacts SendTail SendFam
open scoped Classical

variable {w n : ℕ}

/-- The code of the send after the retirement and its test. -/
def scanCode (P : Procs) (t a v d : ℕ) : Stmt :=
  .scope (d + 30) (v + 40) <| .scope (d + 31) (v + 40) <| .scope (d + 32) (v + 40) <|
    .seq (P.scanPairs t a v d) <|
    sortIdxProg (v + 140) (v + 42) (v + 41) (d + 30) (d + 33) (d + 34) (d + 35) (famCode P t v d)

/-- The variables written after the retirement. -/
def ScanVar (v x : ℕ) : Prop := x = v + 25 ∨ v + 40 ≤ x ∧ x < v + 200

/-- The arrays written after the retirement. -/
def ScanArr (d B : ℕ) : Prop := d + 24 ≤ B ∧ B ≤ d + 26 ∨ d + 30 ≤ B ∧ B < d + 100

/-- **The scan of the batch and the rest of the send**: for the batch `Sl` of the eligible cells
among the first `j` current cells and the remaining unused set `U ∖ S`, the new cells are the
classes of the receivers by the rank of their words. -/
theorem scan_wp {P : Procs} (hSc : ScanPairsSpec P.scanPairs) (hBF : BuildFamSpec P.buildFam)
    (hW : WriteCellsSpec P.writeCells) (hL : SendLinks)
    {t a v d N r' j D : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {U : Finset (Fin n)}
    {ls : CellsL n} {S : Naming.Cells n} {σ : HState} {R : ℕ → List ℕ} {inU : ℕ → Bool}
    {Sl : List (List ℕ)} (hR : R = rowsOf es) (hinU : inU = inSet (U \ Naming.verts S))
    (hSl : Sl = batchVals N r' ls j)
    (hin : Inner w t a v d n X es σ) (h20 : σ.var (v + 20) = N) (hpre : PrefAt v N r' ls S σ)
    (hj : σ.var (v + 35) = j) (hwf : WF ls) (h25v : σ.var (v + 25) = ls.length)
    (hqv : (σ.arr (d + 25)).take ls.flatten.length = cellVals ls)
    (hqo : (σ.arr (d + 26)).take (ls.length + 1) = tab (ls.length + 1) (cellOffs ls))
    (hum : σ.arr (d + 23) = List.ofFn fun x : Fin n => if x ∈ U \ Naming.verts S then 1 else 0)
    (hseen : σ.arr (d + 24) = List.replicate n 0) (hDv : σ.var (v + 40) = D)
    (hD : D = ∑ x ∈ Naming.verts S, deg X x) (hUN : #(U \ Naming.verts S) ≤ N) (hNn : N ≤ n)
    (hQV : (σ.arr (d + 25)).length = N) (hQO : (σ.arr (d + 26)).length = N + 1)
    (hlive : ∀ i, 30 ≤ i → i < 100 → d + i ∉ σ.live)
    (hdead : ∀ i, 30 ≤ i → i < 100 → σ.arr (d + i) = [])
    (hcap : σ.used + 44 * D + 16 * S.length + 17 < 2 ^ w) :
    WP w (scanCode P t a v d) (fun c τ =>
      c ≤ 30 * (ls.length + Naming.size S) + 161 * S.length + 468 * D + 274 ∧
      CellsOut v d n (recvL R inU Sl) (tab (recvL R inU Sl).length (lsRank (famL R inU Sl))) τ ∧
      Frm (ScanVar v) (ScanArr d) σ τ) σ := by
  obtain ⟨hs1, hs2⟩ := hin.sep
  have hlsN : ls.length ≤ N := by
    have e := congrArg List.length hqo
    rw [List.length_take, length_tab, hQO] at e
    omega
  -- the lists of the batch
  set Sl' : CellsL n := eligibleL N r' (ls.take j) with hSl'
  have hSS : S = toCells Sl' := by rw [hpre.batch, hj]
  have hwf' : WF Sl' := wf_eligibleL_take hwf N r' j
  have hSlm : Sl = Sl'.map (·.map Fin.val) := hSl
  set nr := (recvL R inU Sl).length with hnr
  set np := (incidL R inU Sl).length with hnp
  have hbd := hL.length_incidL_le hin.edges Sl' inU
  rw [← hSlm, ← hR, sum_deg_flatten X hwf', ← hSS, ← hD] at hbd
  have hM : Sl.length = S.length := by rw [hSlm, hSS, List.length_map, length_toCells]
  have hnrN : nr ≤ N := by rw [hnr, hR, hinU]; exact (length_recvL_le _).trans hUN
  set Post := CellsOut v d n (recvL R inU Sl) (tab nr (lsRank (famL R inU Sl))) with hPostd
  have hPost : ∀ A, d + 24 ≠ A ∧ d + 25 ≠ A ∧ d + 26 ≠ A → ∀ ρ : HState, Post ρ →
      Post (ρ.free A) := fun A hA ρ h => h.free hA
  -- the three scopes
  rw [scanCode]
  refine (wp_scope_post (B := 30 * (ls.length + Naming.size S + D + 1) + 30 * D + 18 +
      (161 * (2 * D + S.length + 1) + 83 * D + 62) + 2 * D + 2)
    (V := ScanVar v) (As := fun B => (ScanArr d B ∨ B = d + 32) ∨ B = d + 31) (Post := Post)
    (hlive 30 le_rfl (by omega)) (hdead 30 le_rfl (by omega)) (by rw [hDv]; omega)
    (hPost _ ⟨by omega, by omega, by omega⟩) ?_).mono fun c τ ⟨hc, hP, hF⟩ =>
      ⟨by rw [hDv] at hc; omega, hP, hF.mono (fun x hx => hx)
        (fun B hB => by simp only [ScanArr] at hB ⊢; omega)⟩
  set σ₁ := σ.alloc (d + 30) (σ.var (v + 40)) with hσ₁
  have hl31 : d + 31 ∉ σ₁.live := by
    rw [hσ₁, HState.alloc_live, List.mem_cons, not_or]
    exact ⟨by omega, hlive 31 (by omega) (by omega)⟩
  have hu₁ : σ₁.used = σ.used + D := by
    rw [hσ₁, HState.used_alloc _ (hlive 30 le_rfl (by omega)), hDv]
  refine (wp_scope_post (B := 30 * (ls.length + Naming.size S + D + 1) + 30 * D + 18 +
      (161 * (2 * D + S.length + 1) + 83 * D + 62) + D + 1)
    (V := ScanVar v) (As := fun B => ScanArr d B ∨ B = d + 32) (Post := Post) hl31
    (by simp [hσ₁, hdead 31 (by omega) (by omega)])
    (by rw [hu₁, show σ₁.var (v + 40) = D from hDv]; omega)
    (hPost _ ⟨by omega, by omega, by omega⟩) ?_).mono fun c τ ⟨hc, hP, hF⟩ =>
      ⟨by rw [show σ₁.var (v + 40) = D from hDv] at hc; omega, hP, hF⟩
  set σ₂ := σ₁.alloc (d + 31) (σ₁.var (v + 40)) with hσ₂
  have hl32 : d + 32 ∉ σ₂.live := by
    rw [hσ₂, HState.alloc_live, List.mem_cons, not_or, hσ₁, HState.alloc_live, List.mem_cons,
      not_or]
    exact ⟨by omega, by omega, hlive 32 (by omega) (by omega)⟩
  have hu₂ : σ₂.used = σ.used + 2 * D := by
    rw [hσ₂, HState.used_alloc _ hl31, hu₁, show σ₁.var (v + 40) = D from hDv]; ring
  refine (wp_scope_post (B := 30 * (ls.length + Naming.size S + D + 1) + 30 * D + 18 +
      (161 * (2 * D + S.length + 1) + 83 * D + 62))
    (V := ScanVar v) (As := ScanArr d) (Post := Post) hl32
    (by simp [hσ₂, hσ₁, hdead 32 (by omega) (by omega)])
    (by rw [hu₂, show σ₂.var (v + 40) = D from hDv]; omega)
    (hPost _ ⟨by omega, by omega, by omega⟩) ?_).mono fun c τ ⟨hc, hP, hF⟩ =>
      ⟨by rw [show σ₂.var (v + 40) = D from hDv] at hc; omega, hP, hF⟩
  set σ₃ := σ₂.alloc (d + 32) (σ₂.var (v + 40)) with hσ₃
  have hv₃ : ∀ x, σ₃.var x = σ.var x := fun x => rfl
  have ha₃ : ∀ B, B ≠ d + 30 → B ≠ d + 31 → B ≠ d + 32 → σ₃.arr B = σ.arr B :=
    fun B h1 h2 h3 => by simp [hσ₃, hσ₂, hσ₁, h1, h2, h3]
  have hr₃ : ∀ i, 30 ≤ i → i ≤ 32 → σ₃.arr (d + i) = List.replicate D 0 := fun i h1 h2 => by
    rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32) with rfl | rfl | rfl <;>
      simp [hσ₃, hσ₂, hσ₁, hDv]
  have hlive₃ : σ₃.live = (d + 32) :: (d + 31) :: (d + 30) :: σ.live := rfl
  have hu₃ : σ₃.used = σ.used + 3 * D := by
    rw [hσ₃, HState.used_alloc _ hl32, hu₂, show σ₂.var (v + 40) = D from hDv]; ring
  have hin₃ : Inner w t a v d n X es σ₃ :=
    ⟨hin.rows.congr rfl rfl rfl (ha₃ _ (by omega) (by omega) (by omega))
      (ha₃ _ (by omega) (by omega) (by omega)) (ha₃ _ (by omega) (by omega) (by omega)),
      hin.sep, hin.words, hin.edges⟩
  -- the scan
  rw [wp_seq]
  refine (hSc w t a v d n N r' X es U ls S σ₃ hNn hlsN hin₃ h20
    ⟨hpre.cut, hpre.batch, hpre.size, hpre.cnt, hpre.pr⟩ hwf h25v
    (by rw [ha₃ _ (by omega) (by omega) (by omega)]; exact hqv)
    (by rw [ha₃ _ (by omega) (by omega) (by omega)]; exact hqo)
    (by rw [ha₃ _ (by omega) (by omega) (by omega)]; exact hum)
    (by rw [ha₃ _ (by omega) (by omega) (by omega)]; exact hseen) (hDv.trans hD)
    (fun i h1 h2 => by rw [hr₃ i h1 h2, List.length_replicate]; exact hDv.symm)).mono
    fun c₁ ρs ⟨hc₁, h41s, h42s, h43s, h30s, h31s, h32s, hseens, hFs⟩ => ?_
  have e35 : σ₃.var (v + 35) = j := hj
  rw [e35, ← hR, ← hinU, ← hSl] at h41s h42s h30s h31s h32s hseens
  rw [h42s] at h30s h31s
  rw [h41s] at h32s
  rw [show σ₃.var (v + 40) = D from hDv] at hc₁
  have hvs : ∀ x, (x < v + 41 ∨ v + 60 ≤ x) → ρs.var x = σ.var x := fun x hx =>
    hFs.ext.var x (by omega)
  have has : ∀ B, B ≠ d + 24 → (B < d + 30 ∨ d + 32 < B) → ρs.arr B = σ.arr B :=
    fun B h1 h2 => by rw [hFs.ext.arr B (by omega), ha₃ B (by omega) (by omega) (by omega)]
  have hlens : ∀ i, 30 ≤ i → i ≤ 32 → (ρs.arr (d + i)).length = D := fun i h1 h2 => by
    rw [hFs.len, hr₃ i h1 h2, List.length_replicate]
  set PL := ρs.arr (d + 30) with hPLd
  have hPLget : ∀ k < np, PL.getD k 0 = (pairLocs R inU Sl).getD k 0 := fun k hk => by
    rw [← h30s, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk]
  have hkey : ∀ i < np, i < D ∧ PL.getD i 0 < nr := fun i hi =>
    ⟨by omega, by rw [hPLget i hi]; exact getD_pairLocs_lt hi⟩
  have hKEY : ρs.arr (d + 30) = tab D fun k => PL.getD k 0 :=
    (eq_tab (hlens 30 le_rfl (by omega))).trans
      (tab_congr fun i _ => by rw [List.getD_eq_getElem?_getD])
  have hls : ρs.live = σ₃.live := by rw [hFs.ext.live, List.nil_append]
  have hus : ρs.used = σ.used + 3 * D := by rw [hFs.ext.used, hu₃]; rfl
  have hlsA : ∀ i, 33 ≤ i → i < 100 → d + i ∉ ρs.live := fun i h1 h2 => by
    rw [hls, hlive₃]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hlive i (by omega) h2⟩
  refine sortIdxProg_wp (t := v + 140) (nv := v + 42) (kv := v + 41) (KEY := d + 30)
    (IN := d + 33) (C := d + 34) (OUT := d + 35) (m := D) (N := np) (K := nr)
    (key := fun k => PL.getD k 0) (σ := ρs) hkey (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hus]; omega)
    (hlsA 33 le_rfl (by omega)) (hlsA 35 (by omega) (by omega)) (hlsA 34 (by omega) (by omega))
    h42s h41s hKEY fun τ₀ hτ => ?_
  have hv₀ : ∀ x, (x < v + 41 ∨ v + 60 ≤ x ∧ (x < v + 140 ∨ v + 145 < x)) →
      τ₀.var x = σ.var x := fun x hx => by
    rw [hτ.keeps.var x (by unfold Scratch; omega), hvs x (by omega)]
  have hv₀' : ∀ x, v + 41 ≤ x → x < v + 60 → τ₀.var x = ρs.var x := fun x h1 h2 =>
    hτ.keeps.var x (by unfold Scratch; omega)
  have ha₀ : ∀ B, B ≠ d + 33 → B ≠ d + 34 → B ≠ d + 35 → τ₀.arr B = ρs.arr B :=
    fun B h1 h2 h3 => hτ.keeps.arr B (by omega)
  have hfl : (famL R inU Sl).length = nr := length_famL
  have hsl : (sortIdx (fun k => (pairLocs R inU Sl).getD k 0) nr np).length = np :=
    length_sortIdx fun i hi => getD_pairLocs_lt hi
  have hff : (famL R inU Sl).flatten.length = np := by
    rw [← hL.famL_flatten_eq R inU Sl, List.length_map, hsl]
  refine (fam_wp (n := n) (nr := nr) (np := np) (M := S.length) (PL := PL)
    (PC := (incidL R inU Sl).map Prod.snd) (fam := famL R inU Sl) (RV := recvL R inU Sl)
    hBF hW hs1 (by rw [hv₀ _ (by omega)]; exact hin.rows.var_one)
    (by rw [hv₀' _ (by omega) (by omega), h41s]) (by rw [hv₀' _ (by omega) (by omega), h42s])
    (by rw [hv₀' _ (by omega) (by omega), h43s, h41s])
    (by rw [hv₀ _ (by omega)]; exact hpre.cnt) (fun k hk => (hkey k hk).2) hτ.out hτ.ends
    (by rw [ha₀ _ (by omega) (by omega) (by omega), h31s]; simp [hnp]) (by rw [List.length_map])
    hfl hff (fun l hl x hx => by rw [← hM]; exact lt_of_mem_famL hl hx)
    (by rw [sortIdx_congr hPLget]; exact hL.famL_flatten_eq R inU Sl)
    (fun j' _ => by
      split_ifs with h0
      · subst h0; simp [offs]
      · rw [keyed_congr fun x hx => hPLget x (List.mem_range.1 hx)]
        exact hL.off_keyed_eq R inU Sl j')
    (fun i h1 h2 => by
      rw [hτ.live]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, by omega, hlsA i (by omega) h2⟩)
    (fun i h1 h2 => by
      rw [ha₀ _ (by omega) (by omega) (by omega), has _ (by omega) (by omega)]
      exact hdead i (by omega) h2)
    (by rw [hτ.used, hus]; omega) rfl
    (fun y hy => by rw [hR, hinU] at hy; exact (lt_of_mem_recvL hy).1) nodup_recvL
    (by rw [ha₀ _ (by omega) (by omega) (by omega)]; exact h32s)
    (by rw [ha₀ _ (by omega) (by omega) (by omega), has _ (by omega) (by omega), hQV]; omega)
    (by rw [ha₀ _ (by omega) (by omega) (by omega), has _ (by omega) (by omega), hQO]; omega)
    (by rw [ha₀ _ (by omega) (by omega) (by omega), hFs.len, ha₃ _ (by omega) (by omega)
      (by omega), hseen, List.length_replicate])
    (fun y hy hyR => by rw [ha₀ _ (by omega) (by omega) (by omega)]; exact hseens y hy hyR)).mono
    fun c₂ τ' ⟨hc₂, hP₂, hF₂⟩ => ⟨by omega, ?_, ?_⟩
  · exact ((hP₂.free ⟨by omega, by omega, by omega⟩).free ⟨by omega, by omega, by omega⟩).free
      ⟨by omega, by omega, by omega⟩
  · have h0 : ρs.arr (d + 33) = [] ∧ ρs.arr (d + 34) = [] ∧ ρs.arr (d + 35) = [] :=
      ⟨by rw [has _ (by omega) (by omega)]; exact hdead 33 (by omega) (by omega),
        by rw [has _ (by omega) (by omega)]; exact hdead 34 (by omega) (by omega),
        by rw [has _ (by omega) (by omega)]; exact hdead 35 (by omega) (by omega)⟩
    refine (hFs.trans (frm_sortIdx hτ hF₂ h0)).mono (fun x hx => ?_) (fun B hB => ?_)
    · simp only [ScanVar, TailVar, Scratch] at hx ⊢; omega
    · simp only [ScanArr, FamArr] at hB ⊢; omega

end GraphLinear.NamingMachine.SendScan
