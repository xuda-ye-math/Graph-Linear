import GraphLinear.NamingMachine.SendTail

/-!
# The family of the words and the end of the send on the word RAM

The part of `Procs.send` after the sort of the incidences by the receiver: the scopes of the
family `E` (`d + 36`, `np` cells) and of its offsets `OFF` (`d + 37`, `nr + 1` cells), the pass
`buildFam`, the scope of the ranks (`d + 38`, `nr` cells) and the end of the send (`tail_wp`).
`fam_wp`: when the sorted incidences list the family `fam` of the words and its offsets, the new
cells `CellsOut` result, in at most `161 (nr + np + M + 1) + 11 np + 72 nr + 62` operations.
-/

namespace GraphLinear.NamingMachine.SendFam

open Finset Input Structured Structured.Incidence Routines GraphLinear.NamingMachine
open SendTail

variable {w : ℕ}

/-- The code of the send after the sort of the incidences. -/
def famCode (P : Procs) (t v d : ℕ) : Stmt :=
  .scope (d + 36) (v + 42) <| .scope (d + 37) (v + 43) <|
    .seq (P.buildFam t v d) <| .scope (d + 38) (v + 41) <| tailCode P t v d

/-- The arrays written after the sort of the incidences. -/
def FamArr (d B : ℕ) : Prop :=
  d + 24 ≤ B ∧ B ≤ d + 26 ∨ d + 36 ≤ B ∧ B ≤ d + 41 ∨ d + 80 ≤ B ∧ B ≤ d + 99

/-- **The family of the words and the end of the send**: from the incidences sorted by the
local index of the receiver (`PL`, `PC`, the sort in `d + 35`, its block ends in `d + 34`) that
list the family `fam` and its offsets, the new cells. -/
theorem fam_wp {P : Procs} (hBF : BuildFamSpec P.buildFam) (hW : WriteCellsSpec P.writeCells)
    {t v d n nr np M : ℕ} {PL PC : List ℕ} {fam : List (List ℕ)} {RV : List ℕ} {τ₀ : HState}
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hone : τ₀.var (t + 4) = 1)
    (h41 : τ₀.var (v + 41) = nr) (h42 : τ₀.var (v + 42) = np) (h43 : τ₀.var (v + 43) = nr + 1)
    (h37 : τ₀.var (v + 37) = M) (hPL : ∀ k < np, PL.getD k 0 < nr)
    (h35 : τ₀.arr (d + 35) = sortIdx (fun k => PL.getD k 0) nr np)
    (h34 : τ₀.arr (d + 34) =
      tab nr (fun c => off (keyed (fun k => PL.getD k 0) (List.range np)) (c + 1)))
    (h31 : (τ₀.arr (d + 31)).take np = PC.take np) (hPC : PC.length = np)
    (hfl : fam.length = nr) (hff : fam.flatten.length = np) (hM : ∀ l ∈ fam, ∀ x ∈ l, x < M)
    (hfam : (sortIdx (fun k => PL.getD k 0) nr np).map (fun k => PC.getD k 0) = fam.flatten)
    (hoff : ∀ j, j < nr + 1 →
      (if j = 0 then 0 else off (keyed (fun k => PL.getD k 0) (List.range np)) j) = offs fam j)
    (hlive : ∀ i, 36 ≤ i → i < 100 → d + i ∉ τ₀.live)
    (hdead : ∀ i, 36 ≤ i → i < 100 → τ₀.arr (d + i) = [])
    (hcap : τ₀.used + 16 * (nr + np + M + 1) + 5 * nr + np + 1 < 2 ^ w)
    (hRV : RV.length = nr) (hRVn : ∀ y ∈ RV, y < n) (hRVd : RV.Nodup)
    (h32 : (τ₀.arr (d + 32)).take nr = RV) (h25 : nr ≤ (τ₀.arr (d + 25)).length)
    (h26 : nr + 1 ≤ (τ₀.arr (d + 26)).length) (h24 : (τ₀.arr (d + 24)).length = n)
    (hseen : ∀ y < n, y ∉ RV → (τ₀.arr (d + 24))[y]? = some 0) :
    WP w (famCode P t v d) (fun c τ =>
      c ≤ 161 * (nr + np + M + 1) + 11 * np + 72 * nr + 62 ∧
      CellsOut v d n RV (tab nr (lsRank fam)) τ ∧ Frm (TailVar v) (FamArr d) τ₀ τ) τ₀ := by
  have hl36 := hlive 36 le_rfl (by omega)
  have hl37 := hlive 37 (by omega) (by omega)
  have hl38 := hlive 38 (by omega) (by omega)
  have hPost : ∀ A, d + 24 ≠ A ∧ d + 25 ≠ A ∧ d + 26 ≠ A → ∀ ρ : HState,
      CellsOut v d n RV (tab nr (lsRank fam)) ρ →
        CellsOut v d n RV (tab nr (lsRank fam)) (ρ.free A) := fun A hA ρ h => h.free hA
  rw [famCode]
  refine (wp_scope_post (B := 161 * (nr + np + M + 1) + 10 * np + 72 * nr + 61)
    (V := TailVar v) (As := fun B => FamArr d B ∨ B = d + 37)
    (Post := CellsOut v d n RV (tab nr (lsRank fam))) hl36
    (hdead 36 le_rfl (by omega)) (by rw [h42]; omega) (hPost _ ⟨by omega, by omega, by omega⟩)
    ?_).mono fun c ρ ⟨hc, hP, hF⟩ => ⟨by rw [h42] at hc; omega, hP, hF.mono (fun x hx => hx)
      (fun B hB => by simp only [FamArr] at hB ⊢; omega)⟩
  set σ₁ := τ₀.alloc (d + 36) (τ₀.var (v + 42)) with hσ₁
  have hl37' : d + 37 ∉ σ₁.live := by
    rw [hσ₁, HState.alloc_live, List.mem_cons, not_or]; exact ⟨by omega, hl37⟩
  refine (wp_scope_post (B := 161 * (nr + np + M + 1) + 10 * np + 71 * nr + 59)
    (V := TailVar v) (As := FamArr d) (Post := CellsOut v d n RV (tab nr (lsRank fam))) hl37'
    (by simp [hσ₁, hdead 37 (by omega) (by omega)])
    (by rw [hσ₁, HState.used_alloc _ hl36]; simp only [HState.alloc_var, h42, h43]; omega)
    (hPost _ ⟨by omega, by omega, by omega⟩) ?_).mono fun c ρ ⟨hc, hP, hF⟩ =>
      ⟨by simp only [hσ₁, HState.alloc_var, h43] at hc; omega, hP, hF⟩
  set σ₂ := σ₁.alloc (d + 37) (σ₁.var (v + 43)) with hσ₂
  have hv₂ : ∀ x, σ₂.var x = τ₀.var x := fun x => rfl
  have ha₂ : ∀ B, B ≠ d + 36 → B ≠ d + 37 → σ₂.arr B = τ₀.arr B := fun B h1 h2 => by
    simp [hσ₂, hσ₁, h1, h2]
  have hlive₂ : σ₂.live = (d + 37) :: (d + 36) :: τ₀.live := rfl
  have hu₂ : σ₂.used = τ₀.used + np + (nr + 1) := by
    rw [hσ₂, HState.used_alloc _ hl37', hσ₁, HState.used_alloc _ hl36]
    simp only [HState.alloc_var, h42, h43]
  rw [wp_seq]
  refine (hBF w t v d nr np PL PC σ₂ (by rw [hv₂, h41]) (by rw [hv₂, h42]) (by rw [hv₂, hone])
    hsep (by omega) hPL (by rw [ha₂ _ (by omega) (by omega), h35])
    (by rw [ha₂ _ (by omega) (by omega), h34]) (by rw [ha₂ _ (by omega) (by omega), h31]) hPC
    (by simp [hσ₂, hσ₁, h42]) (by simp [hσ₂, hσ₁, h43])).mono
    fun c₃ ρ₃ ⟨hc₃, h36₃, h37₃, hF₃⟩ => ?_
  have hv₃ : ∀ x, (x < v + 46 ∨ v + 60 ≤ x) → ρ₃.var x = τ₀.var x := fun x hx => by
    rw [hF₃.ext.var x (by omega), hv₂]
  have ha₃ : ∀ B, B ≠ d + 36 → B ≠ d + 37 → ρ₃.arr B = τ₀.arr B := fun B h1 h2 => by
    rw [hF₃.ext.arr B (by omega), ha₂ B h1 h2]
  have hlive₃ : ρ₃.live = (d + 37) :: (d + 36) :: τ₀.live := by
    rw [hF₃.ext.live, List.nil_append, hlive₂]
  have hu₃ : ρ₃.used = τ₀.used + np + (nr + 1) := by rw [hF₃.ext.used, hu₂]; rfl
  have hl38' : d + 38 ∉ ρ₃.live := by
    rw [hlive₃]; simp only [List.mem_cons, not_or]; exact ⟨by omega, by omega, hl38⟩
  refine (wp_scope_post (B := 161 * (nr + np + M + 1) + 60 * nr + 38)
    (V := TailVar v) (As := TailArr d) (Post := CellsOut v d n RV (tab nr (lsRank fam))) hl38'
    (by rw [ha₃ _ (by omega) (by omega)]; exact hdead 38 (by omega) (by omega))
    (by rw [hu₃, hv₃ _ (by omega), h41]; omega) (hPost _ ⟨by omega, by omega, by omega⟩)
    ?_).mono fun c₄ ρ₄ ⟨hc₄, hP₄, hF₄⟩ => ⟨by rw [hv₃ _ (by omega), h41] at hc₄; omega, hP₄,
      (hF₃.trans hF₄).mono (fun x hx => by simp only [TailVar] at hx ⊢; omega)
      (fun B hB => by simp only [TailArr, FamArr] at hB ⊢; omega)⟩
  set ρ := ρ₃.alloc (d + 38) (ρ₃.var (v + 41)) with hρ
  have hvρ : ∀ x, (x < v + 46 ∨ v + 60 ≤ x) → ρ.var x = τ₀.var x := fun x hx => by
    rw [hρ, HState.alloc_var]; exact hv₃ x hx
  have haρ : ∀ B, B ≠ d + 36 → B ≠ d + 37 → B ≠ d + 38 → ρ.arr B = τ₀.arr B :=
    fun B h1 h2 h3 => by simp only [hρ, HState.alloc_arr, h3, ↓reduceIte]; exact ha₃ B h1 h2
  refine tail_wp hW hsep (by rw [hvρ _ (by omega), hone]) (by rw [hvρ _ (by omega), h41])
    (by rw [hvρ _ (by omega), h42]) (by rw [hvρ _ (by omega), h37]) hfl hff hM ?_ ?_ ?_
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ hRV hRVn hRVd ?_ ?_ ?_ ?_ ?_
  · simp only [hρ, HState.alloc_arr, show d + 37 ≠ d + 38 by omega, ↓reduceIte, h37₃]
    exact tab_congr hoff
  · simp only [hρ, HState.alloc_arr, show d + 36 ≠ d + 38 by omega, ↓reduceIte, h36₃]
    exact hfam
  · simp only [hρ, HState.alloc_arr, ↓reduceIte, List.length_replicate]
    rw [hv₃ _ (Or.inl (by omega)), h41]
  · rw [hρ, HState.alloc_live, hlive₃]
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hlive i (by omega) h2⟩
  · rw [haρ _ (by omega) (by omega) (by omega)]; exact hdead i (by omega) h2
  · rw [hρ, HState.used_alloc _ hl38', hu₃, hv₃ _ (by omega), h41]; omega
  · rw [haρ _ (by omega) (by omega) (by omega)]; exact h32
  · rw [haρ _ (by omega) (by omega) (by omega)]; exact h25
  · rw [haρ _ (by omega) (by omega) (by omega)]; exact h26
  · rw [haρ _ (by omega) (by omega) (by omega)]; exact h24
  · intro y hy hyR
    rw [haρ _ (by omega) (by omega) (by omega)]; exact hseen y hy hyR

end GraphLinear.NamingMachine.SendFam
