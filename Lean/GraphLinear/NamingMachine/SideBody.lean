import GraphLinear.NamingMachine.SideLinks

/-!
# The passes of the preparation of a side on the word RAM

anchors def::sides. With the cutoff in `v + 40` and the lists `LA`, `LB` allocated, the passes of
the preparation of a side `S = V_i`: the split of `S` into `A` and `B` (`splitPass`), the
ranking of `B` with the marks of `B₀` (`bBlock`), the ranking of `A` with `W` and the cells `P`
(`aBlock`), and the flag of the size and cell tests (`flag`). `body_wp` gives the values of
def::sides and the frame.
-/

namespace GraphLinear.NamingMachine.SidePrep

open Finset Scales Input Structured Pilot Routines GraphLinear.Refine
open SideLists SideClass SideBridge SideSplit SideRows SideB SideA SideLinks SideRead
open Naming (sideOf sideSet r₀)
open scoped Classical

variable {w n : ℕ}

/-- The flag `v + 4 := (10 |A| ≥ N) ∧ (10 |B| ≥ N) ∧` no large class of `B` or `A`. -/
def flag (v : ℕ) : Stmt :=
  .seq (.alu .mul (v + 49) (v + 46) (v + 42)) <| .seq (.alu .lt (v + 50) (v + 49) (v + 20)) <|
  .seq (.alu .mul (v + 51) (v + 46) (v + 43)) <| .seq (.alu .lt (v + 52) (v + 51) (v + 20)) <|
  .seq (.alu .add (v + 53) (v + 50) (v + 52)) <| .seq (.alu .add (v + 53) (v + 53) (v + 47)) <|
  .seq (.alu .add (v + 53) (v + 53) (v + 70)) (.alu .eq (v + 4) (v + 53) (v + 41))

/-- The passes after the allocation of `LA` (`d + 30`) and `LB` (`d + 31`). -/
def body (t a v d : ℕ) : Stmt :=
  .seq (splitPass t a v d (d + 20) (d + 30) (d + 31) (d + 21)) <|
  .seq (bBlock t a v d) <| .seq (aBlock t a v d) (flag v)

/-- The flag: `v + 4 := 1` iff `N ≤ 10 nA`, `N ≤ 10 nB` and both counts of large classes
vanish. -/
theorem flag_wp {v N nA nB bB bA : ℕ} {σ : HState} (h46 : σ.var (v + 46) = 10)
    (h42 : σ.var (v + 42) = nA) (h43 : σ.var (v + 43) = nB) (h20 : σ.var (v + 20) = N)
    (h47 : σ.var (v + 47) = bB) (h70 : σ.var (v + 70) = bA) (h41 : σ.var (v + 41) = 0)
    (hw : 12 * N + 2 < 2 ^ w) (hA : nA ≤ N) (hB : nB ≤ N) (hbB : bB ≤ N)
    (hbA : bA ≤ N) :
    WP w (flag v) (fun c τ => c = 8 ∧
      τ.var (v + 4) = (if (N ≤ 10 * nA ∧ N ≤ 10 * nB) ∧ (bB = 0 ∧ bA = 0) then 1 else 0) ∧
      Frm (fun x => x = v + 4 ∨ v + 49 ≤ x ∧ x ≤ v + 53) (fun _ => False) σ τ) σ := by
  have hcore : WP w (flag v) (fun c τ => c = 8 ∧
      τ.var (v + 4) = (if (N ≤ 10 * nA ∧ N ≤ 10 * nB) ∧ (bB = 0 ∧ bA = 0) then 1 else 0)) σ := by
    wp_simp [flag, h46, h42, h43, h20, h47, h70, h41]
    refine ⟨by omega, by split_ifs <;> omega, by omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, ?_⟩
    split_ifs <;> omega
  exact (wp_frm hcore (fun x h => by simp only [flag, Stmt.Assigns] at h; omega)
    (fun B h => by simp [flag, Stmt.Writes] at h) (fun B h => by simp [flag, scopesArr] at h)
    (fun B => by simp [flag, Stmt.Pushes]) (by simp [flag, Stmt.Reads])
    (by simp [flag, Stmt.Prints]) (by simp [flag, Stmt.Moves])).mono
    fun c τ ⟨⟨hc, h4⟩, hf⟩ => ⟨hc, h4, hf⟩

/-- The values of the passes of a side. -/
structure BodyOut (v d n : ℕ) (X : Graph n) (es : List (Fin n × Fin n)) (i : ℕ)
    (τ : HState) : Prop where
  flag : τ.var (v + 4) =
    if (#(sideSet X i) ≤ 10 * (listA X es i).length ∧
        #(sideSet X i) ≤ 10 * (listB X es i).length) ∧
      (badK (below (keyB X es i) (listB X es i)) (#(sideSet X i) / 2 ^ r₀) #(sideSet X i) = 0 ∧
        badK (below (keyA X es i) (listA X es i)) (#(sideSet X i) / 2 ^ r₀)
          #(sideSet X i) = 0) then 1 else 0
  mB : τ.arr (d + 21) = marksOf n (listB X es i)
  mB0 : τ.arr (d + 22) = marksOf n (listB₀ X es i)
  um : τ.arr (d + 23) = marksOf n (restA X es i).flatten
  nu : τ.var (v + 24) = (restA X es i).flatten.length
  nq : τ.var (v + 25) = (restA X es i).length
  qv : (τ.arr (d + 25)).take (restA X es i).flatten.length = cellVals (restA X es i)
  qo : (τ.arr (d + 26)).take ((restA X es i).length + 1) =
    tab ((restA X es i).length + 1) (cellOffs (restA X es i))

theorem body_wp {t a v d i : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {ρ : HState}
    (hi : i < 2) (hes : IsEdgeList X es) (hrows : HasRows t a n (Incidence.vals es) ρ)
    (hsep : Dense.Sep t a v d) (hside : ρ.arr d = sideTab X) (hvs : ρ.arr (d + 20) = sideOrder X)
    (h20 : ρ.var (v + 20) = #(sideSet X i)) (h21 : ρ.var (v + 21) = sideStart X i)
    (h40 : ρ.var (v + 40) = #(sideSet X i) / 2 ^ r₀) (h41 : ρ.var (v + 41) = 0)
    (h44 : ρ.var (v + 44) = 32) (h46 : ρ.var (v + 46) = 10)
    (hcl : ∀ j, 21 ≤ j → j ≤ 23 → ρ.arr (d + j) = tab n fun _ => 0)
    (hQV : (ρ.arr (d + 25)).length = #(sideSet X i))
    (hQO : (ρ.arr (d + 26)).length = #(sideSet X i) + 1)
    (hLA : ρ.arr (d + 30) = tab #(sideSet X i) fun _ => 0)
    (hLB : ρ.arr (d + 31) = tab #(sideSet X i) fun _ => 0)
    (hdead : ∀ j, 32 ≤ j → j ≤ 36 → d + j ∉ ρ.live ∧ ρ.arr (d + j) = [])
    (hw : 2 * es.length + 2 < 2 ^ w) (hwn : 32 * n + 2 < 2 ^ w)
    (hcap : ρ.used + 4 * #(sideSet X i) + 2 < 2 ^ w) :
    WP w (body t a v d) (fun c τ =>
      c ≤ 24 * ∑ x ∈ sideSet X i, deg X x + 161 * #(sideSet X i) + 86 ∧
      BodyOut v d n X es i τ ∧
      Frm (fun x => x = v + 4 ∨ x = v + 24 ∨ x = v + 25 ∨ v + 40 ≤ x ∧ x < v + 200)
        (fun B => d + 21 ≤ B ∧ B ≤ d + 23 ∨ B = d + 25 ∨ B = d + 26 ∨
          d + 30 ≤ B ∧ B < d + 100) ρ τ) ρ := by
  obtain ⟨hs1, hs2⟩ := hsep
  set N := #(sideSet X i) with hNdef
  have hNn : N ≤ n := Naming.sideSet_subset_card X i
  have hSl : (sideList X i).length = N := length_sideList X i
  have hst : sideStart X i + N ≤ n := by
    have := Naming.card_sideSet_add X
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [sideStart] <;> omega
  have hoff := off_rows es
  have hD := sum_deg_sideList X i
  have hsumS : ((sideList X i).map Fin.val |>.map (Incidence.deg (rowsH es))).sum =
      ∑ x ∈ sideSet X i, deg X x := by rw [sum_deg_row hes, hD]
  rw [body, wp_seq]
  refine (splitPass_wp (xs := (sideList X i).map Fin.val) (NL := N) (n := n)
    (st := sideStart X i) (H := rowsH es) hs1 hrows.var_one (by simpa [hSl] using h20) h21
    (fun j hj => by
      simp only [List.length_map] at hj
      rw [hvs, getElem?_sideOrder X hi hj, List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt)
    (by rw [hside, sideTab, length_tab]) (by simp [hSl]) hLA hLB
    (by simpa using hcl 21 le_rfl (by norm_num)) hrows.offs hrows.placed.2.2
    (fun x hx y hy => lt_of_mem_row hes hx hy)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (by omega) (by rw [hoff]; exact hw) (by omega) (by omega)).mono
    fun c₁ ρ₁ ⟨hc₁, h42, h43, h45, hLA₁, hLB₁, hMB₁, hf₁⟩ => ?_
  rw [hside, filter_evenS] at h42 hLA₁
  rw [hside, filter_oddS] at h43 hLB₁ hMB₁
  simp only [List.length_map] at h42 h43
  have hAB := length_listA_add (X := X) (es := es) (i := i)
  have hv₁ : ∀ x, ¬ (x = v + 42 ∨ x = v + 43 ∨ x = v + 45 ∨ v + 80 ≤ x ∧ x < v + 110) →
      ρ₁.var x = ρ.var x := hf₁.ext.var
  have ha₁ : ∀ B, ¬ (B = d + 30 ∨ B = d + 31 ∨ B = d + 21) → ρ₁.arr B = ρ.arr B := hf₁.ext.arr
  have hrows₁ : HasRows t a n (Incidence.vals es) ρ₁ :=
    hrows.ext hf₁.ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [wp_seq]
  refine (bBlock_wp (N := N) (c := N / 2 ^ r₀) (l := listB X es i) hes hrows₁ ⟨hs1, hs2⟩
    (by rw [hv₁ _ (by omega), h20]) (by rw [hv₁ _ (by omega), h40])
    (by rw [hv₁ _ (by omega), h41]) (by rw [hv₁ _ (by omega), h44]) nodup_listB (by omega)
    hNn h43 hLB₁ hMB₁ (by rw [ha₁ _ (by omega)]; exact hcl 22 (by norm_num) (by norm_num))
    (by rw [hf₁.len]; exact hQO)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rw [hf₁.ext.live]
      rcases hB with rfl | rfl | rfl | rfl
      · exact ⟨(hdead 32 le_rfl (by norm_num)).1, by
          rw [ha₁ _ (by omega)]; exact (hdead 32 le_rfl (by norm_num)).2⟩
      · exact ⟨(hdead 34 (by norm_num) (by norm_num)).1, by
          rw [ha₁ _ (by omega)]; exact (hdead 34 (by norm_num) (by norm_num)).2⟩
      · exact ⟨(hdead 35 (by norm_num) (by norm_num)).1, by
          rw [ha₁ _ (by omega)]; exact (hdead 35 (by norm_num) (by norm_num)).2⟩
      · exact ⟨(hdead 36 (by norm_num) le_rfl).1, by
          rw [ha₁ _ (by omega)]; exact (hdead 36 (by norm_num) le_rfl).2⟩)
    hw hwn (by rw [hf₁.ext.used]; simpa using hcap)).mono
    fun c₂ ρ₂ ⟨hc₂, h47, h22, hf₂⟩ => ?_
  have hv₂ : ∀ x, ¬ (x = v + 47 ∨ v + 60 ≤ x ∧ x < v + 146) → ρ₂.var x = ρ₁.var x :=
    hf₂.ext.var
  have ha₂ : ∀ B, ¬ (B = d + 22 ∨ B = d + 26 ∨ B = d + 32 ∨ d + 34 ≤ B ∧ B ≤ d + 36) →
      ρ₂.arr B = ρ₁.arr B := hf₂.ext.arr
  have hrows₂ : HasRows t a n (Incidence.vals es) ρ₂ :=
    hrows₁.ext hf₂.ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hl₂ : ρ₂.live = ρ.live := by rw [hf₂.ext.live, hf₁.ext.live]; rfl
  have hlen₂ : ∀ B, (ρ₂.arr B).length = (ρ.arr B).length := fun B => by
    rw [hf₂.len, hf₁.len]
  rw [wp_seq]
  refine (aBlock_wp (N := N) (c := N / 2 ^ r₀) (l := listA X es i) (m := listB₀ X es i) hes
    hrows₂ ⟨hs1, hs2⟩
    (by rw [hv₂ _ (by omega), hv₁ _ (by omega), h20])
    (by rw [hv₂ _ (by omega), hv₁ _ (by omega), h40])
    (by rw [hv₂ _ (by omega), hv₁ _ (by omega), h41])
    (by rw [hv₂ _ (by omega), hv₁ _ (by omega), h44]) (by omega) hNn keyA_lt
    (by rw [hv₂ _ (by omega)]; exact h42) (by rw [ha₂ _ (by omega)]; exact hLA₁) h22
    (by rw [ha₂ _ (by omega), ha₁ _ (by omega)]; exact hcl 23 (by norm_num) le_rfl)
    (by rw [hlen₂]; exact hQV) (by rw [hlen₂]; exact hQO)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rw [hl₂]
      have h0 : ∀ j, 33 ≤ j → j ≤ 36 → ρ₂.arr (d + j) = [] := fun j h1 h2 =>
        List.eq_nil_of_length_eq_zero (by rw [hlen₂, (hdead j (by omega) h2).2]; rfl)
      rcases hB with rfl | rfl | rfl | rfl
      · exact ⟨(hdead 33 (by norm_num) (by norm_num)).1, h0 33 le_rfl (by norm_num)⟩
      · exact ⟨(hdead 34 (by norm_num) (by norm_num)).1, h0 34 (by norm_num) (by norm_num)⟩
      · exact ⟨(hdead 35 (by norm_num) (by norm_num)).1, h0 35 (by norm_num) (by norm_num)⟩
      · exact ⟨(hdead 36 (by norm_num) le_rfl).1, h0 36 (by norm_num) le_rfl⟩)
    hw hwn (by rw [hf₂.ext.used, hf₁.ext.used]; simpa using hcap)).mono
    fun c₃ ρ₃ ⟨hc₃, h70, h24, h25, hqv, hqo, h23, hf₃⟩ => ?_
  have hv₃ : ∀ x, ¬ (x = v + 24 ∨ x = v + 25 ∨ x = v + 48 ∨ v + 60 ≤ x ∧ x < v + 146) →
      ρ₃.var x = ρ₂.var x := hf₃.ext.var
  have ha₃ : ∀ B, ¬ (B = d + 23 ∨ B = d + 25 ∨ B = d + 26 ∨ d + 33 ≤ B ∧ B ≤ d + 36) →
      ρ₃.arr B = ρ₂.arr B := hf₃.ext.arr
  have e46 : ρ₃.var (v + 46) = 10 := by
    rw [hv₃ _ (by omega), hv₂ _ (by omega), hv₁ _ (by omega), h46]
  have e42 : ρ₃.var (v + 42) = (listA X es i).length := by
    rw [hv₃ _ (by omega), hv₂ _ (by omega), h42]
  have e43 : ρ₃.var (v + 43) = (listB X es i).length := by
    rw [hv₃ _ (by omega), hv₂ _ (by omega), h43]
  have e20 : ρ₃.var (v + 20) = N := by
    rw [hv₃ _ (by omega), hv₂ _ (by omega), hv₁ _ (by omega), h20]
  have e41 : ρ₃.var (v + 41) = 0 := by
    rw [hv₃ _ (by omega), hv₂ _ (by omega), hv₁ _ (by omega), h41]
  have e47 : ρ₃.var (v + 47) = badK (below (keyB X es i) (listB X es i)) (N / 2 ^ r₀) N := by
    rw [hv₃ _ (by omega)]; exact h47
  have hbB := (le_bel (bel := below (keyB X es i) (listB X es i)) (N := N) (c := N / 2 ^ r₀)
    (fun k => below_mono (by omega)) below_zero N).2.2.2
  have hbA : badK (below (nbrCount X (listB₀ X es i).toFinset) (listA X es i)) (N / 2 ^ r₀) N
      ≤ N := (le_bel (bel := below (keyA X es i) (listA X es i)) (N := N) (c := N / 2 ^ r₀)
    (fun k => below_mono (by omega)) below_zero N).2.2.2
  refine (flag_wp e46 e42 e43 e20 e47 h70 e41 (by omega) (by omega) (by omega) hbB hbA).mono
    fun c₄ ρ₄ ⟨hc₄, h4, hf₄⟩ => ?_
  have hv₄ : ∀ x, ¬ (x = v + 4 ∨ v + 49 ≤ x ∧ x ≤ v + 53) → ρ₄.var x = ρ₃.var x :=
    hf₄.ext.var
  have ha₄ : ∀ B, ρ₄.arr B = ρ₃.arr B := fun B => hf₄.ext.arr B id
  have hDA := sum_deg_listA_le (X := X) (es := es) (i := i)
  have hDB := sum_deg_listB_le (X := X) (es := es) (i := i)
  rw [hsumS] at hc₁
  simp only [List.length_map, hSl] at hc₁
  have hlq : (restA X es i).length =
      (selK (below (nbrCount X (listB₀ X es i).toFinset) (listA X es i)) N N).length := by
    rw [restA, List.length_map]; rfl
  refine ⟨by omega, ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha₄, ha₃ _ (by omega), ha₂ _ (by omega)]; exact hMB₁
  · rw [ha₄, ha₃ _ (by omega)]; exact h22
  · rw [ha₄]; exact h23
  · rw [hv₄ _ (by omega)]; exact h24
  · rw [hv₄ _ (by omega), h25, hlq]
  · rw [ha₄]; exact hqv
  · rw [ha₄, hlq, hqo]
    exact tab_congr fun j _ => (cellOffs_restA j).symm
  · exact (((hf₁.trans hf₂).trans hf₃).trans hf₄).mono (fun x hx => by
        clear hc₁ hc₂ hc₃ hc₄ hDA hDB
        omega)
      (fun B hB => by
        clear hc₁ hc₂ hc₃ hc₄ hDA hDB
        simp only [or_false] at hB
        omega)

end GraphLinear.NamingMachine.SidePrep
