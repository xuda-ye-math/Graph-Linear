import GraphLinear.Dense.CompleteFamily
import GraphLinear.Routines.CountingSortRun

/-!
# The ranks, the order of the components and the labelling

`rankOut_wp`: after the loop over the components, `rankOut` completes the offsets of the family
`famOf` (`rankSetup_wp`), ranks its lists by `listRankBody`, sorts the components stably by
the ranks of their records with `sortIdxProg`, and writes the labelling with `output`. The
labelling array lists the images of an admissible output of the residual completion
(`exists_output_of_order`). At most `161 (5 n + 4 m + 3) + 51 n + 40` operations.
-/

namespace GraphLinear.Dense.Complete

open Finset Input Residual Routines Routines.Tape Structured Structured.Incidence Pilot
open scoped Classical

variable {w : ℕ}

section

variable {n t v d : ℕ} {ρ : HState}

/-- **The last two offsets**: `ROFF[N] := p`, `ROFF[N + 1] := B`, `v + 25 := N + 1` and the
alphabet `v + 26 := n + 2 m + 1`. -/
theorem rankSetup_wp {N P B m2 : ℕ} {f : ℕ → ℕ} (hsep : t + 5 ≤ v ∨ v + 200 ≤ t)
    (hN : ρ.var (v + 9) = N) (hp : ρ.var (v + 22) = P) (hB : ρ.var (v + 20) = B)
    (h0 : ρ.var t = n) (hm : ρ.var (t + 1) = m2) (h1 : ρ.var (t + 4) = 1)
    (hR : ρ.arr (d + 21) = tab (N + 2) f) (hw : n + m2 + N + 2 < 2 ^ w) :
    WP w (rankSetup t v d) (fun c τ => (c ≤ 5 ∧ τ.var (v + 25) = N + 1 ∧
      τ.var (v + 26) = n + m2 + 1 ∧
      τ.arr (d + 21) = tab (N + 2) (fun i => if i = N + 1 then B else if i = N then P else f i)) ∧
      Keeps (win v 25 27) (· = d + 21) ρ τ ∧ τ.live = ρ.live ∧ τ.used = ρ.used) ρ := by
  refine wp_plain (s := rankSetup t v d) (win v 25 27) (· = d + 21) ?_
    (fun x hx => by simp only [rankSetup, Stmt.Assigns, false_or] at hx; simp only [win]; omega)
    (fun B hB => by simpa [rankSetup, Stmt.Writes] using hB)
    (by simp [rankSetup, Stmt.Pushes]) (by simp [rankSetup, Stmt.Reads])
    (by simp [rankSetup, Stmt.Prints]) (by simp [rankSetup, Stmt.Moves])
  wp_simp [rankSetup, hN, hp, hR, h1, hB, h0, hm, show t ≠ v + 25 by omega,
    show t ≠ v + 24 by omega, show t ≠ v + 22 by omega, show t ≠ v + 21 by omega]
  refine ⟨by rw [length_tab]; omega, by omega, by rw [length_tab]; omega, by omega, by omega,
    le_rfl, ?_⟩
  rw [set_tab, set_tab]
  refine tab_congr fun i _ => ?_
  simp only [Function.update_apply]

/-- **The ranks, the order and the labelling**, after the loop over the components. -/
theorem rankOut_wp {M a : ℕ} {X : Graph n} {es : List (Fin n × Fin n)} {I : Input n}
    {C : Relations.GraphCanonizer} {Ts : List (List (Fin n))} {σ₀ : HState}
    (hes : IsEdgeList X es) (hI : I.names.Nodup) (hTs : Listing X I Ts)
    (hc : Ctx w M t a v d n X es I Ts σ₀)
    (hP : LoopInv v d n X I C Ts (3 * n + 2 * es.length) σ₀ ρ Ts.length)
    (hnn : ρ.var (v + 6) = I.names.length)
    (hD3 : (ρ.arr (d + 3)).take I.names.length = I.names.map (·.val))
    (hD9 : (ρ.arr (d + 9)).length = n) :
    WP w (rankOut t v d) (fun c τ => c ≤ 161 * (5 * n + 4 * es.length + 3) + 51 * n + 40 ∧
      (∃ π : Equiv.Perm (Fin n),
        IsOutput (fun _ Y ρ => ρ = Relations.localCanon C Y) X I π ∧
          τ.arr (d + 9) = permWords π) ∧
      Keeps (win v 25 100) (fun A => A = d + 9 ∨ A = d + 21 ∨ (d + 22 ≤ A ∧ A < d + 50)) ρ τ ∧
      τ.live = ρ.live ∧ τ.used = ρ.used) ρ := by
  obtain ⟨hs1, hs2⟩ := hc.sep
  set N := Ts.length with hNdef
  set B := 3 * n + 2 * es.length with hBdef
  set ls := famOf X I C Ts B with hls
  set Mx := n + 2 * es.length + 1 with hMx
  have hv : ∀ x, ¬ win v 22 200 x → ρ.var x = σ₀.var x := hP.keeps.var
  have ha : ∀ A, ¬ LoopArrs d A → ρ.arr A = σ₀.arr A := hP.keeps.arr
  have hR := hc.rows
  have hNn : N ≤ n := hTs.length_le
  have hfl := hTs.flatten_le
  have hrest := card_rest hI
  have hflr := hTs.length_flatten
  have hcap := hc.cap
  have hrecB : recLen X I C Ts N ≤ B := recLen_le hTs hes le_rfl
  have hlsl : ls.length = N + 1 := length_famOf B
  have hlsf : ls.flatten.length = B := by
    rw [hls, flatten_famOf, length_padArr (by rw [length_recFlat]; exact hrecB)]
  obtain ⟨L, hlive0, hL0⟩ := hc.live
  have hliveρ : ρ.live = (d + 21) :: (d + 20) :: L := hP.live.trans hlive0
  have hN : ρ.var (v + 9) = N := by rw [hv _ (by simp only [win]; omega)]; exact hc.nv
  have hB : ρ.var (v + 20) = B := by rw [hv _ (by simp only [win]; omega)]; exact hc.bv
  have h0 : ρ.var t = n := by rw [hv _ (by simp only [win]; omega)]; exact hR.var_n
  have hm : ρ.var (t + 1) = 2 * es.length := by
    rw [hv _ (by simp only [win]; omega), hR.var_m2]; simp [vals]
  have h1 : ρ.var (t + 4) = 1 := by rw [hv _ (by simp only [win]; omega)]; exact hR.var_one
  rw [rankOut, wp_seq]
  refine (rankSetup_wp hs1 hN hP.p hB h0 hm h1 hP.roff (by omega)).mono
    fun c₁ ρ₁ ⟨⟨hc₁, h25, h26, h21⟩, hK₁, hl₁, hu₁⟩ => ?_
  have hv₁ : ∀ x, ¬ win v 25 27 x → ρ₁.var x = ρ.var x := hK₁.var
  have ha₁ : ∀ A, A ≠ d + 21 → ρ₁.arr A = ρ.arr A := hK₁.arr
  have hlive₁ : ρ₁.live = (d + 21) :: (d + 20) :: L := hl₁.trans hliveρ
  have hnl : ∀ i, 22 ≤ i → i < 100 → d + i ∉ ρ₁.live := fun i h₁ h₂ => by
    rw [hlive₁]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, hL0 i (by omega) h₂⟩
  rw [wp_scope, h25]
  refine ⟨hnl 22 (by omega) (by omega), by rw [hu₁, hP.used]; omega, ?_⟩
  rw [wp_seq]
  set ρ₂ := ρ₁.alloc (d + 22) (N + 1) with hρ₂
  have hM : ∀ l ∈ ls, ∀ x ∈ l, x < Mx := fun l hl x hx => by
    have := lt_of_mem_famOf hes hTs B l hl x hx; omega
  have hOFF : ρ₂.arr (d + 21) = tab (ls.length + 1) (offs ls) := by
    simp only [hρ₂, HState.alloc_arr, show d + 21 ≠ d + 22 by omega, ↓reduceIte]
    rw [h21, hlsl]
    refine tab_congr fun i hi => ?_
    split_ifs with e1 e2 e3
    · subst e1; rw [hls, offs_famOf_last hrecB]
    · subst e2; rw [hls, offs_famOf B le_rfl]
    · rw [hls, offs_famOf B (by omega)]
    · omega
  have hE : ρ₂.arr (d + 20) = ls.flatten := by
    simp only [hρ₂, HState.alloc_arr, show d + 20 ≠ d + 22 by omega, ↓reduceIte]
    rw [ha₁ _ (by omega), hP.recs, hls, flatten_famOf]
  refine (listRankBody_wp (ls := ls) (M := Mx) (t := v + 60) (a := d + 30) (nv := v + 25)
    (lv := v + 20) (mv := v + 26) (OFF := d + 21) (E := d + 20) (RES := d + 22) hM (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (σ := ρ₂) (fun A h₁ h₂ => by
      have := hnl (A - d) (by omega) (by omega)
      rw [show d + (A - d) = A by omega] at this
      rw [hρ₂, HState.alloc_live]; simp only [List.mem_cons, not_or]
      exact ⟨by omega, this⟩)
    (by rw [hρ₂, HState.used_alloc _ (hnl 22 (by omega) (by omega)), hu₁, hP.used, hlsl, hlsf]
        omega)
    (by rw [hρ₂, HState.alloc_var, h25, hlsl])
    (by rw [hρ₂, HState.alloc_var, hv₁ _ (by simp only [win]; omega), hB, hlsf])
    (by rw [hρ₂, HState.alloc_var, h26]) hOFF hE
    (by simp [hρ₂, hlsl])).mono
    fun c₂ ρ₃ ⟨hc₂, hRES, hK₃, hl₃, hu₃⟩ => ?_
  rw [hlsl, hlsf] at hc₂
  have hkey : ∀ i < N, i < N + 1 ∧ lsRank ls i < N + 1 := fun i hi => by
    have := rankBy_lt_length (key := fun j => Lists.shortlexKey (ls.getD j []))
      (List.mem_range.2 (show i < ls.length by omega))
    rw [List.length_range] at this
    exact ⟨by omega, lt_of_lt_of_eq this hlsl⟩
  have hu₂ : ρ₂.used = ρ.used + (N + 1) := by
    rw [hρ₂, HState.used_alloc _ (hnl 22 (by omega) (by omega)), hu₁]
  have hl₂ : ρ₂.live = (d + 22) :: (d + 21) :: (d + 20) :: L := by
    rw [hρ₂, HState.alloc_live, hlive₁]
  have hl3 : ∀ i, 23 ≤ i → i < 100 → d + i ∉ ρ₃.live := fun i h₁ h₂ => by
    rw [hl₃, hl₂]; simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by omega, hL0 i (by omega) h₂⟩
  refine sortIdxProg_wp (t := v + 80) (nv := v + 9) (kv := v + 25) (KEY := d + 22) (IN := d + 23)
    (C := d + 24) (OUT := d + 25) (m := N + 1) (N := N) (K := N + 1) (key := lsRank ls)
    (σ := ρ₃) hkey (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [hu₃, hu₂, hP.used]; omega) (hl3 23 (by omega) (by omega))
    (hl3 25 (by omega) (by omega)) (hl3 24 (by omega) (by omega))
    (by rw [hK₃.var _ (by omega), hρ₂, HState.alloc_var, hv₁ _ (by simp only [win]; omega), hN])
    (by rw [hK₃.var _ (by omega), hρ₂, HState.alloc_var, h25]) (by rw [hRES, hlsl])
    (fun τ hτ => ?_)
  have hKτ : Keeps (win v 25 86) (fun A => A = d + 21 ∨ (d + 22 ≤ A ∧ A < d + 50)) ρ τ :=
    (hK₁.mono (fun x hx => by simp only [win] at hx ⊢; omega) (fun A h => Or.inl h)).trans
      (((Keeps.refl ρ₁).alloc (Or.inr ⟨by omega, by omega⟩) (N + 1)).trans
        ((hK₃.mono (fun x hx => by simp only [win]; omega) (fun A h => Or.inr (by omega))).trans
          (hτ.keeps.mono (fun x hx => by simp only [Scratch] at hx; simp only [win]; omega)
            (fun A h => Or.inr (by omega)))))
  have hord : (sortIdx (lsRank ls) (N + 1) N).Perm (List.range Ts.length) :=
    sortIdx_perm fun i hi => (hkey i hi).2
  refine (output_wp (ord := sortIdx (lsRank ls) (N + 1) N)
    (lab := fun j i => permTab (labOf X I C (Ts.getD j [])) i) (σ := τ) hTs hI hord
    (fun j i hi => permTab_lt _ hi) hs1
    (by rw [hKτ.var _ (by simp only [win]; omega)]; exact hnn)
    (by rw [hKτ.var _ (by simp only [win]; omega)]; exact hN)
    (by rw [hKτ.var _ (by simp only [win]; omega)]; exact h1)
    (by rw [hKτ.arr _ (by omega)]; exact hD3) hτ.out
    (fun j hj => by
      rw [hKτ.arr _ (by omega), ha _ (by simp only [LoopArrs]; omega)]; exact hc.oc j hj)
    (fun j hj i hi => by
      rw [hKτ.arr _ (by omega), ha _ (by simp only [LoopArrs]; omega)]; exact hc.fa j hj i hi)
    (fun j hj i hi => by rw [hKτ.arr _ (by omega)]; exact hP.lab j hj i hi)
    (by rw [hKτ.arr _ (by omega)]; exact hD9) (by omega)).mono
    fun c₃ τ' ⟨⟨hc₃, hL₃, hnm₃, hpc₃⟩, hK₄, hl₄, hu₄⟩ => ?_
  set τf := (((τ'.free (d + 24)).free (d + 25)).free (d + 23)).free (d + 22) with hτf
  have hKf : Keeps (win v 25 100) (fun A => A = d + 9 ∨ A = d + 21 ∨ (d + 22 ≤ A ∧ A < d + 50))
      ρ τf :=
    (hKτ.mono (fun x hx => by simp only [win] at hx ⊢; omega) (fun A h => by omega)).trans
      ((hK₄.mono (fun x hx => by simp only [win] at hx ⊢; omega) (fun A h => Or.inl h)).trans
        ((((Keeps.refl τ').free (Or.inr (Or.inr ⟨by omega, by omega⟩))).free
          (Or.inr (Or.inr ⟨by omega, by omega⟩))).free (Or.inr (Or.inr ⟨by omega, by omega⟩))
          |>.free (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  have hlf : τf.live = ρ.live := by
    simp only [hτf, HState.free_live, hl₄, hτ.live, hl₃, hρ₂, HState.alloc_live, hl₁,
      List.tail_cons]
  have h9 : τf.arr (d + 9) = τ'.arr (d + 9) := by simp [hτf]
  refine ⟨by omega, ?_, hKf, hlf, ?_⟩
  · have hs := pairwise_sortIdx_key (ls := ls) (K := N + 1) (show N ≤ ls.length by omega)
    have hmap : ((sortIdx (lsRank ls) (N + 1) N).map fun j => Lists.shortlexKey (ls.getD j [])) =
        (sortIdx (lsRank ls) (N + 1) N).map
          fun j => Lists.shortlexKey (recList X I C (Ts.getD j [])) :=
      List.map_congr_left fun j hj => by
        have := List.mem_range.1 (mem_csort.1 hj).1
        rw [hls, getD_famOf B this]
    rw [hmap] at hs
    obtain ⟨π, hπ, hOUT⟩ := exists_output_of_order hI hTs C hord hs hL₃ hnm₃ hpc₃
    exact ⟨π, hπ, by rw [h9, hOUT]⟩
  · simp only [HState.used]
    rw [hlf]
    refine usedOf_congr fun A hA => ?_
    rw [hliveρ] at hA
    have hA' : ¬ (d + 22 ≤ A ∧ A < d + 50) := by
      rintro ⟨h₁, h₂⟩
      rcases List.mem_cons.1 hA with rfl | hA
      · omega
      rcases List.mem_cons.1 hA with rfl | hA
      · omega
      have := hL0 (A - d) (by omega) (by omega)
      rw [show d + (A - d) = A by omega] at this
      exact this hA
    by_cases h9' : A = d + 9
    · subst h9'; rw [h9, hL₃, hD9]
    by_cases h21' : A = d + 21
    · subst h21'
      rw [hP.roff, length_tab]
      simp only [hτf, HState.free_arr, show d + 21 ≠ d + 22 by omega,
        show d + 21 ≠ d + 23 by omega, show d + 21 ≠ d + 24 by omega,
        show d + 21 ≠ d + 25 by omega, ↓reduceIte]
      rw [hK₄.arr _ (by omega), hτ.keeps.arr _ (by omega), hK₃.arr _ (by omega)]
      simp only [hρ₂, HState.alloc_arr, show d + 21 ≠ d + 22 by omega, ↓reduceIte]
      rw [h21, length_tab]
    · rw [hKf.arr A (by omega)]

end

end GraphLinear.Dense.Complete
