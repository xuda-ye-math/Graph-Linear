import GraphLinear.NamingMachine.SideRows
import GraphLinear.Routines.CountingSortRun

/-!
# Ranking a list of vertices by a count of marked neighbours on the word RAM

anchors def::sides, the rankings of a side. `rankBlock` allocates a key array, writes the count of
the entries marked `1` of the row of every vertex of a list (`keyPass`), and sorts the positions
of the list stably by the count with the index sort (`sortIdxProg`, alphabet `N`). The
continuation runs with the sorted positions and the block ends (`Ranked`); the key array and the
arrays of the sort are freed after it (`rankBlock_wp`).
-/

namespace GraphLinear.NamingMachine.SideRank

open Structured Routines SideRows

variable {w : ℕ}

/-- The scope of the key array, the keys and the index sort before the continuation `k`. -/
def rankBlock (t a v M L len KEY IN C OUT : ℕ) (k : Stmt) : Stmt :=
  .scope KEY (v + 20) <| .seq (keyPass t a v M L len KEY) <|
    sortIdxProg (v + 140) len (v + 20) KEY IN C OUT k

/-- The state in which the continuation of `rankBlock` starts: the positions sorted by the key,
the block ends, and nothing changed outside the scratch variables and the four new arrays. -/
structure Ranked (v KEY IN C OUT N nl : ℕ) (keyI : ℕ → ℕ) (σ τ : HState) : Prop where
  out : τ.arr OUT = sortIdx keyI N nl
  ends : τ.arr C = tab N fun c => Incidence.off (keyed keyI (List.range nl)) (c + 1)
  keeps : Keeps (fun x => v + 80 ≤ x ∧ x < v + 100 ∨ v + 140 ≤ x ∧ x ≤ v + 145)
    (fun B => B = KEY ∨ B = IN ∨ B = C ∨ B = OUT) σ τ
  live : τ.live = C :: OUT :: IN :: KEY :: σ.live
  used : τ.used = σ.used + N + 2 * nl + N

/-- The freed state after the continuation. -/
def frees (KEY IN C OUT : ℕ) (τ : HState) : HState := (((τ.free C).free OUT).free IN).free KEY

theorem rankBlock_wp {t a v M L len KEY IN C OUT n N Bk : ℕ} {H : List (ℕ × ℕ)}
    {xs : List ℕ} {k : Stmt} {R : HState → Prop} {σ : HState}
    (ht : t + 5 ≤ v ∨ v + 200 ≤ t) (hlen : v + 40 ≤ len ∧ len < v + 80)
    (h1 : σ.var (t + 4) = 1) (hN : σ.var (v + 20) = N) (hK : σ.var len = xs.length)
    (hxs : ∀ x ∈ xs, x < n) (hNL : xs.length ≤ N)
    (hkN : ∀ x ∈ xs, markCnt H (σ.arr M) 1 x < N)
    (hL : σ.arr L = tab N fun j => xs.getD j 0)
    (hOFF : σ.arr (a + 3) = tab (n + 1) (Incidence.off H))
    (hNr : ∀ x < n, ∀ k < Incidence.deg H x,
      (σ.arr (a + 2))[Incidence.off H x + k]? = (Incidence.row H x)[k]?)
    (hM : ∀ x < n, ∀ y ∈ Incidence.row H x, y < (σ.arr M).length)
    (hd : ∀ B ∈ [a + 2, a + 3, M, L], B ≠ KEY ∧ B ≠ IN ∧ B ≠ C ∧ B ≠ OUT)
    (hdd : [KEY, IN, C, OUT].Nodup)
    (hdead : ∀ B ∈ [KEY, IN, C, OUT], B ∉ σ.live)
    (hw : Incidence.off H n + 2 < 2 ^ w) (hwn : n + 1 < 2 ^ w)
    (hcap : σ.used + 4 * N + 2 < 2 ^ w)
    (hk : ∀ τ, Ranked v KEY IN C OUT N xs.length
      (fun j => (xs.map (markCnt H (σ.arr M) 1)).getD j 0) σ τ →
      WP w k (fun c τ' => c ≤ Bk ∧ R (frees KEY IN C OUT τ')) τ) :
    WP w (rankBlock t a v M L len KEY IN C OUT k) (fun c ρ =>
      c ≤ 8 * (xs.map (Incidence.deg H)).sum + 44 * N + 22 + Bk ∧ R ρ) σ := by
  have hK0 : KEY ∉ σ.live := hdead KEY (by simp)
  rw [rankBlock, wp_scope]
  refine ⟨hK0, by rw [hN]; omega, ?_⟩
  rw [hN, wp_seq]
  refine (keyPass_wp (xs := xs) (NL := N) (NK := N) (n := n) (H := H) ht (by omega)
    (by omega) (by simpa using h1) (by simpa using hK) hxs hNL hNL
    (by simp [(hd L (by simp)).1, hL]) (by simp [replicate_eq_tab])
    (by simp [(hd (a + 3) (by simp)).1, hOFF])
    (by simpa [(hd (a + 2) (by simp)).1] using hNr)
    (by simpa [(hd M (by simp)).1] using hM)
    ⟨(hd (a + 2) (by simp)).1.symm, (hd (a + 3) (by simp)).1.symm, (hd M (by simp)).1.symm,
      (hd L (by simp)).1.symm⟩
    hw hwn (by omega)).mono fun c₁ τ₁ ⟨hc₁, hKEY₁, hf₁⟩ => ?_
  have hM₁ : (σ.alloc KEY N).arr M = σ.arr M := by simp [(hd M (by simp)).1]
  rw [hM₁] at hKEY₁
  have hl₁ : τ₁.live = KEY :: σ.live := by rw [hf₁.ext.live]; rfl
  have hu₁ : τ₁.used = σ.used + N := by
    rw [hf₁.ext.used, HState.used_alloc _ hK0]; rfl
  refine sortIdxProg_wp (m := N) (N := xs.length) (K := N)
    (key := fun j => (xs.map (markCnt H (σ.arr M) 1)).getD j 0)
    (fun i hi => ⟨by omega, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      exact hkN _ (List.getElem_mem hi)⟩) (by omega) (by omega) (by omega)
    (by simp at hdd; tauto) (by simp at hdd; tauto) (by simp at hdd; tauto)
    (by simp at hdd; tauto) (by simp at hdd; tauto) (by simp at hdd; tauto)
    ?_ ?_ ?_ ?_ ?_ ?_ hKEY₁ fun τ hτ => ?_
  · rw [hu₁]; omega
  · rw [hl₁]; simp only [List.mem_cons, not_or]
    exact ⟨by simp at hdd; tauto, hdead IN (by simp)⟩
  · rw [hl₁]; simp only [List.mem_cons, not_or]
    exact ⟨by simp at hdd; tauto, hdead OUT (by simp)⟩
  · rw [hl₁]; simp only [List.mem_cons, not_or]
    exact ⟨by simp at hdd; tauto, hdead C (by simp)⟩
  · rw [hf₁.ext.var _ (by omega)]; simpa using hK
  · rw [hf₁.ext.var _ (by omega)]; simpa using hN
  · have hK₁ : Keeps (fun x => v + 80 ≤ x ∧ x < v + 100 ∨ v + 140 ≤ x ∧ x ≤ v + 145)
        (fun B => B = KEY ∨ B = IN ∨ B = C ∨ B = OUT) σ τ₁ :=
      ((Keeps.refl σ).alloc (Or.inl rfl) N).trans
        ⟨fun x hx => hf₁.ext.var x (fun h => hx (Or.inl h)),
          fun B hB => hf₁.ext.arr B (fun h => hB (Or.inl h)), hf₁.inp, hf₁.ext.out,
          hf₁.ext.tape, hf₁.ext.head⟩
    have hK₂ := hK₁.trans (hτ.keeps.mono (fun x h => Or.inr h)
      (fun B h => by rcases h with h | h | h <;> simp [h]))
    refine (hk τ ⟨hτ.out, hτ.ends, hK₂, by rw [hτ.live, hl₁], by rw [hτ.used, hu₁]⟩).mono
      fun c τ' ⟨hc, hR⟩ => ⟨by omega, hR⟩

end GraphLinear.NamingMachine.SideRank
