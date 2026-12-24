import GraphLinear.Routines.DenseRank
import GraphLinear.Routines.LocalCount

/-!
# Local compression of colours on the word RAM

The compression of `records lem::local_ranks`: the colours of a coloured structure on `[u]`,
given as arbitrary numbers, are replaced by their dense ranks among the colours used.

* `rankAny … k` computes the dense ranks of `S` arbitrary keys: it counts, for every key, the
  smaller keys (`countRank`, all pairs compared) and ranks these counts, which are below `S`
  and ordered as the keys, by the sorting routine `denseRankProg`. The continuation `k` runs
  with `RK[i] = rankBy key (List.range S) i`, after exactly `6 S² + 57 S + 30` operations
  (`rankAny_wp`, `RankedAny`).
* `compressCols t uv VC PC a k` does this for the `u` vertex colours in the array `VC` and for
  the `u²` pair colours in the array `PC` (the pair `(x, y)` at the index `x * u + y`). The
  continuation runs with the vertex colours and the pair colours of `Relations.compress X` in
  the arrays `a + 8` and `a + 10`, after exactly `6 u⁴ + 63 u² + 57 u + 61` operations
  (`compressCols_wp`, `Compressed`).

`compressCols` uses the variables `t, …, t + 21` (`t + 21` holds `u²`) and the arrays
`a + 7, …, a + 13`, of which `a + 7, …, a + 10` stay live for the continuation.
-/

namespace GraphLinear.Routines

open Structured Relations

variable {w : ℕ}

/-! ### Dense ranks of arbitrary keys -/

/-- Allocate the counts `CR`, count the smaller keys, and rank the counts into `RK`. -/
def rankAny (t nv KEY CR RK IN C OUT : ℕ) (k : Stmt) : Stmt :=
  .scope CR nv <| .seq (countRank t nv KEY CR) (denseRankProg (t + 9) nv nv CR RK IN C OUT k)

/-- The state `τ` in which the continuation of `rankAny` starts, from the state `σ` before: the
dense ranks of the keys in `RK`, nothing else changed outside the variables `t, …, t + 20` and
the five arrays of the routine, and `RK` and `CR` the most recent live arrays. -/
structure RankedAny (t CR RK IN C OUT S : ℕ) (key : ℕ → ℕ) (σ τ : HState) : Prop where
  rk : τ.arr RK = tab S (rankBy key (List.range S))
  keeps : Keeps (fun x => t ≤ x ∧ x ≤ t + 20) (fun B => B ∈ [CR, RK, IN, C, OUT]) σ τ
  live : τ.live = RK :: CR :: σ.live
  used : τ.used = σ.used + 2 * S

/-- **Dense ranks of arbitrary keys.** With the keys `KEY[y] = key y` for `y < S ≤ m` and `S`
in the variable `nv`, the continuation of `rankAny` starts in a state with the dense ranks of
the keys in `RK`. The cost before the continuation is exactly `6 S² + 57 S + 30`. -/
theorem rankAny_wp {t nv KEY CR RK IN C OUT m S : ℕ} {key : ℕ → ℕ} {k : Stmt}
    {Q : ℕ → HState → Prop} (hS : S ≤ m) (hw : 2 * S + 1 < 2 ^ w)
    (hnv : nv < t ∨ t + 20 < nv) (hd : [CR, RK, IN, C, OUT].Nodup)
    (hK : KEY ∉ [CR, RK, IN, C, OUT]) {σ : HState} (hcap : σ.used + 5 * S < 2 ^ w)
    (hl : ∀ A ∈ [CR, RK, IN, C, OUT], A ∉ σ.live) (h0 : σ.var nv = S)
    (hKEY : σ.arr KEY = tab m key)
    (hk : ∀ τ, RankedAny t CR RK IN C OUT S key σ τ →
      WP w k (fun c τ' => Q (c + (6 * S * S + 57 * S + 30)) ((τ'.free RK).free CR)) τ) :
    WP w (rankAny t nv KEY CR RK IN C OUT k) Q σ := by
  have hd' : [RK, IN, C, OUT].Nodup := (List.nodup_cons.1 hd).2
  have hC' : CR ∉ [RK, IN, C, OUT] := (List.nodup_cons.1 hd).1
  have hKC : CR ≠ KEY := fun h => hK (by simp [h])
  have hlC : CR ∉ σ.live := hl CR (by simp)
  wp_simp [rankAny, h0, hlC]
  refine ⟨by omega, ?_⟩
  refine (countRank_wp (key := key) hS (by omega) (by omega) hKC (by simp [h0])
    (by simp [hKC.symm, hKEY]) (by simp)).mono fun c₁ ρ ⟨hc₁, hR, hkp, hlv, hus⟩ => ?_
  have hnvρ : ρ.var nv = S := by
    rw [hkp.var nv (by unfold CountVars; omega)]
    simp [h0]
  have husρ : ρ.used = σ.used + S := by
    rw [hus, HState.used_alloc _ hlC]
  refine denseRankProg_wp (m := S) (N := S) (K := S) (key := lessCount key S)
    (fun i hi => ⟨hi, lessCount_lt key hi⟩) (by omega) (by omega) (by omega) hd' hC'
    (by rw [husρ]; omega) (fun A hA => ?_) hnvρ hnvρ hR fun τ hτ => ?_
  · rw [hlv]
    simp only [HState.alloc_live, List.mem_cons, not_or]
    exact ⟨fun h => hC' (h ▸ hA), hl A (List.mem_cons_of_mem _ hA)⟩
  refine (hk τ ⟨?_, ?_, ?_, ?_⟩).mono fun c τ' h => ?_
  · rw [hτ.rk]
    exact tab_congr fun i hi => rankBy_lessCount key hi
  · refine (((Keeps.refl σ).alloc (List.mem_cons_self) S).trans
      (hkp.mono (fun x h => ?_) fun B h => ?_)).trans (hτ.keeps.mono (fun x h => ?_) fun B h => ?_)
    · unfold CountVars at h; omega
    · rw [h]; exact List.mem_cons_self
    · unfold ScanVars at h; omega
    · rcases h with rfl | rfl | rfl | rfl <;> simp
  · rw [hτ.live, hlv]
    rfl
  · rw [hτ.used, husρ]
    ring
  · rw [show c₁ + (c + (40 * S + 7 * S + 25)) + S + 1 = c + (6 * S * S + 57 * S + 30) by
      rw [hc₁]; ring]
    exact h

/-! ### Compression of a coloured structure -/

variable {u : ℕ}

/-- Compress the vertex colours `VC` and the pair colours `PC` of a coloured structure on `[u]`
(`u` in the variable `uv`) and run `k` with the compressed colours in the arrays `a + 8` and
`a + 10`. -/
def compressCols (t uv VC PC a : ℕ) (k : Stmt) : Stmt :=
  .seq (.alu .mul (t + 21) uv uv) <|
    rankAny t uv VC (a + 7) (a + 8) (a + 11) (a + 12) (a + 13) <|
      rankAny t (t + 21) PC (a + 9) (a + 10) (a + 11) (a + 12) (a + 13) k

/-- The state `τ` in which the continuation of `compressCols` starts, from the state `σ`
before: the vertex colours and the pair colours of the compressed structure in the arrays
`a + 8` and `a + 10`, `u²` in the variable `t + 21`, nothing else changed outside the variables
`t, …, t + 21` and the arrays `a + 7, …, a + 13`, and four more live arrays of `2 u + 2 u²`
cells. -/
structure Compressed (t a : ℕ) (X : Coloured u) (σ τ : HState) : Prop where
  vr : τ.arr (a + 8) = tab u (vcN (compress X))
  pr : τ.arr (a + 10) = tab (u * u) (pcTab (compress X))
  uu : τ.var (t + 21) = u * u
  keeps : Keeps (fun x => t ≤ x ∧ x ≤ t + 21) (fun B => a + 7 ≤ B ∧ B ≤ a + 13) σ τ
  live : τ.live = (a + 10) :: (a + 9) :: (a + 8) :: (a + 7) :: σ.live
  used : τ.used = σ.used + 2 * u + 2 * (u * u)

/-- **Local compression.** With the vertex colours of `X` in `VC`, its pair colours in `PC`
and `u` in the variable `uv`, the continuation of `compressCols` starts in a state with the
colours of `Relations.compress X` in the arrays `a + 8` and `a + 10`. The cost before the
continuation is exactly `6 u⁴ + 63 u² + 57 u + 61`. -/
theorem compressCols_wp {t uv VC PC a : ℕ} {X : Coloured u} {k : Stmt}
    {Q : ℕ → HState → Prop} (hw : 2 * (u * u) + 1 < 2 ^ w) (huv : uv < t ∨ t + 21 < uv)
    (hVC : VC < a + 7 ∨ a + 13 < VC) (hPC : PC < a + 7 ∨ a + 13 < PC) {σ : HState}
    (hcap : σ.used + 2 * u + 5 * (u * u) < 2 ^ w)
    (hl : ∀ A, a + 7 ≤ A → A ≤ a + 13 → A ∉ σ.live) (h0 : σ.var uv = u)
    (hV : σ.arr VC = tab u (vcN X)) (hP : σ.arr PC = tab (u * u) (pcTab X))
    (hk : ∀ τ, Compressed t a X σ τ →
      WP w k (fun c τ' => Q (c + (6 * (u * u) * (u * u) + 63 * (u * u) + 57 * u + 61))
        ((((τ'.free (a + 10)).free (a + 9)).free (a + 8)).free (a + 7))) τ) :
    WP w (compressCols t uv VC PC a k) Q σ := by
  have hle : u ≤ u * u := Nat.le_mul_self u
  wp_simp [compressCols, h0]
  refine ⟨by omega, ?_⟩
  refine rankAny_wp (S := u) (key := vcN X) le_rfl (by omega) (by omega) (by simp)
    (by simp; omega) (by rw [HState.used_setVar]; omega)
    (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      exact hl A (by omega) (by omega))
    (by simp [h0, show uv ≠ t + 21 by omega]) (by simpa using hV) fun τ₁ h₁ => ?_
  have e21 : τ₁.var (t + 21) = u * u := by
    rw [h₁.keeps.var _ (by omega)]
    simp
  refine rankAny_wp (S := u * u) (key := pcTab X) le_rfl (by omega) (by omega) (by simp)
    (by simp; omega) (by rw [h₁.used, HState.used_setVar]; omega)
    (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rw [h₁.live]
      simp only [HState.setVar_live, List.mem_cons, not_or]
      exact ⟨by omega, by omega, hl A (by omega) (by omega)⟩)
    e21 (by rw [h₁.keeps.arr _ (by simp; omega)]; simpa using hP) fun τ₂ h₂ => ?_
  refine (hk τ₂ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun c τ' h => ?_
  · rw [h₂.keeps.arr _ (by simp), h₁.rk]
    exact tab_congr fun x hx => rankBy_vcN X hx
  · rw [h₂.rk]
    exact tab_congr fun x hx => rankBy_pcTab X hx
  · rw [h₂.keeps.var _ (by omega), e21]
  · refine (((Keeps.refl σ).setVar (show t ≤ t + 21 ∧ t + 21 ≤ t + 21 by omega) (u * u)).trans
      (h₁.keeps.mono (fun x h => by omega) fun B h => ?_)).trans
      (h₂.keeps.mono (fun x h => by omega) fun B h => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  · rw [h₂.live, h₁.live]
    rfl
  · rw [h₂.used, h₁.used, HState.used_setVar]
  · rw [show 1 + (c + (6 * (u * u) * (u * u) + 57 * (u * u) + 30) + (6 * u * u + 57 * u + 30)) =
      c + (6 * (u * u) * (u * u) + 63 * (u * u) + 57 * u + 61) by ring]
    exact h

/-- `compressCols` pushes onto no array but those its continuation pushes onto. -/
theorem compressCols_pushes {t uv VC PC a B : ℕ} {k : Stmt}
    (h : (compressCols t uv VC PC a k).Pushes B) : k.Pushes B := by
  simp only [compressCols, rankAny, countRank, cntRound, cntInner, denseRankProg, sortIdxProg,
    iotaPass, iotaRound, csortProg, csortBody, countPass, countRound, prefixPass, prefixRound,
    placePass, placeRound, scanPass, scanRound, Stmt.Pushes, false_or, or_false] at h
  exact h

end GraphLinear.Routines
