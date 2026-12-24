import GraphLinear.Dense.CompleteLoops

/-!
# The table of the pair colours of a component

`adjLoop` fills the `k × k` table of a component `T = [T[0], …, T[k - 1]]` (array `d + 61`):
for every vertex `T[i]` it scans the row of `T[i]` in the incidence lists, and every entry `z`
that remains (mark `≠ 0`, which happens exactly for the entries in `T`) sets the cell
`i k + LOC[z]` to `1`. The result is the table of `[T[c % k] ∈ row T[c / k]]` (`adjLoop_wp`),
in at most `13 k + 10 ∑_i |row T[i]| + 3` operations.
-/

namespace GraphLinear.Dense.Complete

open Structured Routines

variable {w : ℕ}

/-- The cell `c` of the table of a component `T` with the rows `R`. -/
def adjCell (T : List ℕ) (R : ℕ → List ℕ) (c : ℕ) : ℕ :=
  if T.getD (c % T.length) 0 ∈ R (T.getD (c / T.length) 0) then 1 else 0

section

variable {t a v d o : ℕ} {T : List ℕ} {σ : HState}

/-- **The row of one vertex**: the entries of `row` that lie in `T` set the cells
`i k + (position in T)` of the row `i` of the table. -/
theorem adjInner_wp {i s : ℕ} {row : List ℕ} {mk f0 : ℕ → ℕ} (hT : T.Nodup) (hi : i < T.length)
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hsepA : a + 4 ≤ d ∨ d + 100 ≤ a)
    (hs : σ.var (v + 34) = s) (hD : σ.var (v + 35) = row.length)
    (hb : σ.var (v + 38) = i * T.length) (h1 : σ.var (t + 4) = 1)
    (hN : ∀ r (hr : r < row.length), (σ.arr (a + 2))[s + r]? = some row[r])
    (hM : ∀ z ∈ row, (σ.arr (d + 4))[z]? = some (mk z)) (hMT : ∀ z ∈ row, mk z ≠ 0 ↔ z ∈ T)
    (hLOC : ∀ l (hl : l < T.length), (σ.arr (d + 11))[T[l]]? = some l)
    (hE : σ.arr (d + 61) = tab (T.length * T.length) f0)
    (hw : s + row.length + 1 < 2 ^ w) (hkk : T.length * T.length < 2 ^ w) :
    WP w (forLoop (v + 36) (v + 35) (v + 37) (t + 4) (adjInner t a v d))
      (fun c τ => (c ≤ 10 * row.length + 3 ∧
        τ.arr (d + 61) = tab (T.length * T.length) (fun c =>
          if c / T.length = i ∧ T.getD (c % T.length) 0 ∈ row then 1 else f0 c)) ∧
        Keeps (win v 36 41) (· = d + 61) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set k := T.length with hkdef
  refine wp_plain (s := forLoop (v + 36) (v + 35) (v + 37) (t + 4) (adjInner t a v d))
    (win v 36 41) (· = d + 61) ?_
    (fun x hx => by
      simp only [adjInner, forLoop, Stmt.Assigns, or_false] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [adjInner, forLoop, Stmt.Writes] using hB)
    (by simp [adjInner, forLoop, Stmt.Pushes]) (by simp [adjInner, forLoop, Stmt.Reads])
    (by simp [adjInner, forLoop, Stmt.Prints]) (by simp [adjInner, forLoop, Stmt.Moves])
  refine forLoop_wp_const row.length (fun r ρ => ρ.var (v + 34) = s ∧
      ρ.var (v + 38) = i * k ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (d + 4) = σ.arr (d + 4) ∧ ρ.arr (d + 11) = σ.arr (d + 11) ∧
      ρ.arr (d + 61) = tab (k * k) (fun c =>
        if c / k = i ∧ T.getD (c % k) 0 ∈ row.take r then 1 else f0 c)) 7
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [adjInner, Stmt.Assigns]) (by simp [adjInner, Stmt.Assigns])
    (by simp [adjInner, Stmt.Assigns]; omega) hD h1 (by omega)
    (fun r ρ x h => by simpa using h) (fun r ρ x h => by simpa using h)
    ⟨hs, hb, rfl, rfl, rfl, by rw [hE]; exact tab_congr fun c _ => by simp⟩
    (fun r ρ hr ⟨hs', hb', hN', hM', hL', hE'⟩ hrv _ h1' => ?_)
    (fun c ρ hc ⟨_, _, _, _, _, hE'⟩ _ _ _ _ => ⟨by omega, ?_⟩)
  · have hz := hN r hr
    rw [← hN'] at hz
    have hzr : row[r] ∈ row := List.getElem_mem hr
    have hmz := hM _ hzr
    rw [← hM'] at hmz
    have htake : row.take (r + 1) = row.take r ++ [row[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr]
      rfl
    by_cases hm : mk row[r] = 0
    · have hnot : row[r] ∉ T := fun h => (hMT _ hzr).2 h hm
      wp_simp [adjInner, hrv, hs', getD_of_getElem? hz, getD_of_getElem? hmz, hm]
      refine ⟨by omega, lt_of_getElem? hz, lt_of_getElem? hmz, by omega, hb', hN', hM', hL', ?_⟩
      rw [hE']
      refine tab_congr fun c _ => ?_
      have hmemT : T.getD (c % k) 0 ∈ T := by
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
        exact List.getElem_mem _
      have hne : T.getD (c % k) 0 ≠ row[r] := fun e => hnot (e ▸ hmemT)
      generalize T.getD (c % k) 0 = x at hne ⊢
      simp only [htake, List.mem_append, List.mem_singleton, hne, or_false]
    · have hin : row[r] ∈ T := (hMT _ hzr).1 hm
      obtain ⟨l, hl, hlz⟩ := List.getElem_of_mem hin
      have hloc := hLOC l hl
      rw [hlz, ← hL'] at hloc
      have hcell : i * k + l < k * k := by
        have := Nat.mul_le_mul_right k (show i + 1 ≤ k by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      wp_simp [adjInner, hrv, hs', getD_of_getElem? hz, getD_of_getElem? hmz, hm,
        getD_of_getElem? hloc,
        hb', hE', h1', show d + 61 ≠ a + 2 by omega, show d + 61 ≠ d + 4 by omega,
        show d + 61 ≠ d + 11 by omega, show t ≠ v + 36 by omega, show t ≠ v + 35 by omega,
        show a ≠ d + 59 by omega]
      refine ⟨by omega, lt_of_getElem? hz, lt_of_getElem? hmz, lt_of_getElem? hloc, by omega,
        by simpa using hcell, by omega, hN', hM', hL', ?_⟩
      rw [set_tab]
      refine tab_congr fun c hc => ?_
      have hkpos : 0 < k := by omega
      simp only [Function.update_apply, htake, List.mem_append, List.mem_singleton]
      by_cases hc0 : c = i * k + l
      · subst hc0
        have e1 : (i * k + l) / k = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hl, Nat.zero_add]
        have e2 : (i * k + l) % k = l := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
        simp [e1, e2, List.getElem?_eq_getElem hl, hlz]
      · simp only [hc0, ↓reduceIte]
        by_cases hq : c / k = i ∧ T.getD (c % k) 0 = row[r]
        · exfalso
          have hcm : c % k < k := Nat.mod_lt _ hkpos
          have : c % k = l := by
            rw [List.getD_eq_getElem _ _ hcm, ← hlz] at hq
            exact (List.Nodup.getElem_inj_iff hT).1 hq.2
          exact hc0 (by rw [← Nat.div_add_mod c k, hq.1, this, Nat.mul_comm])
        · by_cases hq' : c / k = i
          · have hq'' : ¬ (T[c % k]?.getD 0 = row[r]) := fun e => hq ⟨hq', by simpa using e⟩
            simp [hq', hq'']
          · simp [hq']
  · rw [hE', List.take_of_length_le le_rfl]

/-- **The table of the pair colours** of the component `T` (array `d + 61`): the cell `i k + l`
is `1` when `T[l]` is in the row of `T[i]`, in at most `13 k + 10 ∑_i |R T[i]| + 3`
operations. The rows `R x` start at `st x` in the entries `a + 2` (offsets `a + 3`); an entry
`z` of a row is marked (`d + 4`) exactly when it lies in `T`, and `LOC` (`d + 11`) holds the
positions in `T`. -/
theorem adjLoop_wp {R : ℕ → List ℕ} {st mk : ℕ → ℕ} (hT : T.Nodup)
    (hsep : t + 5 ≤ v ∨ v + 200 ≤ t) (hsepA : a + 4 ≤ d ∨ d + 100 ≤ a)
    (ho : σ.var (v + 27) = o) (hk : σ.var (v + 119) = T.length) (h1 : σ.var (t + 4) = 1)
    (hF : ∀ i (hi : i < T.length), (σ.arr (d + 12))[o + i]? = some T[i])
    (hS : ∀ x ∈ T, (σ.arr (a + 3))[x]? = some (st x) ∧
      (σ.arr (a + 3))[x + 1]? = some (st x + (R x).length))
    (hN : ∀ x ∈ T, ∀ r (hr : r < (R x).length), (σ.arr (a + 2))[st x + r]? = some (R x)[r])
    (hM : ∀ x ∈ T, ∀ z ∈ R x, (σ.arr (d + 4))[z]? = some (mk z))
    (hMT : ∀ x ∈ T, ∀ z ∈ R x, mk z ≠ 0 ↔ z ∈ T)
    (hLOC : ∀ l (hl : l < T.length), (σ.arr (d + 11))[T[l]]? = some l)
    (hE : σ.arr (d + 61) = tab (T.length * T.length) fun _ => 0)
    (hw : o + T.length + 1 < 2 ^ w)
    (hwx : ∀ x ∈ T, x + 1 < 2 ^ w ∧ st x + (R x).length + 1 < 2 ^ w)
    (hkk : T.length * T.length < 2 ^ w) :
    WP w (adjLoop t a v d) (fun c τ => (c ≤ 13 * T.length +
        10 * (T.map fun x => (R x).length).sum + 3 ∧
      τ.arr (d + 61) = tab (T.length * T.length) (adjCell T R)) ∧
      Keeps (win v 30 41) (· = d + 61) σ τ ∧ τ.live = σ.live ∧ τ.used = σ.used) σ := by
  set k := T.length with hkdef
  refine wp_plain (s := adjLoop t a v d) (win v 30 41) (· = d + 61) ?_
    (fun x hx => by
      simp only [adjLoop, adjRow, adjInner, forLoop, Stmt.Assigns, or_false] at hx
      simp only [win]; omega)
    (fun B hB => by simpa [adjLoop, adjRow, adjInner, forLoop, Stmt.Writes] using hB)
    (by simp [adjLoop, adjRow, adjInner, forLoop, Stmt.Pushes])
    (by simp [adjLoop, adjRow, adjInner, forLoop, Stmt.Reads])
    (by simp [adjLoop, adjRow, adjInner, forLoop, Stmt.Prints])
    (by simp [adjLoop, adjRow, adjInner, forLoop, Stmt.Moves])
  refine forLoop_wp k (fun i ρ => ρ.var (v + 27) = o ∧ ρ.arr (d + 12) = σ.arr (d + 12) ∧
      ρ.arr (a + 3) = σ.arr (a + 3) ∧ ρ.arr (a + 2) = σ.arr (a + 2) ∧
      ρ.arr (d + 4) = σ.arr (d + 4) ∧ ρ.arr (d + 11) = σ.arr (d + 11) ∧
      ρ.arr (d + 61) = tab (k * k) (fun c => if c / k < i then adjCell T R c else 0))
    (fun i => 10 * (R (T.getD i 0)).length + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [adjRow, adjInner, forLoop, Stmt.Assigns])
    (by simp [adjRow, adjInner, forLoop, Stmt.Assigns])
    (by simp [adjRow, adjInner, forLoop, Stmt.Assigns]; omega) hk h1 (by omega)
    (fun i ρ x h => by simpa using h) (fun i ρ x h => by simpa using h)
    ⟨ho, rfl, rfl, rfl, rfl, rfl, by rw [hE]; exact tab_congr fun c _ => by simp⟩
    (fun i ρ hi ⟨ho', hF', hS', hN', hM', hL', hE'⟩ hiv hkv h1' => ?_)
    (fun c ρ hc ⟨_, _, _, _, _, _, hE'⟩ _ _ _ _ => ⟨?_, ?_⟩)
  · have hTi : T[i] ∈ T := List.getElem_mem hi
    have hFi := hF i hi
    rw [← hF'] at hFi
    obtain ⟨hS1, hS2⟩ := hS _ hTi
    rw [← hS'] at hS1 hS2
    obtain ⟨hwx1, hwx2⟩ := hwx _ hTi
    have hik : i * k < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_right k hi.le) hkk
    have ht1 : t ≠ v + 30 := by omega
    have ht2 : t ≠ v + 29 := by omega
    have ht3 : t ≠ v + 28 := by omega
    have ht4 : t ≠ v + 31 := by omega
    have ht5 : t ≠ v + 34 := by omega
    wp_simp [adjRow, hiv, ho', getD_of_getElem? hFi, getD_of_getElem? hS1, h1', ht1, ht2, ht3,
      getD_of_getElem? hS2, hkv]
    refine ⟨by omega, lt_of_getElem? hFi, lt_of_getElem? hS1, hwx1, lt_of_getElem? hS2,
      by omega, hik, ?_⟩
    refine (adjInner_wp (i := i) (s := st T[i]) (row := R T[i]) (mk := mk)
      (f0 := fun c => if c / k < i then adjCell T R c else 0) hT hi hsep hsepA (by simp)
      (by simp) (by simp; exact Or.inl hkdef) (by simp [h1', ht1, ht2, ht3, ht4, ht5])
      (fun r hr => by simp; rw [hN']; exact hN _ hTi r hr)
      (fun z hz => by simp; rw [hM']; exact hM _ hTi z hz) (fun z hz => hMT _ hTi z hz)
      (fun l hl => by simp; rw [hL']; exact hLOC l hl) (by simp; exact hE') (by omega)
      hkk).mono fun c τ ⟨⟨hc, hE''⟩, hK, _, _⟩ => ?_
    have hTg : T.getD i 0 = T[i] := List.getD_eq_getElem _ _ hi
    refine ⟨by rw [hTg]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hK.var _ (by simp only [win]; omega)]
      simp [ho']
    · rw [hK.arr _ (by omega)]; simpa using hF'
    · rw [hK.arr _ (by omega)]; simpa using hS'
    · rw [hK.arr _ (by omega)]; simpa using hN'
    · rw [hK.arr _ (by omega)]; simpa using hM'
    · rw [hK.arr _ (by omega)]; simpa using hL'
    · rw [← hkdef] at hE''
      rw [hE'']
      refine tab_congr fun c _ => ?_
      rcases lt_trichotomy (c / k) i with h | h | h
      · simp [h, Nat.ne_of_lt h, show c / k < i + 1 by omega]
      · simp only [h, true_and, lt_add_one, ↓reduceIte, Nat.lt_irrefl, adjCell]
        rw [← hkdef, h, hTg]
      · simp [Nat.ne_of_gt h, show ¬ c / k < i by omega, show ¬ c / k < i + 1 by omega]
  · have hs := sum_range_getD T (fun x => (R x).length) 0
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum] at hc
    rw [← hkdef] at hs
    omega
  · rw [hE']
    refine tab_congr fun c hc => ?_
    have : c / k < k := Nat.div_lt_of_lt_mul hc
    simp [this]

end

end GraphLinear.Dense.Complete
