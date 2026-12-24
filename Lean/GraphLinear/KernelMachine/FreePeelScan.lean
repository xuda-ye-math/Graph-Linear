import GraphLinear.KernelMachine.FreeProg
import GraphLinear.KernelMachine.FreeRounds
import GraphLinear.Routines.PeelScan

/-!
# The block of the free trees: the scan of a row in the rounds of leaf removal

The inner loop of `freePeelPhase` (`KernelMachine/FreeProg.lean`): when the vertex `x` is
removed, the scan of its row (`freePeelScan`, one entry per round) lowers the degree `DG[u]`
(array `a + 1100`) of every neighbour `u`; when it becomes `1`, `u` is enqueued (queue
`a + 1102`) and its round `RD[u]` (array `a + 1101`) becomes the round of `x` plus one.
`FreePeel.FScanAt … d l x j ρ` describes the state after `j` entries, when `d` was removed
before `x` and `l` follows `x` in the queue: the degrees are `curScan`, the newly enqueued
vertices are `newF`, the vertices with two remaining neighbours among the first `j` entries,
and the rounds are known on the whole history. One entry costs at most `11` operations
(`FreePeel.scanRound_wp`), the whole row at most `12 |R x| + 1` (`FreePeel.scan_wp`).
-/

namespace GraphLinear.KernelMachine

open Structured Structured.Incidence Machine Routines Routines.Peel FreeRounds

namespace FreePeel

variable {w : ℕ}

/-- The facts that hold throughout the phase: `n` in the variable `t`, `1` in `t + 4`, the rows
in the array `a + 2` and their offsets in `a + 3`. -/
structure FEnv (t a n : ℕ) (H : List (ℕ × ℕ)) (ρ : HState) : Prop where
  var_n : ρ.var t = n
  var_one : ρ.var (t + 4) = 1
  rows : ∀ v < n, ∀ k < deg H v, (ρ.arr (a + 2))[off H v + k]? = (row H v)[k]?
  offs : ρ.arr (a + 3) = tab (n + 1) (off H)

theorem FEnv.of_eq {t a n : ℕ} {H : List (ℕ × ℕ)} {ρ ρ' : HState} (h : FEnv t a n H ρ)
    (h0 : ρ'.var t = ρ.var t) (h1 : ρ'.var (t + 4) = ρ.var (t + 4))
    (h2 : ρ'.arr (a + 2) = ρ.arr (a + 2)) (h3 : ρ'.arr (a + 3) = ρ.arr (a + 3)) :
    FEnv t a n H ρ' :=
  ⟨h0 ▸ h.var_n, h1 ▸ h.var_one, h2 ▸ h.rows, h3 ▸ h.offs⟩

/-- The vertices enqueued during the scan of the first `j` entries of the row of the removed
vertex `x` after the removal of `d`: those with two remaining neighbours. -/
def newF (R : ℕ → List ℕ) (d : List ℕ) (x j : ℕ) : List ℕ :=
  ((R x).take j).filter fun u => rdeg R d u = 2

theorem newF_zero (R : ℕ → List ℕ) (d : List ℕ) (x : ℕ) : newF R d x 0 = [] := by
  simp [newF]

theorem newF_succ {R : ℕ → List ℕ} {d : List ℕ} {x j : ℕ} (hj : j < (R x).length) :
    newF R d x (j + 1) =
      newF R d x j ++ if rdeg R d (R x)[j] = 2 then [(R x)[j]] else [] := by
  rw [newF, take_succ_eq hj, List.filter_append, ← newF]
  congr 1
  rw [List.filter_singleton]
  split_ifs <;> simp_all

theorem newF_length (R : ℕ → List ℕ) (d : List ℕ) (x : ℕ) :
    newF R d x (R x).length = (R x).filter fun u => rdeg R d u = 2 := by
  rw [newF, List.take_length]

theorem mem_newF {R : ℕ → List ℕ} {d : List ℕ} {x j u : ℕ} (h : u ∈ newF R d x j) :
    u ∈ (R x).take j ∧ rdeg R d u = 2 := by
  simpa [newF] using h

theorem deg_le_length (H : List (ℕ × ℕ)) (v : ℕ) : deg H v ≤ H.length := by
  simp only [deg, row, List.length_map]
  exact List.length_filter_le _ _

section Hist

variable {n : ℕ} {R : ℕ → List ℕ} {kd : ℕ → ℕ} {d l : List ℕ} {x : ℕ}

theorem newF_not_mem (hF : FreeRows n R kd) (hg : FGood n R kd d (x :: l)) {j u : ℕ}
    (hu : u ∈ newF R d x j) : u ∉ d ++ x :: l := fun hm => by
  obtain ⟨h1, h2⟩ := mem_newF hu
  have hx : x < n := hg.lt x (by simp)
  have h1' := List.mem_of_mem_take h1
  have := (hg.mem u (hF.sym.lt x hx u h1') (hF.closed x hx (hg.free x (by simp)) u h1')).1 hm
  omega

/-- The history of the queue during the scan has no repetitions and lies below `n`. -/
theorem hist_nodup (hF : FreeRows n R kd) (hg : FGood n R kd d (x :: l)) (j : ℕ) :
    (d ++ [x] ++ (l ++ newF R d x j)).Nodup ∧ ∀ y ∈ d ++ [x] ++ (l ++ newF R d x j), y < n := by
  have hx : x < n := hg.lt x (by simp)
  have e : d ++ [x] ++ (l ++ newF R d x j) = (d ++ x :: l) ++ newF R d x j := by simp
  rw [e]
  refine ⟨List.nodup_append.2 ⟨hg.nodup, ((hF.sym.nodup x hx).sublist
    (List.take_sublist _ _)).filter _, fun a ha b hb hab => newF_not_mem hF hg hb (hab ▸ ha)⟩,
    fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact hg.lt y hy
  · exact hF.sym.lt x hx y (List.mem_of_mem_take (mem_newF hy).1)

end Hist

/-- The state of the scan of the row of the removed vertex `x` after its first `j` entries,
when `d` was removed before `x` and `l` follows `x` in the queue. -/
structure FScanAt (t a n : ℕ) (H : List (ℕ × ℕ)) (kd : ℕ → ℕ) (d l : List ℕ) (x j : ℕ)
    (ρ : HState) : Prop where
  env : FEnv t a n H ρ
  var_x : ρ.var (t + 3230) = x
  var_r : ρ.var (t + 3231) = freeRnd n (row H) kd x + 1
  var_p : ρ.var (t + 3232) = off H x + j
  var_e : ρ.var (t + 3233) = off H (x + 1)
  flag : ρ.var (t + 3234) = if j < deg H x then 1 else 0
  dg : ρ.arr (a + 1100) = tab n (curScan (row H) d x j)
  rd : ρ.arr (a + 1101) = tab n fun v =>
    if v ∈ d ++ [x] ++ (l ++ newF (row H) d x j) then freeRnd n (row H) kd v else 0
  queue : QueueAt (a + 1102) (t + 3228) (t + 3229) n (d ++ [x]) (l ++ newF (row H) d x j) ρ

/-- **One entry of the scan**, in at most `11` operations. -/
theorem scanRound_wp {t a n : ℕ} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ} {d l : List ℕ} {x j : ℕ}
    {ρ : HState} (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n)
    (hg : FGood n (row H) kd d (x :: l)) (hw : 2 * n + H.length + 4 < 2 ^ w)
    (h : FScanAt t a n H kd d l x j ρ) (hj : j < deg H x) :
    WP w (freePeelScan t a) (fun c ρ' => c ≤ 11 ∧ FScanAt t a n H kd d l x (j + 1) ρ') ρ := by
  obtain ⟨hE, hx, hr, hp, he, hfl, hdg, hrd, hq⟩ := h
  have hxn : x < n := hg.lt x (by simp)
  have hxd : x ∉ d := hg.not_mem
  have hj' : j < (row H x).length := hj
  obtain ⟨u, hu⟩ : ∃ u, (row H x)[j] = u := ⟨_, rfl⟩
  have huR : u ∈ row H x := hu ▸ List.getElem_mem hj'
  have hun : u < n := hF.sym.lt x hxn u huR
  have hxu : x ∈ row H u := hF.sym.symm x hxn u huR
  have hut : u ∉ (row H x).take j := hu ▸ getElem_not_mem_take (hF.sym.nodup x hxn) hj'
  have hNu : (ρ.arr (a + 2))[off H x + j]? = some u := by
    rw [hE.rows x hxn j hj, List.getElem?_eq_getElem hj', hu]
  have hNlt : off H x + j < (ρ.arr (a + 2)).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hNu
    exact absurd hNu (by simp)
  have hNu' : (ρ.arr (a + 2))[off H x + j]?.getD 0 = u := by rw [hNu]; rfl
  have hcu : curScan (row H) d x j u = rdeg (row H) d u :=
    hu ▸ curScan_self (hF.sym.nodup x hxn) hj'
  have hrdeg : rdeg (row H) (d ++ [x]) u + 1 = rdeg (row H) d u := by
    simpa [hxu] using rdeg_append_singleton (S := d) (R := row H) (hF.sym.nodup u hun) hxd
  have hdegH : rdeg (row H) d u ≤ H.length :=
    (rdeg_le_length d u).trans (deg_le_length H u)
  have hpj : off H x + j + 1 ≤ off H (x + 1) := by rw [off_succ]; omega
  have hpn : off H (x + 1) ≤ H.length := off_le_length hHn (by omega)
  have hcur' : ∀ v, Function.update (curScan (row H) d x j) u (rdeg (row H) d u - 1) v =
      curScan (row H) d x (j + 1) v := fun v => by
    rw [curScan_succ (hF.sym.nodup x hxn) hj', hu]
  have hflag : (if off H x + j + 1 < off H (x + 1) then 1 else 0) =
      if j + 1 < deg H x then 1 else 0 := by
    rw [off_succ]; split_ifs <;> omega
  have hrx := rnd_lt hF hxn
  have hql := hq.length_le
  have hE' : ∀ ρ' : HState, ρ'.var t = ρ.var t → ρ'.var (t + 4) = ρ.var (t + 4) →
      ρ'.arr (a + 2) = ρ.arr (a + 2) → ρ'.arr (a + 3) = ρ.arr (a + 3) → FEnv t a n H ρ' :=
    fun ρ' h0 h1 h2 h3 => hE.of_eq h0 h1 h2 h3
  by_cases h2 : rdeg (row H) d u = 2
  · have hk : rdeg (row H) d u - 1 = 1 := by omega
    have hhist := hist_nodup hF hg j
    have hnot : u ∉ d ++ [x] ++ (l ++ newF (row H) d x j) := by
      intro hm
      have e : d ++ [x] ++ (l ++ newF (row H) d x j) = (d ++ x :: l) ++ newF (row H) d x j := by
        simp
      rw [e, List.mem_append] at hm
      rcases hm with hm | hm
      · have := (hg.mem u hun (hF.closed x hxn (hg.free x (by simp)) u huR)).1 hm
        omega
      · exact hut (mem_newF hm).1
    have hcap := length_add_lt_of_nodup hhist.1 hhist.2 hun hnot
    have hcap' : d.length + 1 + (l.length + (newF (row H) d x j).length) < n := by
      simpa using hcap
    have hnew : newF (row H) d x (j + 1) = newF (row H) d x j ++ [u] := by
      rw [newF_succ hj', hu]
      simp [h2]
    have hru : freeRnd n (row H) kd u = freeRnd n (row H) kd x + 1 := hg.rnd_new hF huR h2
    wp_simp [freePeelScan, enq, hE.var_one, hdg, hp, hNu', getD_tab _ hun, hcu, set_tab, hx, hr,
      he, hk, hq.var_tl, hq.length_eq, length_tab]
    refine ⟨hNlt, hun, by omega, hun, by omega, hcap', by omega, by rw [hrd, length_tab]; exact hun,
      by omega, by split_ifs <;> omega, le_rfl, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp), by simp [hx], by simp [hr],
      by simp; omega, by simp [he], by simp [hflag], ?_, ?_, ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, show a + 1100 ≠ a + 1101 by omega,
        show a + 1100 ≠ a + 1102 by omega, ↓reduceIte]
      exact tab_congr fun v _ => by rw [← hcur' v, hk]
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte, hrd, set_tab]
      refine tab_congr fun v _ => ?_
      rw [hnew, Function.update_apply]
      by_cases hv : v = u
      · subst hv
        simp [hru]
      · simp [hv]
    · rw [hnew, ← List.append_assoc]
      exact (hq.enq (by omega) hcap u).of_eq (by simp) (by simp) (by simp)
  · have hk : ¬ rdeg (row H) d u - 1 = 1 := by omega
    have hnew : newF (row H) d x (j + 1) = newF (row H) d x j := by
      rw [newF_succ hj', hu]
      simp [h2]
    wp_simp [freePeelScan, enq, hE.var_one, hdg, hp, hNu', getD_tab _ hun, hcu, set_tab, hx, hr,
      he, hk, length_tab]
    refine ⟨hNlt, hun, by omega, hun, by omega, by split_ifs <;> omega, by omega, ?_⟩
    refine ⟨hE' _ (by simp) (by simp) (by simp) (by simp), by simp [hx], by simp [hr],
      by simp; omega, by simp [he], by simp [hflag], ?_, ?_, ?_⟩
    · simp only [HState.setVar_arr, HState.setArr_arr, ↓reduceIte]
      exact tab_congr fun v _ => hcur' v
    · simp [hrd, hnew]
    · rw [hnew]
      exact hq.of_eq (by simp) (by simp) (by simp)

/-- **The scan of a row.** From the state before the first entry, the loop processes the whole
row of `x` in at most `12 |R x| + 1` operations. -/
theorem scan_wp {t a n : ℕ} {H : List (ℕ × ℕ)} {kd : ℕ → ℕ} {d l : List ℕ} {x : ℕ}
    {ρ : HState} (hF : FreeRows n (row H) kd) (hHn : ∀ p ∈ H, p.1 < n)
    (hg : FGood n (row H) kd d (x :: l)) (hw : 2 * n + H.length + 4 < 2 ^ w)
    (h : FScanAt t a n H kd d l x 0 ρ) :
    WP w (.loop (t + 3234) (freePeelScan t a)) (fun c ρ' => c ≤ 12 * deg H x + 1 ∧
      FScanAt t a n H kd d l x (deg H x) ρ') ρ :=
  wp_loop_count_le (deg H x) (fun j ρ => FScanAt t a n H kd d l x j ρ) (fun _ => 11)
    (fun j ρ hj h => by rw [h.flag]; split_ifs <;> simp <;> omega)
    (fun j ρ hj h => scanRound_wp hF hHn hg hw h hj)
    (fun c ρ hc h => ⟨by simpa [Finset.sum_const, mul_comm] using hc, h⟩) h

end FreePeel

end GraphLinear.KernelMachine
