import GraphLinear.KernelMachine.SeedBuild

/-!
# The machine builds the forest of the unfoldings: the queue

The construction of the forest of the unfoldings on the machine. `rootsP t a` appends the roots: the
candidates of the list `1011` whose flag in `1012` is set, with their marks (`rootsP_wp`, at most
`15 N* + 3` operations). `bfsLoop t a` then processes the nodes in order, the node `p` in the
variable `t + 1420`, appending the children of every node of depth below `r` (`round_wp` for one
node, `bfsLoop_wp` for the queue): it stops when it has processed all nodes, and the arrays then
hold the forest `Model.full` of the roots (`Model.bfs_full`). With at most `Δ` arcs at every vertex
the queue costs at most `(17 + 23 Δ)` operations per node.
-/

namespace GraphLinear.KernelMachine.SeedBuild

open Structured Routines SeedForest

variable {w : ℕ}

/-! ### One node of the queue -/

/-- Process the node `p` (in `t + 1420`): append its children if its depth is below `r`, then
move to the next node and test whether it is stored. -/
def round (t a : ℕ) : Stmt :=
  .seq (.load (t + 1422) (a + 1103) (t + 1420)) <|
    .seq (.load (t + 1423) (a + 1104) (t + 1420)) <|
    .seq (.load (t + 1424) (a + 1102) (t + 1420)) <|
    .seq (.alu .lt (t + 1425) (t + 1424) (t + 1401)) <|
    .seq (.ite (t + 1425) (expand t a) .skip) <|
    .seq (.alu .add (t + 1420) (t + 1420) (t + 4)) (.alu .lt (t + 1421) (t + 1420) (t + 1403))

/-- **One node of the queue.** -/
theorem round_wp {t a n A Δ : ℕ} {M : Model} {ko : ℕ → ℕ} {xs : List ℕ} {p : ℕ} {ρ : HState}
    (hF : Fits n A M ko) (hΔ : ∀ v, (M.out v).length ≤ Δ) (hE : Env t a n A M ko ρ)
    (hN : Nodes a n (M.bfs xs p) ρ) (hcnt : ρ.var (t + 1403) = (M.bfs xs p).length)
    (hp : ρ.var (t + 1420) = p) (hpl : p < (M.bfs xs p).length)
    (hlen : (M.bfs xs (p + 1)).length ≤ n) (hvn : ((M.bfs xs p).getD p z).vx < n)
    (hw : 2 * (n + A + 1) < 2 ^ w) (hrw : M.r < 2 ^ w) :
    WP w (round t a) (fun c ρ' => c ≤ 16 + 23 * Δ ∧ Nodes a n (M.bfs xs (p + 1)) ρ' ∧
      ρ'.var (t + 1403) = (M.bfs xs (p + 1)).length ∧ ρ'.var (t + 1420) = p + 1 ∧
      ρ'.var (t + 1421) = (if p + 1 < (M.bfs xs (p + 1)).length then 1 else 0) ∧
      Keeps (bv t 1420) (ba a) ρ ρ') ρ := by
  obtain ⟨u, hu⟩ : ∃ u, (M.bfs xs p).getD p z = u := ⟨_, rfl⟩
  have hb : M.bfs xs (p + 1) = M.bfs xs p ++ M.kids p u := by rw [← hu]; rfl
  rw [hu] at hvn
  have hpn : p < n := by rw [hb, List.length_append] at hlen; omega
  have hpw : p + 1 < 2 ^ w := by omega
  by_cases hdep : u.dep < M.r
  · wp_simp [round, hp, hN.vx, hN.ex, hN.dep, getD_nodeTab _ hpn, length_nodeTab, hE.var_r,
      hdep, hu]
    have hlen' : (M.bfs xs p ++ M.kids p u).length ≤ n := hb ▸ hlen
    refine ⟨hpn, hpn, hpn, by omega, (expand_wp hF
      ((((hE.setVar (by omega) _).setVar (by omega) _).setVar (by omega) _).setVar (by omega) _)
      ((((hN.setVar _ _).setVar _ _).setVar _ _).setVar _ _) (by simp [hcnt]) (by simp [hp])
      (by simp) (by simp) (by simp) hdep hvn hpl hlen' hw hrw).mono
        fun c ρ' ⟨hc, hN', hcnt', hK⟩ => ?_⟩
    have hK₁ : Keeps (bv t 1420) (ba a) ρ
        ((((ρ.setVar (t + 1422) u.vx).setVar (t + 1423) u.ex).setVar (t + 1424) u.dep).setVar
          (t + 1425) 1) :=
      ((((Keeps.refl ρ).setVar (by simp [bv]) _).setVar (by simp [bv]) _).setVar
        (by simp [bv]) _).setVar (by simp [bv]) _
    have h1420 : ρ'.var (t + 1420) = p := by
      rw [hK.var _ (by simp only [bv]; omega)]; simp [hp]
    have h4 : ρ'.var (t + 4) = 1 := by
      rw [hK.var _ (by simp only [bv]; omega)]; simp [hE.var_one]
    have hΔu := hΔ u.vx
    rw [← hb] at hN' hcnt'
    rw [h1420, h4, hcnt']
    refine ⟨hpw, by split_ifs <;> omega, by omega, (hN'.setVar _ _).setVar _ _, by simp,
      rfl, rfl, ?_⟩
    exact ((hK₁.trans (hK.mono (fun x h => by simp only [bv] at h ⊢; omega) fun B h => h)).setVar
      (by simp [bv]) _).setVar (by simp [bv]) _
  · have hk : M.kids p u = [] := M.kids_of_le (by omega)
    wp_simp [round, hp, hN.vx, hN.ex, hN.dep, getD_nodeTab _ hpn, length_nodeTab, hE.var_r,
      hdep, hu, hE.var_one, hcnt]
    have hb' : M.bfs xs (p + 1) = M.bfs xs p := by rw [hb, hk, List.append_nil]
    rw [hb']
    refine ⟨hpn, hpn, hpn, hpw, by split_ifs <;> omega, by omega,
      ((((((hN.setVar _ _).setVar _ _).setVar _ _).setVar _ _).setVar _ _).setVar _ _), rfl, rfl,
      ?_⟩
    exact (((((((Keeps.refl ρ).setVar (by simp [bv]) _).setVar (by simp [bv]) _).setVar
      (by simp [bv]) _).setVar (by simp [bv]) _).setVar (by simp [bv]) _).setVar
        (by simp [bv]) _)

/-! ### The roots -/

/-- One candidate `x = CAND[i]` (`i` in `t + 1410`): if its flag is set, append its root. -/
def rootBody (t a : ℕ) : Stmt :=
  .seq (.load (t + 1412) (a + 1011) (t + 1410)) <|
    .seq (.load (t + 1413) (a + 1012) (t + 1412)) <|
    .ite (t + 1413)
      (.seq (.load (t + 1414) (a + 1010) (t + 1412)) <|
        .seq (.alu .lt (t + 1415) (t + 1402) (t + 1414)) <|
        appendNode t a (t + 1402) (t + 1415) (t + 1402) (t + 1412) (t + 1402)) .skip

/-- The roots: the candidates `0, …, N* - 1` of the list `1011` (`N*` in `t + 1220`) whose flag
in `1012` is set. -/
def rootsP (t a : ℕ) : Stmt := forLoop (t + 1410) (t + 1220) (t + 1411) (t + 4) (rootBody t a)

/-- The flagged entries among the first `k` entries of the list `cl`. -/
def roots (cl fl : List ℕ) (k : ℕ) : List ℕ := (cl.take k).filter fun x => fl[x]?.getD 0 ≠ 0

theorem roots_succ (cl fl : List ℕ) {k : ℕ} (hk : k < cl.length) :
    roots cl fl (k + 1) = roots cl fl k ++ if fl[cl[k]]?.getD 0 ≠ 0 then [cl[k]] else [] := by
  rw [roots, roots, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.filter_append]
  congr 1
  by_cases h : fl[cl[k]]?.getD 0 = 0 <;> simp [h]

theorem length_roots_le (cl fl : List ℕ) {k N : ℕ} (h : k ≤ N) (hN : N ≤ cl.length) :
    (roots cl fl k).length ≤ (roots cl fl N).length := by
  induction N with
  | zero => obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · rw [roots_succ cl fl (by omega), List.length_append]
      have := ih (by omega) (by omega)
      omega
    · obtain rfl : k = N + 1 := by omega
      exact le_rfl

theorem nodes_nil {a n : ℕ} {ρ : HState} (h : ∀ i < 5, ρ.arr (a + 1100 + i) = tab n fun _ => 0) :
    Nodes a n [] ρ :=
  ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩

theorem rootBody_core {t a n A k : ℕ} {M : Model} {ko : ℕ → ℕ} {cl fl : List ℕ} {ρ : HState}
    (hE : Env t a n A M ko ρ) (hN : Nodes a n ((roots cl fl k).map M.root) ρ)
    (hcnt : ρ.var (t + 1403) = (roots cl fl k).length)
    (hC : ρ.arr (a + 1011) = cl) (hFl : ρ.arr (a + 1012) = fl) (hi : ρ.var (t + 1410) = k)
    (hk : k < cl.length) (hcl : ∀ x ∈ cl, x < n) (hfl : fl.length = n)
    (hsk : (roots cl fl (k + 1)).length ≤ n) (hw : 2 * (n + A + 1) < 2 ^ w) :
    WP w (rootBody t a) (fun c ρ' => c ≤ 12 ∧
      Nodes a n ((roots cl fl (k + 1)).map M.root) ρ' ∧
      ρ'.var (t + 1403) = (roots cl fl (k + 1)).length) ρ := by
  have hx := hcl _ (List.getElem_mem hk)
  have hck : cl[k]?.getD 0 = cl[k] := by rw [List.getElem?_eq_getElem hk, Option.getD_some]
  by_cases hf : fl[cl[k]]?.getD 0 = 0
  · have hr : roots cl fl (k + 1) = roots cl fl k := by
      rw [roots_succ cl fl hk]; simp [hf]
    wp_simp [rootBody, hi, hC, hFl, hck, hf, hfl, hx]
    rw [hr]
    exact ⟨hk, by omega, (hN.setVar _ _).setVar _ _, hcnt⟩
  · have hr : roots cl fl (k + 1) = roots cl fl k ++ [cl[k]] := by
      rw [roots_succ cl fl hk]; simp [hf]
    have hsk' := hsk
    rw [hr, List.length_append, List.length_singleton] at hsk'
    have hmk : M.mark cl[k] ≤ 1 := by rw [← hE.lc]; split_ifs <;> omega
    wp_simp [rootBody, appendNode, hi, hC, hFl, hck, hf, hfl, hx, hE.var_zero, hE.lc,
      hE.lcl, hE.var_one, hcnt, hN.par, hN.mark, hN.dep, hN.vx, hN.ex]
    rw [hr, List.map_append, List.map_singleton]
    refine ⟨hk, by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
      by simp; omega, by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩ <;>
    · simp only [HState.setVar_arr, HState.setArr_arr, Nat.add_left_cancel_iff,
        Nat.reduceEqDiff, ↓reduceIte]
      exact set_nodeTab' (by simp) rfl

/-- One candidate, with its frame. -/
theorem rootBody_wp {t a n A k : ℕ} {M : Model} {ko : ℕ → ℕ} {cl fl : List ℕ} {ρ : HState}
    (hE : Env t a n A M ko ρ) (hN : Nodes a n ((roots cl fl k).map M.root) ρ)
    (hcnt : ρ.var (t + 1403) = (roots cl fl k).length)
    (hC : ρ.arr (a + 1011) = cl) (hFl : ρ.arr (a + 1012) = fl) (hi : ρ.var (t + 1410) = k)
    (hk : k < cl.length) (hcl : ∀ x ∈ cl, x < n) (hfl : fl.length = n)
    (hsk : (roots cl fl (k + 1)).length ≤ n) (hw : 2 * (n + A + 1) < 2 ^ w) :
    WP w (rootBody t a) (fun c ρ' => c ≤ 12 ∧
      Nodes a n ((roots cl fl (k + 1)).map M.root) ρ' ∧
      ρ'.var (t + 1403) = (roots cl fl (k + 1)).length ∧ Keeps (bv t 1412) (ba a) ρ ρ') ρ :=
  (rootBody_core hE hN hcnt hC hFl hi hk hcl hfl hsk hw).frame'.mono
    fun _ _ ⟨⟨h1, h2, h3⟩, hf⟩ => ⟨h1, h2, h3, hf.keeps
      (fun x h => by
        simp only [rootBody, appendNode, Stmt.Assigns, false_or, or_false] at h
        simp only [bv]; omega)
      (fun B h => by
        simp only [rootBody, appendNode, Stmt.Writes, or_false, false_or] at h
        simp only [ba]; omega)
      (by simp [rootBody, appendNode, Stmt.Reads]) (by simp [rootBody, appendNode, Stmt.Prints])
      (by simp [rootBody, appendNode, Stmt.Moves])⟩

/-- **The roots**: the roots of the flagged candidates are appended, in at most `15 N* + 3`
operations. -/
theorem rootsP_wp {t a n A : ℕ} {M : Model} {ko : ℕ → ℕ} {cl fl : List ℕ} {ρ : HState}
    (hE : Env t a n A M ko ρ) (hN : Nodes a n [] ρ) (hcnt : ρ.var (t + 1403) = 0)
    (hC : ρ.arr (a + 1011) = cl) (hFl : ρ.arr (a + 1012) = fl)
    (hNc : ρ.var (t + 1220) = cl.length) (hcl : ∀ x ∈ cl, x < n) (hcln : cl.length ≤ n)
    (hfl : fl.length = n)
    (hsz : (roots cl fl cl.length).length ≤ n) (hw : 2 * (n + A + 1) < 2 ^ w) :
    WP w (rootsP t a) (fun c ρ' => c ≤ cl.length * 15 + 3 ∧
      Nodes a n ((roots cl fl cl.length).map M.root) ρ' ∧
      ρ'.var (t + 1403) = (roots cl fl cl.length).length ∧ Keeps (bv t 1410) (ba a) ρ ρ') ρ := by
  refine forLoop_wp_const cl.length (fun k ρ' => Env t a n A M ko ρ' ∧
      Nodes a n ((roots cl fl k).map M.root) ρ' ∧ ρ'.var (t + 1403) = (roots cl fl k).length ∧
      Keeps (bv t 1410) (ba a) ρ ρ') 12
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [rootBody, appendNode, Stmt.Assigns]) (by simp [rootBody, appendNode, Stmt.Assigns])
    (by simp [rootBody, appendNode, Stmt.Assigns]) hNc hE.var_one (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro k ρ' v ⟨h1, h2, h3, h4⟩
    exact ⟨h1.setVar (by omega) v, h2.setVar _ _, by simp [h3], h4.setVar (by simp [bv]) v⟩
  · rintro k ρ' v ⟨h1, h2, h3, h4⟩
    exact ⟨h1.setVar (by omega) v, h2.setVar _ _, by simp [h3], h4.setVar (by simp [bv]) v⟩
  · exact ⟨hE, by simpa [roots] using hN, by simp [roots, hcnt], Keeps.refl ρ⟩
  · rintro k ρ' hk ⟨h1, h2, h3, h4⟩ hi _ _
    have hC' : ρ'.arr (a + 1011) = cl := by rw [h4.arr _ fun h => by simp [ba] at h]; exact hC
    have hF' : ρ'.arr (a + 1012) = fl := by rw [h4.arr _ fun h => by simp [ba] at h]; exact hFl
    have hsk : (roots cl fl (k + 1)).length ≤ n :=
      (length_roots_le cl fl (show k + 1 ≤ cl.length by omega) le_rfl).trans hsz
    refine (rootBody_wp h1 h2 h3 hC' hF' hi hk hcl hfl hsk hw).mono
      fun c ρ'' ⟨hc, n2, n3, hk2⟩ => ⟨hc, h1.keeps hk2 (fun x h => by
        simp only [bv] at h; omega) fun B h => h.1, n2, n3, h4.trans (hk2.mono
          (fun x h => by simp only [bv] at h ⊢; omega) fun B h => h)⟩
  · rintro c ρ' hc ⟨-, h2, h3, h4⟩ - - - -
    exact ⟨by rw [Nat.mul_comm]; omega, h2, h3, h4⟩

/-! ### The queue -/

/-- The queue: process the nodes `0, 1, …` while they are stored. -/
def bfsLoop (t a : ℕ) : Stmt :=
  .seq (.const (t + 1420) 0) <| .seq (.alu .lt (t + 1421) (t + 1420) (t + 1403)) <|
    .loop (t + 1421) (round t a)

/-- **The queue builds the forest**: from the roots `xs`, with at most `Δ` arcs at every vertex,
a forest of at most `n` nodes and end vertices below `n`, the arrays receive the forest
`Model.full` of the roots in at most `(17 + 23 Δ)` operations per node. -/
theorem bfsLoop_wp {t a n A Δ : ℕ} {M : Model} {ko : ℕ → ℕ} {xs : List ℕ} {ρ : HState}
    (hF : Fits n A M ko) (hΔ : ∀ v, (M.out v).length ≤ Δ) (hE : Env t a n A M ko ρ)
    (hN : Nodes a n (xs.map M.root) ρ) (hcnt : ρ.var (t + 1403) = xs.length)
    (hsz : (M.full xs).length ≤ n) (hvx : ∀ u ∈ M.full xs, u.vx < n)
    (hw : 2 * (n + A + 1) < 2 ^ w) (hrw : M.r < 2 ^ w) :
    WP w (bfsLoop t a) (fun c ρ' => c ≤ (M.full xs).length * (17 + 23 * Δ) + 3 ∧
      Nodes a n (M.full xs) ρ' ∧ ρ'.var (t + 1403) = (M.full xs).length ∧
      Keeps (bv t 1420) (ba a) ρ ρ') ρ := by
  set N := (M.full xs).length with hNdef
  have hb0 : M.bfs xs 0 = xs.map M.root := rfl
  have hx0 : xs.length = (M.bfs xs 0).length := by simp [hb0]
  wp_simp [bfsLoop, hcnt]
  refine ⟨by split_ifs <;> omega, ?_⟩
  have hgetD : ∀ i < N, (M.bfs xs i).getD i z = (M.full xs).getD i z := fun i hi => by
    obtain ⟨T, hT⟩ := M.bfs_prefix xs hi.le
    conv_rhs => rw [← hT]
    exact (Model.getD_append_left (M.lt_length_bfs xs hi)).symm
  refine wp_loop_count_le N (fun i ρ' => Env t a n A M ko ρ' ∧ Nodes a n (M.bfs xs i) ρ' ∧
      ρ'.var (t + 1403) = (M.bfs xs i).length ∧ ρ'.var (t + 1420) = i ∧
      ρ'.var (t + 1421) = (if i < (M.bfs xs i).length then 1 else 0) ∧
      Keeps (bv t 1420) (ba a) ρ ρ') (fun _ => 16 + 23 * Δ) ?_ ?_ ?_ ?_
  · rintro i ρ' hi ⟨-, -, -, -, h5, -⟩
    rw [h5]
    rcases Nat.lt_or_ge i N with h | h
    · simp [M.lt_length_bfs xs h, show i ≠ N by omega]
    · obtain rfl : i = N := by omega
      simp [hNdef, M.bfs_full]
  · rintro i ρ' hi ⟨h1, h2, h3, h4, -, h6⟩
    have hlen : (M.bfs xs (i + 1)).length ≤ n := by
      have := (M.bfs_prefix xs (show i + 1 ≤ N by omega)).length_le
      omega
    have hvn : ((M.bfs xs i).getD i z).vx < n := by
      rw [hgetD i hi]
      exact hvx _ (M.getD_mem_full xs hi)
    refine (round_wp hF hΔ h1 h2 h3 h4 (M.lt_length_bfs xs hi) hlen hvn hw hrw).mono
      fun c ρ'' ⟨hc, n2, n3, n4, n5, hk⟩ => ⟨hc, h1.keeps hk (fun x h => by
        simp only [bv] at h; omega) fun B h => h.1, n2, n3, n4, n5, h6.trans hk⟩
  · rintro c ρ' hc ⟨-, h2, h3, -, -, h6⟩
    rw [M.bfs_full] at h2 h3
    refine ⟨?_, h2, h3, h6⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
    nlinarith
  · refine ⟨hE.setVar (by omega) _ |>.setVar (by omega) _, (hN.setVar _ _).setVar _ _,
      by simp [hcnt, hx0], by simp, by simp [hx0], ?_⟩
    exact ((Keeps.refl ρ).setVar (by simp [bv]) _).setVar (by simp [bv]) _

end GraphLinear.KernelMachine.SeedBuild
