import GraphLinear.Dense.Contracts
import GraphLinear.Routines.LocalCanon

/-!
# The local canonization routine of the dense branch

The dense branch calls a local canonization routine on every residual component; its contract
is `LocalSpec`. This module instantiates it with the library routine `Routines.Local.localCall`
for a tape program `W` of the Wiebking hypothesis:

* `Entry.loc W x e`: the call with the order in the variable `x`, the vertex colours in the
  array `e`, the pair colours in `e + 1`, the result in `e + 2`, the scratch variables
  `x + 1, …, x + 75` and the scratch arrays `e + 3, …, e + 17`;
* `Entry.locCells n = 8 gadgetOrder n + 1`: the free cells one call needs on a component of
  order at most `n`;
* `Entry.localSpec`: on words of `w` bits with `κ b(n) ≤ w` for some `κ ≥ 18`, `κ ≥ 9 κW`, the
  routine `loc W` satisfies `LocalSpec w n (hW.canonizerAt w) (localCost A j W) (locCells n)`.
-/

namespace GraphLinear.Dense.Entry

open Machine Structured Relations Routines Routines.Tape Routines.Local Scales

variable {A j κW : ℕ} {F : ∀ u, Graph u → Graph u} {W : Program}

/-- The local canonization routine of the dense branch: `localCall` with the order in the
variable `x`, the colours in the arrays `e` and `e + 1`, the result in `e + 2`, the scratch
variables from `x + 1` and the scratch arrays from `e + 3`. -/
def loc (W : Program) (x e : ℕ) : Stmt := localCall W (x + 1) x e (e + 1) (e + 2) (e + 3)

/-- The free cells that one local call needs on a structure of order at most `n`. -/
def locCells (n : ℕ) : ℕ := 8 * gadgetOrder n + 1

/-- The order of the gadget is monotone in the order of the structure. -/
theorem gadgetOrder_mono : Monotone gadgetOrder := fun u v h => by
  rw [gadgetOrder_eq, gadgetOrder_eq]
  have h2 : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **The local canonization routine satisfies the contract of the dense branch.** On words of
`w` bits with `κ b(n) ≤ w`, where `κ ≥ 18` and `κ ≥ 9 κW`, the routine `loc W` canonizes every
coloured structure of order at most `n` with the canonizer `hW.canonizerAt w`, in at most
`localCost A j W k` operations on a structure of order `k`, with `locCells n` free cells. -/
theorem localSpec (hW : WiebkingSpec A j W κW F) {κ w n : ℕ} (hκ : 18 ≤ κ)
    (hκW : 9 * κW ≤ κ) (hw : κ * b n ≤ w) :
    LocalSpec w n (hW.canonizerAt w) (localCost A j W) (locCells n) (loc W) := by
  intro x e k Y σ hk _ _ hx hV hP hR hdead hT hh hcap
  obtain ⟨h1, h2⟩ := localCall_wordSize (κW := κW) hk hκ hκW
  have hpow : 2 ^ wordSize κ n ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hN : gadgetOrder k ≤ gadgetOrder n := gadgetOrder_mono hk
  have hwW : κW * b (gadgetOrder k) ≤ w := h1.trans hw
  unfold locCells at hcap
  refine (localCall_wp hW Y hwW (h2.trans_le hpow) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (by omega)
    (fun B hB1 hB2 => by
      have h := (hdead (B - e) (by omega) (by omega)).1
      rwa [show e + (B - e) = B by omega] at h)
    (by
      have h := (hdead 9 (by omega) (by omega)).2
      rwa [show e + 9 = e + 3 + 6 by omega] at h)
    hx hV hP hR hT hh).mono fun c τ ⟨hc, hres, hkeep, hlive, hused⟩ => ?_
  refine ⟨hc.trans (tapeTime_add_le_localCost hW Y hwW), ?_, hkeep.inp, ?_⟩
  · rw [hres, permWords_eq_tab]
  · exact
      { var := fun y hy => hkeep.var y fun h => hy (by simp only [win]; omega)
        arr := fun B hB => hkeep.arr B fun h => hB (by omega)
        live := by simpa using hlive
        used := by simpa using hused
        out := hkeep.out
        tape := hkeep.tape
        head := hkeep.head }

end GraphLinear.Dense.Entry
