import GraphLinear.BlocksMachine.Frames

/-!
# A tactic for frames

`fr_close [lemmas]` closes a goal `Fr W B ρ ρ'` where `ρ'` is `ρ` after assignments and stores
(`HState.setVar`, `HState.setArr`), given the simp lemmas that unfold `W` and `B`: the variables
and arrays outside the two sets keep their values, every array its length.
-/

namespace GraphLinear.PhasesMachine

open Structured BlocksMachine

/-- Close a frame goal `Fr W B ρ ρ'` where `ρ'` is `ρ` after assignments and stores, given the
simp lemmas that unfold `W` and `B`. -/
syntax "fr_close" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| fr_close [$xs,*]) => `(tactic| (
      refine ⟨fun x hx => ?_, fun A hA => ?_, fun A => ?_, rfl, rfl, rfl, rfl, rfl⟩
      · try simp only [$xs,*] at hx
        try simp only [HState.setVar_apply, HState.setArr_var]
        try split_ifs
        all_goals first | rfl | omega
      · try simp only [$xs,*] at hA
        try simp only [HState.setVar_arr, HState.setArr_arr]
        try split_ifs
        all_goals first | rfl | omega
      · try simp only [HState.setVar_arr, HState.setArr_arr]
        try split_ifs
        all_goals (try subst_vars) <;> simp))

end GraphLinear.PhasesMachine
