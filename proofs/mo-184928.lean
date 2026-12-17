import OMAStatements.S_mo_184928
import Mathlib
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_184928.main := fun h => by
  have := h 4 (by simp) (X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3) (fun e => absurd congr(eval ![2, 1] $e) (by norm_num))
    (fun x y => by norm_num [show 2 * Real.pi / 4 = Real.pi / 2 by ring]; ring) fun x y => by simp; ring
  grind
