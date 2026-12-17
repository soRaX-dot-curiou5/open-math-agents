import OMAStatements.S_mo_225730
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_225730 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225730.main) := fun h => by
  have := h 2 ((1 / 2 : ℝ) • (1 + vecMulVec 1 (star 1))) (-1)
    ⟨(PosSemidef.one.add (posSemidef_vecMulVec_self_star 1)).smul (by norm_num),
      by simp; norm_num, fun i j k => by simp [k]; norm_num⟩
  norm_num [F, quadPsi] at this
