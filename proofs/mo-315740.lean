import OMAStatements.S_mo_315740

open OMA.S_mo_315740 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315740.main) := fun h => by
  have := h 4 (Int.cast ∘ ![1, 2, 3, 4]) (Int.cast_injective.comp (by decide)) (by simp [Fin.forall_fin_succ]) (Int.cast ∘ ![1, -1, -1, 1]) fun e => by simpa using congrFun e 0
  unfold m at this
  revert this
  all_goals first | rfl | (simp ; norm_cast)
