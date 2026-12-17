import OMAStatements.S_mo_258257

open OMA.S_mo_258257 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258257.main) := fun h => by
  have := h 3 !![1/2, 1/10, 2/5; 1/10, 4/5, 1/10; 2/5, 1/10, 1/2] (fun _ => 1/3) ?_ ?_ ?_ 2 1
  all_goals norm_num [IsPosStochastic, S_mo_258257.IsStationary, cov01, mean, val, probAbove, jointAbove, Fin.forall_fin_succ, Fin.sum_univ_succ] at *
