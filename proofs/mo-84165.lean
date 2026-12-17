import OMAStatements.S_mo_84165

open MvPolynomial OMA.S_mo_84165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := fun h => by
  have ⟨i, k⟩ := h (-1) (by norm_num) 1 one_ne_zero (by simp [F])
  fin_cases i <;> simp [F, Fin.sum_univ_five, Fin.prod_univ_five] at k
