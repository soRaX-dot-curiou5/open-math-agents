import OMAStatements.S_mo_335895
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open OMA.S_mo_335895 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335895.main) := fun h => by
  obtain ⟨c, -, h2, h3⟩ := h 3 (Setoid.ker fun x =>
    (![![2, 0, 1], ![0, 2, 3], ![1, 3, 3]] : _ → _ → Fin 4) x.1 x.2)
    (by simp [SymmetricBlocks, Fin.forall_fin_succ])
  have := h2 (2, 1) (2, 2) rfl; have := h2 (1, 1) (0, 0) rfl
  have := h3 (0, 1) (0, 2); have := h3 (0, 1) (0, 0); have := h3 (0, 2) (0, 0)
  have := h3 (0, 1) (2, 1); have := h3 (0, 2) (2, 2); have := h3 (1, 1) (2, 1)
  simp at *
  omega
