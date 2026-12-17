import OMAStatements.S_oeis_a097391

open OMA.S_oeis_a097391

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a097391.main) := fun h => by
  obtain ⟨e⟩ := h 4 le_rfl
  rw [show solidCount 4 / 3 = 1 by decide] at e
  absurd congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨{(1, 3)}, by simp [admissible]⟩)
    (e.symm ⟨{(3, 1)}, by simp [admissible]⟩)))
  decide
