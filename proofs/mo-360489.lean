import OMAStatements.S_mo_360489

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360489.main) := fun h => by
  let Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) := .proj 0 1
  have k : ∀ v : Fin 2 → ZMod 2, v 0 + v 1 = if v = 0 ∨ Q v = 1 then 0 else 1 := by decide
  have := h 1 one_pos Q ⟨by intro v; revert v; decide, by intro v; revert v; decide⟩ (.proj 0 + .proj 1)
    fun f v => by simp [k]
  simpa using congr($this ![1, 0])
