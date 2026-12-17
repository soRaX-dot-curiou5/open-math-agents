import OMAStatements.S_mo_448379

open OMA.S_mo_448379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448379.main) := fun h => by
  have := (Submodule.span_le (p := LinearMap.ker (Finsupp.linearCombination ℤ Prod.fst))).2
    (by rintro _ ⟨x, n, rfl⟩; simp [e])
    ((h.1 (e (1, 0) - e (-1, 0))).1 fun y => by simp [pairWith, e, geom])
  simp [e] at this
