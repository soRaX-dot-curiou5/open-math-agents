import OMAStatements.S_mo_455320
import Mathlib
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_455320.main :=
  ⟨ReaderM Empty, inferInstance, inferInstance, Empty, Unit, nofun, fun _ _ _ _ => funext fun _ => funext nofun,
    fun h => nomatch h ()⟩
