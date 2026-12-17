import OMAStatements.S_mo_421926
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_421926.main :=
  ⟨by decide, fun x y h => by and_intros <;> nlinarith ⟩
