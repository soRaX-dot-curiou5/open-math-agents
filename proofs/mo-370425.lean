import OMAStatements.S_mo_370425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370425.main := by
  rintro A _ _ _ _ W (h | h) f g
  · rw [← h, star_mul, star_star]
  · have a := (h (f + g)).2
    have b := (h (f + Complex.I • g)).2
    have c := (h f).2
    have d := (h g).2
    simp [add_mul, mul_add, c, d] at a b
    apply Complex.ext <;> simp <;> linarith
