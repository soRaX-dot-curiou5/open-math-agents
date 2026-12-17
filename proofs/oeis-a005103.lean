import OMAStatements.S_oeis_a005103
import Mathlib

open OMA.S_oeis_a005103 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005103.main) := fun h => by
  have c (k : Fin 10) := congrArg (coeff (k + 1)) h
  simp [Fin.forall_fin_succ, sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X, ← map_ofNat (C : ℤ →+* _), -eq_intCast] at c
  omega
