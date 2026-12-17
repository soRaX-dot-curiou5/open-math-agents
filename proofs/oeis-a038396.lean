import OMAStatements.S_oeis_a038396
import Mathlib

open OMA.S_oeis_a038396 in
theorem OMA.solution : type_of% @OMA.S_oeis_a038396.main := by
  rintro n hn ⟨m, k, _, hk, h⟩
  have A n : a (n + 1) % 4 = 2 := by
    induction n with
    | zero => rfl
    | succ n i =>
      have : 2 * 2 ∣ 2 * (n + 1 + 1) * 10 ^ (Nat.digits 10 (a (n + 1))).length :=
        mul_dvd_mul (by simp) (dvd_pow (by simp) (by simp [Nat.digits_eq_nil_iff_eq_zero]; omega))
      rw [a] <;> omega
  have := A (n - 1)
  rw [Nat.sub_add_cancel hn, h] at this
  have := (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ m ^ k)) 2).trans (pow_dvd_pow m hk)
  omega
