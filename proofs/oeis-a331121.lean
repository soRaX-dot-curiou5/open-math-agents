import OMAStatements.S_oeis_a331121
import Mathlib

open OMA.S_oeis_a331121 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331121.main) := fun h => by
  have s : sigma 117649 = 137257 := by
    rw [sigma, show 117649 = 7 ^ 6 by rfl, Nat.sum_divisors_prime_pow (by norm_num)]; rfl
  have := (h.ge ⟨⟨⟨37, 323, by simp⟩, by simp [A088535, s]⟩, by simp [A074384, s]⟩ : 117649 ∈ _).2
  have := Nat.sInf_le (m := 2) (s := {k | 0 < k ∧ ¬ tau k ∣ sigma 117649}) ⟨by simp, by rw [s]; decide⟩
  simp_all [a]
