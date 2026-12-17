import OMAStatements.S_oeis_a084199
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a084199.main) := fun h => by
  obtain ⟨n, h⟩ := h 5 (by norm_num)
  simp [OMA.S_oeis_a084199.a] at h
  split_ifs at h with hS
  · obtain ⟨-, h5, h6⟩ := h ▸ Nat.sInf_mem hS
    exact h.not_lt (lt_of_le_of_lt (Nat.sInf_le ⟨Nat.prime_two, by omega, dvd_trans ⟨2, rfl⟩ h6⟩) (by norm_num))
  omega
