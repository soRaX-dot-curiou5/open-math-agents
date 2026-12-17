import OMAStatements.S_oeis_a069884
-- Credit: @jeanibarz

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069884.main) := fun ⟨a, s, C, c⟩ => by
  have ⟨⟨l, _, k, e⟩, _⟩ := (s (C + 2) (by simp)).1
  have := c (C + 2) (by simp)
  have := Nat.lt_pow_self ((Nat.one_lt_pow_iff (by simp)).1 (e ▸ l)) (n := C + 2)
  omega
