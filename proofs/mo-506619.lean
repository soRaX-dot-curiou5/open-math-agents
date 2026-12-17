import OMAStatements.S_mo_506619
import Mathlib.Analysis.Complex.Basic

theorem OMA.solution : type_of% @OMA.S_mo_506619.main := by
  let s (z : ℂ) : ℝ := 1 + |z.re| / |z.im|
  have p z : 0 < s z := by positivity
  have q (c : ℝ) (h : c ≠ 0) z : s (c • z) = s z := by simp [s, abs_mul, mul_div_mul_left, h]
  refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun w => (s w)⁻¹ • w, fun t x => ?_, fun y => ⟨s y • y, by simp only [q _ (p y).ne', inv_smul_smul₀ (p y).ne']⟩, fun ⟨g, C, u, v⟩ => ?_⟩
  · by_cases h : t = 0
    · simp [h]
    · simp only [q _ h]; exact smul_comm ..
  have ⟨n, k⟩ := exists_nat_gt C
  have e := u ⟨n, 1⟩
  have a := congrArg s e
  have b := v ⟨n, 1⟩
  simp only [q _ (inv_pos.2 (p _)).ne'] at a
  rw [(inv_smul_eq_iff₀ (p _).ne').1 e, a, norm_smul] at b
  have := le_of_mul_le_mul_right b (norm_pos_iff.2 fun h => by simpa using congrArg Complex.im h)
  simp [s] at this
  linarith [le_abs_self (1 + n : ℝ)]
