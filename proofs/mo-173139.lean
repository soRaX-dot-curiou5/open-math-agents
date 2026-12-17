import OMAStatements.S_mo_173139
import Mathlib

open OMA.S_mo_173139 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := fun h => by
  have ⟨s, t, _, e⟩ := h (.swap 1 2) 1 (finRotate 3) ⟨by decide, by decide⟩
  let y : Flag := ⟨![1, 1, 0], ![1, -1, 0], by simp, by simp, by simp [Fin.sum_univ_three]⟩
  let z : Flag := ⟨![0, 1, 0], ![1, 0, 0], by simp, by simp, by simp [Fin.sum_univ_three]⟩
  have a : S_mo_173139.translate (.swap 1 2) y ∈ richardson s t := e ▸ ⟨y, by simp [richardson, y, Fin.forall_fin_succ], rfl⟩
  have b : z ∈ richardson s t := by
    simp [richardson, S_mo_173139.translate, y, Fin.forall_fin_succ, Equiv.swap_apply_def] at a ⊢
    grind
  rw [← e] at b
  obtain ⟨x, ⟨i, _⟩, k⟩ := b
  have := congrArg (·.p 1) k
  simp [S_mo_173139.translate, z, i 2] at this
