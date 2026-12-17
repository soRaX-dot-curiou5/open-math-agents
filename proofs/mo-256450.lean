import OMAStatements.S_mo_256450
import Mathlib

open OMA.S_mo_256450

theorem OMA.solution : type_of% @OMA.S_mo_256450.main := fun h => by
  let y : ℤ → ℝ := fun n => (-1) ^ n
  have e : shift (shift y) = y := funext fun n => by simp [y, shift, zpow_add_one₀]
  obtain ⟨f, -, hf, hc⟩ := h Unit (fun _ => {y, shift y}) (fun _ => ⟨y, by simp⟩)
    (fun _ => (Set.toFinite _).isClosed) (fun _ _ => Subsingleton.measurableSet)
    fun _ => by rw [Set.image_pair, e, Set.pair_comm]
  have : f default = shift (f default) := congrFun hc default
  obtain h | h : f default = y ∨ f default = shift y := hf default <;>
    simp [h] at this <;> have := congrFun this 0 <;> norm_num [shift] at this
