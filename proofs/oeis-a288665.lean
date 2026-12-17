import OMAStatements.S_oeis_a288665

open OMA.S_oeis_a288665

def e : Option Bool → List Bool
  | none => [false, false]
  | some false => [false, true, true, false]
  | _ => [false, true, false]

def s : Option Bool → List (Option Bool)
  | none => [some false]
  | some false => [some true, none]
  | _ => [none, none]

def b : ℕ → List (Option Bool)
  | 0 => [none]
  | n + 1 => (b n).flatMap s

theorem w n : word n = (b n).flatMap e := by
  have h (l : List _) : scan (l.flatMap e) = (l.flatMap s).flatMap e := by
    induction l with
    | nil => rfl
    | cons x l i => rcases x with _ | _ | _ <;> simp [e, s, scan, i]
  induction n <;> simp_all [word, b, e]

theorem k : ∀ n, (word n).length = a288668 n
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    rw [a288668, ← k n, ← k (n + 1)]
    simp only [w, b]
    induction b n with
    | nil => rfl
    | cons x => rcases x with _ | _ | _ <;> simp [e, s] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288665.main := k
