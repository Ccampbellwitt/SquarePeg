import Mathlib.Tactic.Linarith

namespace SquarePeg.LiftedBank

/-- Signs of the selected proper crossings in radial order, true for positive. -/
def surplus : List Bool → ℤ
  | [] => 0
  | true :: xs => 1 + surplus xs
  | false :: xs => -1 + surplus xs

/-- Count adjacent positive pairs, carrying the previous sign. -/
def slots : Bool → List Bool → ℤ
  | _, [] => 0
  | prev, true :: xs => (if prev then 1 else 0) + slots true xs
  | _, false :: xs => slots false xs

theorem slots_bound (xs : List Bool) (prev : Bool) :
    surplus xs ≤ slots prev xs + (if prev then 0 else 1) := by
  induction xs generalizing prev with
  | nil => cases prev <;> simp [surplus, slots]
  | cons b xs ih =>
    have h := ih b
    cases b <;> cases prev <;> simp [slots, surplus] at * <;> omega

theorem bank_count (xs : List Bool) (k : ℤ) (h : k+1 ≤ surplus xs) :
    k ≤ slots false xs := by
  have hh := slots_bound xs false
  simp at hh
  omega

end SquarePeg.LiftedBank
