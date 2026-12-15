import Mathlib.Data.Fin.Basic

/-! Parity of the four possible distinguished triangles of a small square.
The inputs are positions of geometric labels 0, 1, 2, 3 after cutting the
parameter circle in the long gap. Only the cyclic-order test uses modular
arithmetic. The middle test uses the ordinary linear order of positions. -/

namespace SquarePeg.MiddleSquare

/-- One incidence if the position of B is strictly between those of A and C. -/
def middle (a b c : Fin 4) : Nat :=
  if (a < b ∧ b < c) ∨ (c < b ∧ b < a) then 1 else 0

/-- Sum over initial labels j, with A = j, B = j+1 and C = j-1. -/
def count (a b c d : Fin 4) : Nat :=
  middle a b d + middle b c a + middle c d b + middle d a c

/-- Consecutive geometric labels advance by one position or retreat by one.
The starting position a is unrestricted. -/
def cyclic (a b c d : Fin 4) : Prop :=
  (b = a + 1 ∧ c = a + 2 ∧ d = a + 3) ∨
  (b = a + 3 ∧ c = a + 2 ∧ d = a + 1)

instance (a b c d : Fin 4) : Decidable (cyclic a b c d) := by
  unfold cyclic
  infer_instance

/-- The distinguished incidence count is odd exactly for the forward and
reverse cyclic orders, allowing all four rotations of either order. -/
theorem count_mod_two :
    ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (count a b c d % 2 = 1 ↔ cyclic a b c d) := by
  decide

/-- The two triangle tests in a diagonal chart. The positions a,b,q,c
refer to consecutive counterclockwise geometric vertices, with a and q
the two possible right vertices. -/
def linked (a b q c : Fin 4) : Nat :=
  if (a < b ∧ b < c) ∧ (b < q ∧ q < c) then 1 else 0

/-- Indicator for the forward cyclic order, regardless of the first mark. -/
def forward (a b q c : Fin 4) : Nat :=
  if (b = a + 1 ∧ q = a + 2 ∧ c = a + 3) then 1 else 0

private def countCheck (a b q c : Fin 4) : Prop :=
  a ≠ b → a ≠ q → a ≠ c → b ≠ q → b ≠ c → q ≠ c →
    linked a b q c + linked b q c a + linked q c a b + linked c a b q =
      forward a b q c

private instance (a b q c : Fin 4) : Decidable (countCheck a b q c) := by
  unfold countCheck
  infer_instance

/-- Exactly one rotation passes both tests in the forward cyclic order.
No other cyclic order contributes. -/
theorem linked_count :
    ∀ a b q c : Fin 4,
      a ≠ b → a ≠ q → a ≠ c → b ≠ q → b ≠ c → q ≠ c →
      linked a b q c + linked b q c a + linked q c a b + linked c a b q =
        forward a b q c := by
  change ∀ a b q c : Fin 4, countCheck a b q c
  decide

end SquarePeg.MiddleSquare
