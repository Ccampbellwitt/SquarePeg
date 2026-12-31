import Mathlib

/-! Scalar bookkeeping for the adaptive local-middle two-collar
construction.  The parameter closeness, tangent-disk winding,
degree localization and continuation are paper inputs. -/

namespace SquarePeg.LocalMiddleCharge

/-- In the low gap collar, the complementary gap is uniquely largest. -/
theorem low_middle {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hr : r < 1/4) :
    3/4 < 1-r ∧ a < 1-r ∧ r-a < 1-r := by
  constructor
  · linarith
  constructor <;> linarith

/-- In the high collar a large gap must be one of the two internal
gaps.  These two possibilities are mutually exclusive. -/
theorem high_middle {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hr : 3/4 < r) (hupper : r ≤ 1)
    (big : 3/4 < a ∨ 3/4 < r-a ∨ 3/4 < 1-r) :
    (3/4 < a ∧ r-a < a ∧ 1-r < a) ∨
      (3/4 < r-a ∧ a < r-a ∧ 1-r < r-a) := by
  rcases big with h | h | h
  · left
    constructor
    · exact h
    constructor <;> linarith
  · right
    constructor
    · exact h
    constructor <;> linarith
  · linarith

/-- Once each endpoint's total unmarked signed degree vanishes,
the two physical collar differences have opposite signs. -/
theorem opposite_gap_difference {i0 e0 i1 e1 : ℤ}
    (h0 : i0+e0=0) (h1 : i1+e1=0) :
    i0-i1 = -(e0-e1) := by omega

/-- A balanced difference transfers odd low-gap charge to at
least one of the two high-gap role pieces. -/
theorem balanced_odd_split {i0 i1 x y : ℤ}
    (balanced : i0-i1=0) (split : i1=x+y) (odd0 : i0%2=1) :
    x%2=1 ∨ y%2=1 := by omega

/-- Rolewise cancellation supplies the other odd prediction sign. -/
theorem opposite_odd {i e : ℤ} (total : i+e=0) (oddI : i%2=1) :
    e%2=1 := by omega

end SquarePeg.LocalMiddleCharge
