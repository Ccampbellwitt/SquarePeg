import SquarePeg.DiagonalFibers

/-! Integer bookkeeping for the actual two complementary diagonal
marker fibers. The geometric winding cancellation is a hypothesis,
not proved by this algebra. -/

namespace SquarePeg.DiagonalAlternation

/-- The two sign classes on the complementary arc cancel their
corresponding short-arc masses. Selecting equal signs on both
arcs gives an odd combined product degree. -/
theorem same_sign_weight {p n p' n' : ℤ}
    (short : p+n = -1) (pos : p+p'=0) (neg : n+n'=0) :
    p*p'+n*n' = 2*(p*n)-1 := by
  have hp : p'=-p := by omega
  have hn : n'=-n := by omega
  rw [hp,hn]
  calc
    p * (-p) + n * (-n) = -(p+n)^2 + 2*(p*n) := by ring
    _ = 2*(p*n)-1 := by rw [short]; ring

theorem same_sign_odd {p n p' n' : ℤ}
    (short : p+n = -1) (pos : p+p'=0) (neg : n+n'=0) :
    (p*p'+n*n')%2=1 := by
  rw [same_sign_weight short pos neg]
  omega

/-- At least one same-sign two-arc copy has odd signed product. -/
theorem some_sign_odd {p n p' n' : ℤ}
    (short : p+n = -1) (pos : p+p'=0) (neg : n+n'=0) :
    (p*p')%2=1 ∨ (n*n')%2=1 := by
  have h := same_sign_odd short pos neg
  omega

end SquarePeg.DiagonalAlternation
