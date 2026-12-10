import SquarePeg.CompletionClearanceParity

namespace SquarePeg

/-- Opposite-pair conservation for an isotropic quadratic potential
    on a rectangle expressed by its center and equal half diagonals. -/
theorem gracefulPotential_balance
    (mx my ux uy vx vy a bx b_y c : ℝ)
    (h : ux^2+uy^2=vx^2+vy^2) :
    (a*((mx+ux)^2+(my+uy)^2)+bx*(mx+ux)+b_y*(my+uy)+c) +
    (a*((mx-ux)^2+(my-uy)^2)+bx*(mx-ux)+b_y*(my-uy)+c) =
    (a*((mx+vx)^2+(my+vy)^2)+bx*(mx+vx)+b_y*(my+vy)+c) +
    (a*((mx-vx)^2+(my-vy)^2)+bx*(mx-vx)+b_y*(my-vy)+c) := by
  calc
    _ = 2*a*(mx^2+my^2+ux^2+uy^2)+2*bx*mx+2*b_y*my+2*c := by ring
    _ = 2*a*(mx^2+my^2+vx^2+vy^2)+2*bx*mx+2*b_y*my+2*c := by
      rw [show mx^2+my^2+ux^2+uy^2 = mx^2+my^2+vx^2+vy^2 by linarith]
    _ = _ := by ring

/-- Only two ordered comparisons, not full monotonicity, suffice. -/
theorem gracefulPotential_two_pairs (A B C D : ℝ)
    (h : A+C=B+D) (hAB : A ≤ B) (hCD : C ≤ D) :
    A=B ∧ C=D := by
  constructor <;> linarith

/-- A weakly monotone potential must tie on the first and third edges;
    the two levels need not coincide. -/
theorem gracefulPotential_weak_monotone (A B C D : ℝ)
    (h : A+C=B+D) (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) :
    A=B ∧ C=D := by
  exact gracefulPotential_two_pairs A B C D h hAB hCD

/-- Two successive radial-core contacts would force the opposite
    adjacent contact to remain inside the cutting circle. -/
theorem gracefulPotential_two_core (r s ρ : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hρ : 0 ≤ ρ) (h : r+s ≤ ρ) :
    r^2+s^2 ≤ ρ^2 := by
  have h₁ := mul_nonneg hr (le_of_lt hs)
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ρ+r+s by linarith)
  nlinarith

/-- A stronger strict version for a nonzero first radial contact. -/
theorem gracefulPotential_two_core_strict (r s ρ : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hρ : 0 ≤ ρ) (h : r+s ≤ ρ) :
    r^2+s^2 < ρ^2 := by
  have h₁ := mul_pos hr hs
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ρ+r+s by linarith)
  nlinarith

/-- The original right-angle contact is a strict radial maximum. -/
theorem gracefulPotential_radial_peak (Q P C T R : ℝ)
    (h : Q+C=P+T) (hQ : Q ≤ R) (hP : R < P) (hT : R < T) :
    P < C ∧ T < C := by
  constructor <;> linarith

/-- Exact radial drop at the last original contact. -/
theorem gracefulPotential_peak_margin (Q P C T R : ℝ)
    (h : Q+C=P+T) (hP : R ≤ P) :
    R-Q ≤ C-T := by linarith

/-- Local strip localization, written without division. -/
theorem gracefulPotential_collar (M ρ k : ℝ)
    (hk : k < 1/2) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (h : M ≤ ρ+k*M) : M < 2*ρ := by
  by_contra hn
  have hm : 2*ρ ≤ M := le_of_not_gt hn
  have hp : 0 < M := by linarith
  have hprod := mul_pos (sub_pos.mpr hk) hp
  nlinarith

/-- A potential can decrease on a square edge only by exactly the
    increase on its opposite edge. -/
theorem gracefulPotential_reversal (A B C D : ℝ)
    (h : A+C=B+D) : B-A=C-D := by linarith

end SquarePeg
