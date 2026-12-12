import SquarePeg.WindingSweep

namespace SquarePeg

/-- Signed phase numerator for either direction of the radial changes. -/
theorem return_numerator (r X Y σ : ℝ) :
    (2*r*X+σ*(X^2+Y^2))^2 - (2*r*Y+σ*(X^2+Y^2))^2 =
      4*r*(X-Y)*(r*(X+Y)+σ*(X^2+Y^2)) := by ring

/-- Bounds for |a-b| h/D and (a+b)/h in the two boxes. -/
theorem return_boxes (r x y : ℝ) (hr : 0.99 ≤ r) (hr' : r ≤ 1.01)
    (hx : 62 ≤ x) (hx' : x ≤ 66)
    (hy : 0.469998 ≤ y) (hy' : y ≤ 0.470002) :
    7 < x*y/(4*r) ∧ x*y/(4*r) < 8 := by
  have hp : 0 < 4*r := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> nlinarith

theorem return_sign (D p q e f : ℝ) (hd : 0 < D)
    (hp : 6*D < p) (hq : q < 9*D) (he : -4*D ≤ e) (hf : f ≤ 3*D) :
    0 < p+e ∧ q-16*D+f < 0 := by constructor <;> linarith

/-- Scalar recovery of all four sampled levels from their mean,
two opposite differences and alternating component. -/
theorem rank_recovery (a b c d : ℝ) (hm : a+b+c+d = 0)
    (ha : a-c = 0) (hb : b-d = 0) (hh : a-b+c-d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Laplace expansion along the constant third column of the
centered Jacobian. The three entries in each remaining row are x,y,t. -/
private def rankMinor (x y t u v w p q r : ℝ) : ℝ :=
  x*(v*r-w*q)-y*(u*r-w*p)+t*(u*q-v*p)

theorem rank_sine_det (a c d : ℝ) :
    let X := fun u v : ℝ => 2*u+a*u*v
    let Y := fun u : ℝ => fun v : ℝ => 2*v-a*u^2
    let T := fun u : ℝ => -a*u
    let M := fun u v p q x y : ℝ =>
      rankMinor (X u v) (Y u v) (T u) (X p q) (Y p q) (T p) (X x y) (Y x y) (T x)
    2*(M (-d) c (-c) (-d) d (-c) - M c d (-c) (-d) d (-c) +
       M c d (-d) c d (-c) - M c d (-d) c (-c) (-d)) =
       -32*a^2*c*d*(c^2+d^2) := by
  simp only [rankMinor]
  ring

/-- Imaginary part of the mixed-derivative identity, with F = a+i b,
F' = c+i d and imaginary part e of F''. -/
theorem rank_mixed (a b c d e L : ℝ) :
    L*(d+b*L)+e+d*L+b*(c+a*L-L^2)-(a-2*L)*(d+b*L) =
      e+b*c-a*d+4*d*L+2*b*L^2 := by ring

theorem rank_two_roots (b d f x y z : ℝ) (hb : b ≠ 0)
    (hx : f+4*d*x+2*b*x^2 = 0) (hy : f+4*d*y+2*b*y^2 = 0)
    (hz : f+4*d*z+2*b*z^2 = 0) (hne : x ≠ y) :
    z = x ∨ z = y := by
  have h : 2*b*(x-y)*(z-x)*(z-y) = 0 := by
    calc
      _ = (x-y)*(f+4*d*z+2*b*z^2) + (y-z)*(f+4*d*x+2*b*x^2) +
        (z-x)*(f+4*d*y+2*b*y^2) := by ring
      _ = 0 := by rw [hz, hx, hy]; ring
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) hb)
        (sub_ne_zero.mpr hne)) h)
    · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end SquarePeg
