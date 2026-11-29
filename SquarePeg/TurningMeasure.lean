import Mathlib
namespace SquarePeg

theorem turning_budget_positive (p n k a : ℝ)
    (h₁ : p+n=k) (h₂ : p-n=2*a) :
    p=(k+2*a)/2 := by linarith

theorem turning_budget_negative (p n k a : ℝ)
    (h₁ : p+n=k) (h₂ : p-n=2*a) :
    n=(k-2*a)/2 := by linarith

theorem turning_negative_threshold (p n k a : ℝ)
    (h₁ : p+n=k) (h₂ : p-n=2*a) (h₃ : k<4*a) :
    n<a := by linarith

theorem turning_saturation (m a : ℝ)
    (hl : -a ≤ m) (hu : m ≤ a) (h : a ≤ |m|) :
    m=a ∨ m = -a := by
  rcases le_total 0 m with hp | hn
  · rw [abs_of_nonneg hp] at h
    left
    linarith
  · rw [abs_of_nonpos hn] at h
    right
    linarith

theorem turning_poisson_numerator (t c : ℝ) :
    2*(t^2-t*c) = (1-2*t*c+t^2)-(1-t^2) := by ring

theorem turning_poisson_denominator (t c : ℝ) :
    1-2*t*c+t^2=(1-t)^2+2*t*(1-c) := by ring

theorem turning_excess (p n a e : ℝ)
    (h₁ : p+n=a+e) (h₂ : p-n=a) :
    n=e/2 := by linarith

theorem turning_two_small (x y z a : ℝ)
    (hz : 0 ≤ z) (hs : x+y+z < 3*a/2) :
    x ≤ 3*a/4 ∨ y ≤ 3*a/4 := by
  by_contra! h
  linarith [h.1, h.2]

theorem turning_projection_obstruction (x : ℝ) :
    ¬ (0 < x ∧ 0 < -x) := by
  intro h
  linarith [h.1,h.2]

end SquarePeg
