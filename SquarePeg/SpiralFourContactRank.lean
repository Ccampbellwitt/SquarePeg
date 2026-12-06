import SquarePeg.PocketEndpointCharge

namespace SquarePeg

/-! Algebraic certificates for four-contact rank and spiral transfer.
Differentiation of homogeneous functions, inverse function theorem,
Poincare-Miranda and the asymptotic extraction are paper-level. -/

theorem spiralRank_adjacent_det (k : ℝ) :
    (-2+k)*(-2+k)-(2+k)*(-2-k)=8+2*k^2 := by ring

theorem spiralRank_adjacent_pos (k : ℝ) :
    0 < (-2+k)*(-2+k)-(2+k)*(-2-k) := by
  rw [spiralRank_adjacent_det]
  nlinarith [sq_nonneg k]

theorem spiralRank_contact_columns (a b c : ℝ) :
    2*b-2*a=2*(b-a) ∧
    2*c-2*a=2*(c-a) := by constructor <;> ring

theorem spiralRank_hessian_factors (h k kp : ℝ) :
    (2*h)*(2*h+h*(kp+k^2))-(h*k)^2 =
      h^2*(4+2*kp+k^2) ∧
    (2*h)*(h*(kp+k^2))-2*(h*k)^2=2*h^2*kp := by
  constructor <;> ring

theorem spiralRank_hessian_positive (h k kp : ℝ)
    (hh : 0 < h) (hp : 0 < kp) :
    0 < ((2*h)*(2*h+h*(kp+k^2))-(h*k)^2) ∧
    0 < ((2*h)*(h*(kp+k^2))-2*(h*k)^2) := by
  rw [(spiralRank_hessian_factors h k kp).1,
      (spiralRank_hessian_factors h k kp).2]
  have hs : 0 < h^2 := by positivity
  have ht : 0 < 4+2*kp+k^2 := by nlinarith [sq_nonneg k]
  exact ⟨mul_pos hs ht, mul_pos (by positivity) hp⟩

theorem spiralRank_small_square_det (A B C l : ℝ) :
    0*((B*l)*(C-A)*l-(-A)*l*(2*B*l)) -
      A*((A*C-B^2)*l*((C-A)*l)-0*(-A*l)) +
      B*((A*C-B^2)*l*(2*B*l)-0*(B*l)) =
      -l^2*(A*C-B^2)*(A*(C-A)-2*B^2) := by ring

theorem spiralRank_leading_nonzero (A B C : ℝ)
    (h1 : 0 < A*C-B^2) (h2 : 0 < A*(C-A)-2*B^2) :
    -(A*C-B^2)*(A*(C-A)-2*B^2) < 0 := by
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos h1) h2

theorem spiralRank_square_balance (x y u v : ℝ) :
    x^2+y^2+(x+u-v)^2+(y+v+u)^2 =
    (x+u)^2+(y+v)^2+(x-v)^2+(y+u)^2 := by ring

theorem spiralRank_box_faces (l e x : ℝ) (he : 0 < e)
    (h : |x-l| < e) : l-e-x < 0 ∧ 0 < l+e-x := by
  have hh := abs_lt.mp h
  constructor <;> linarith [hh.1,hh.2]

theorem spiralRank_drift_signs (P C : ℝ)
    (hP : 0 < P) (hC : 0 < C) :
    0 < C-P*(C/(2*P)) ∧ C-P*(2*C/P) < 0 := by
  have hp : P ≠ 0 := ne_of_gt hP
  have h1 : P*(C/(2*P))=C/2 := by field_simp [hp] <;> ring
  have h2 : P*(2*C/P)=2*C := by field_simp [hp] <;> ring
  rw [h1,h2]
  constructor <;> linarith

end SquarePeg
