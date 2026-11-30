import Mathlib

namespace SquarePeg

/-! Scalar checks for the stitched affine turnaround barrier.
The continuous geometric construction is documented separately. -/

theorem turnaround_radius_balance (p d e : ℝ) :
    p + (p + 2*d) = (p+d+e) + (p+d-e) := by
  ring

theorem turnaround_large_root_equation (p d e : ℝ)
    (hd : 0 ≤ p*(p+2*d)-e^2) :
    let h := p+d+Real.sqrt (p*(p+2*d)-e^2)
    2*h^2-4*(p+d)*h+2*(d^2+e^2)=0 := by
  dsimp
  have hs := Real.sq_sqrt hd
  nlinarith only [hs]

theorem turnaround_inward_reference_margins (p : ℝ)
    (hp : 5/4 ≤ p) (hq : p ≤ 4) :
    1 < p-1/16 ∧ p-1/16 < 4 ∧
    1 < p-1/8 ∧ p-1/8 < 4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem turnaround_outward_reference_margins (p : ℝ)
    (hp : 0 < p) (hq : p ≤ 3/2) :
    1 < p+1 ∧ p+1 < 4 ∧ 1 < p+2 ∧ p+2 < 4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem turnaround_inward_discriminant (p : ℝ) (hp : 5/4 ≤ p) :
    0 < p*(p-1/8) := by
  apply mul_pos <;> linarith

theorem turnaround_outward_discriminant (p : ℝ) (hp : 0 < p) :
    0 < p*(p+2) := by
  apply mul_pos <;> linarith

theorem turnaround_large_root_size (p d e : ℝ) (hp : 1 < p+d) :
    1 < p+d+Real.sqrt (p*(p+2*d)-e^2) := by
  linarith [Real.sqrt_nonneg (p*(p+2*d)-e^2)]

theorem turnaround_ratio_first_cross (p q : ℝ) (hpq : p < q) :
    (q+1)*(p-1/16) < (p+1)*(q-1/16) := by
  nlinarith only [hpq]

theorem turnaround_ratio_second_cross (p q : ℝ) (hpq : p < q) :
    (q+2)*(p-1/8) < (p+2)*(q-1/8) := by
  nlinarith only [hpq]

theorem turnaround_relative_linear_inverse (d e : ℝ) :
    -((-d+e)+(-d-e))/2=d ∧ ((-d+e)-(-d-e))/2=e := by
  constructor <;> ring

theorem turnaround_phase_defect (p q s r a b c d k : ℝ)
    (hb : p+r=q+s) :
    (a+k*p)+(d+k*r)-(b+k*q)-(c+k*s)=a+d-b-c := by
  calc
    (a+k*p)+(d+k*r)-(b+k*q)-(c+k*s)
        = a+d-b-c+k*(p+r-(q+s)) := by ring
    _ = a+d-b-c := by rw [hb]; ring

theorem turnaround_phase_membership (P Q S W L A B : ℝ)
    (hL : P+W-Q-S=L) (hA : Q-W=A) (hB : S-W=B) :
    W=P-A-B-L := by
  linarith

theorem turnaround_endpoint_phase (a b r ell : ℝ) :
    (b+r-ell)-(a+r-ell)=b-a := by
  ring

end SquarePeg
