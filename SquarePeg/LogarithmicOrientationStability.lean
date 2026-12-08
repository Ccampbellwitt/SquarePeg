import SquarePeg.RadialProfileCompatibility

namespace SquarePeg

/-- At least one orientation retains the geometric endpoint variation. -/
theorem logOrientation_span (c d : ℝ) :
    |d| ≤ max |c+d| |c-d| := by
  have h1 : c+d ≤ max |c+d| |c-d| :=
    (le_abs_self (c+d)).trans (le_max_left _ _)
  have h2 : -(c+d) ≤ max |c+d| |c-d| :=
    (neg_le_abs (c+d)).trans (le_max_left _ _)
  have h3 : c-d ≤ max |c+d| |c-d| :=
    (le_abs_self (c-d)).trans (le_max_right _ _)
  have h4 : -(c-d) ≤ max |c+d| |c-d| :=
    (neg_le_abs (c-d)).trans (le_max_right _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem logOrientation_weighted_correction (q0 q1 q2 q3 u v : ℝ)
    (h : q0+q2=q1+q3) :
    q2*(-v-v)-q1*(-u-v)-q3*(u-v) =
      (q0-q2)*v+(q1-q3)*u := by
  linear_combination -v*h

theorem logOrientation_center_product (q0 q1 q2 q3 : ℝ) :
    (q0-q2)*((q1-q3)/4)+(q1-q3)*((q0-q2)/4) =
      (q0-q2)*(q1-q3)/2 := by ring

theorem logOrientation_radial_increment (a b c da db dc : ℝ) :
    (a+da)+(b+db)-(c+dc)-(a+b-c) = da+db-dc := by ring

/-- Endpoint signs survive a uniform error smaller than the margin. -/
theorem logOrientation_face_margin (f g e m : ℝ)
    (hf : f ≤ -m) (hg : m ≤ g) (he : |e| ≤ m/2) (hm : 0 < m) :
    f+e < 0 ∧ 0 < g+e := by
  have hh := abs_le.mp he
  constructor <;> linarith

/-- Scalar secant squeeze, used after the BV slope estimate. -/
theorem logOrientation_secant_squeeze (x lo hi e : ℝ)
    (hl : 1-e ≤ lo) (hh : hi ≤ 1+e) (hx : lo ≤ x ∧ x ≤ hi) :
    |x-1| ≤ e := by
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SquarePeg
