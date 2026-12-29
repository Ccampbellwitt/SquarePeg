import SquarePeg.AcuteReturns

/-! # A sharp radial window at an acute support

The origin is the corner. A square in an angle of aperture β stays in a
fixed annulus about the radius of any of its vertices. The slope bounds
use only the smaller angle containing the curve in that annulus. -/

noncomputable section
namespace SquarePeg.Quadrant
open scoped ComplexConjugate

/-- The diagonal dot products agree. Each determinant measures the
difference of the squared radii on the other diagonal. -/
theorem square_diagonal_identities {A R C S : ℂ}
    (hc : C = R + Complex.I * (R - A)) (hs : S = A + Complex.I * (R - A)) :
    A.re*C.re + A.im*C.im = R.re*S.re + R.im*S.im ∧
    2 * (R.re*S.im - R.im*S.re) = ‖C‖^2 - ‖A‖^2 ∧
    2 * (A.re*C.im - A.im*C.re) = ‖R‖^2 - ‖S‖^2 ∧
    ‖A‖^2 + ‖C‖^2 = ‖R‖^2 + ‖S‖^2 := by
  subst C S
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem dot_bound (A C : ℂ) :
    A.re*C.re + A.im*C.im ≤ ‖A‖ * ‖C‖ := by
  simpa [Complex.mul_re, norm_mul] using Complex.re_le_norm (conj A * C)

private theorem radius_bound {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 ≤ y)
    (unit : x^2 + y^2 = 1) (h : x * (b^2 - a^2) ≤ 2*y*(a*b)) :
    x / (1+y) * b ≤ a := by
  have yp : 0 < 1+y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ yp]
  rcases eq_or_lt_of_le hb with h0|hp
  · rw [← h0, mul_zero]
    exact mul_nonneg ha yp.le
  apply le_of_mul_le_mul_right _ (show 0 < x*a+(1+y)*b by positivity)
  have he : (x*a+(1+y)*b) * (a*(1+y)-x*b) =
      (1+y) * (2*y*(a*b)-x*(b^2-a^2)) := by
    linear_combination -a*b * unit
  linarith only [he, mul_nonneg yp.le (sub_nonneg.mpr h)]

/-- The two radii lie in each other's annuli, in division-free form. -/
def RadiusWindow (c a b : ℝ) : Prop := c*b ≤ a ∧ c*a ≤ b

private theorem window_of_difference {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 ≤ y)
    (unit : x^2 + y^2 = 1) (h : x * |b^2 - a^2| ≤ 2*y*(a*b)) :
    RadiusWindow (x / (1+y)) a b := by
  constructor
  · exact radius_bound ha hb hx hy unit
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hx.le).trans h)
  apply radius_bound hb ha hx hy unit
  rw [mul_comm b a]
  rw [abs_sub_comm] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hx.le).trans h

private theorem adjacent_bound {a b r s c : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ab : c*b ≤ a) (sr : c*r ≤ s)
    (sum : a^2+b^2 = r^2+s^2) : c*r ≤ a := by
  rcases le_total r b with rb|br
  · exact (mul_le_mul_of_nonneg_left rb hc).trans ab
  apply sr.trans
  by_contra! bad
  have h₁ : 0 ≤ (r-b)*(r+b) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 < (s-a)*(s+a) := mul_pos (by linarith) (by linarith)
  linarith

private theorem adjacent_window {a b r s c : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ab : RadiusWindow c a b) (rs : RadiusWindow c r s)
    (sum : a^2+b^2 = r^2+s^2) : RadiusWindow c a r := by
  exact ⟨adjacent_bound hc ha hb hr ab.1 rs.2 sum,
    adjacent_bound hc hr hs ha rs.1 ab.2 sum.symm⟩

/-- For a square A,R,C,S in cyclic order in an acute angle based at
zero, the two angular inequalities on its diagonals alone suffice.
The factor is attained by a square with AC on the angle bisector. -/
theorem square_annular_window {A R C S : ℂ} {β : ℝ}
    (hc : C = R + Complex.I * (R - A)) (hs : S = A + Complex.I * (R - A))
    (cos : 0 < Real.cos β) (sin : 0 ≤ Real.sin β)
    (ac : Real.cos β * |A.re*C.im - A.im*C.re| ≤
      Real.sin β * (A.re*C.re + A.im*C.im))
    (rs : Real.cos β * |R.re*S.im - R.im*S.re| ≤
      Real.sin β * (R.re*S.re + R.im*S.im)) :
    let c := Real.cos β / (1 + Real.sin β)
    RadiusWindow c ‖A‖ ‖R‖ ∧ RadiusWindow c ‖A‖ ‖C‖ ∧ RadiusWindow c ‖A‖ ‖S‖ := by
  obtain ⟨dot,drs,dac,sum⟩ := square_diagonal_identities hc hs
  have unit : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := by
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have w₁ : RadiusWindow (Real.cos β / (1 + Real.sin β)) ‖A‖ ‖C‖ := by
    apply window_of_difference (norm_nonneg _) (norm_nonneg _) cos sin unit
    rw [← drs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← dot] at rs
    linarith only [rs, mul_le_mul_of_nonneg_left (dot_bound A C) sin]
  have w₂ : RadiusWindow (Real.cos β / (1 + Real.sin β)) ‖R‖ ‖S‖ := by
    apply window_of_difference (norm_nonneg _) (norm_nonneg _) cos sin unit
    rw [abs_sub_comm, ← dac, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [dot] at ac
    linarith only [ac, mul_le_mul_of_nonneg_left (dot_bound R S) sin]
  have cp : 0 ≤ Real.cos β / (1 + Real.sin β) := by positivity
  refine ⟨adjacent_window cp (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) w₁ w₂ sum,w₁,?_⟩
  exact adjacent_window cp (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) w₁ ⟨w₂.2,w₂.1⟩ (sum.trans (add_comm _ _))

/-- With B=(-z,g), U=(-u,d), it suffices that P lies on or below the
upper ray and Q lies strictly above the lower ray. -/
theorem annular_slope_bound {M k z g u d : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k) (k1 : k < 1) (zp : 0 < z)
    (low : d ≤ k*u) (upperP : g - (u-z) ≤ M * (z - (g-d))) (lowerQ : u-z < d) :
    g/z < M/(1+M) + k/(1-k) := by
  have first : (g-d)/z < M/(1+M) := by
    rw [div_lt_div_iff₀ zp (by positivity : 0 < 1+M)]
    linarith only [upperP, lowerQ]
  have second : d/z ≤ k/(1-k) := by
    rw [div_le_div_iff₀ zp (sub_pos.mpr k1)]
    linarith only [low, mul_le_mul_of_nonneg_left lowerQ.le hk]
  rw [sub_div] at first
  linarith only [first,second]

/-- An outgoing point on the upper ray forces the actual incoming
partner strictly above the threshold, even at equality on the upper ray. -/
theorem annular_slope_obstruction {M z g u d : ℝ}
    (hM : 0 ≤ M) (up : 0 < u) (steep : M*z ≤ g)
    (upperP : g - (u-z) ≤ M * (z - (g-d))) (lowerQ : u-z < d) :
    M^2 / (1+M+M^2) < d/u := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 1+M+M^2) up]
  linarith only [upperP, lowerQ, mul_le_mul_of_nonneg_left steep
    (show 0 ≤ 1+M by positivity), mul_le_mul_of_nonneg_left lowerQ.le (sq_nonneg M)]

private theorem gap_from_slope {M m k : ℝ}
    (hm : 0 ≤ m) (top : m ≤ M) (hk : 0 ≤ k)
    (slope : k < 1 → m < M/(1+M) + k/(1-k)) :
    (1+M) * (m-k) < M * (1+k*m) := by
  have hM := hm.trans top
  by_cases k1 : k < 1
  · have pos : 0 < 1+M-M*k := by
      linarith [mul_nonneg hM (sub_nonneg.mpr k1.le)]
    rcases le_or_gt ((1+M+M^2)*k) (M^2) with small|large
    · have low := slope k1
      have q : 0 < 1-k := sub_pos.mpr k1
      have r : 0 < 1+M := by positivity
      rw [div_add_div _ _ r.ne' q.ne', lt_div_iff₀ (mul_pos r q)] at low
      apply lt_of_mul_lt_mul_left _ (mul_pos r q).le
      linarith only [mul_lt_mul_of_pos_left low pos, mul_le_mul_of_nonneg_left small hk]
    linarith only [large,mul_le_mul_of_nonneg_left top pos.le]
  have k2 : 1 ≤ k := le_of_not_gt k1
  linarith only [top, k2, mul_nonneg hM hk,
    mul_nonneg (mul_nonneg hM hm) (sub_nonneg.mpr k2)]

/-- In tangent coordinates the angular difference from U to B is
strictly less than arctan (M/(1+M)), even off the extremal rays. -/
theorem annular_gap_bound {M z g u d : ℝ}
    (zp : 0 < z) (up : 0 < u) (hg : 0 ≤ g) (hd : 0 ≤ d) (top : g ≤ M*z)
    (upperP : g - (u-z) ≤ M * (z - (g-d))) (lowerQ : u-z < d) :
    (g/z - d/u) / (1 + (d/u)*(g/z)) < M/(1+M) := by
  have hm := div_nonneg hg zp.le
  have hk := div_nonneg hd up.le
  have ht := (div_le_iff₀ zp).mpr top
  have hM := hm.trans ht
  rw [div_lt_div_iff₀ (by positivity : 0 < 1+(d/u)*(g/z))
    (by positivity : 0 < 1+M), mul_comm (g/z - d/u)]
  apply gap_from_slope hm ht hk
  intro k1
  exact annular_slope_bound hM hk k1 zp (by rw [div_mul_cancel₀ _ up.ne']) upperP lowerQ

end SquarePeg.Quadrant
