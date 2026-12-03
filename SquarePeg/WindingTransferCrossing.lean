import SquarePeg.QuotientMonodromy

namespace SquarePeg

/-! Algebraic support for radial-area winding transfer and four-arc crossings.
The conformal analysis, maximum principle application, integration and
Poincare–Miranda existence theorem are supplied at paper level. -/

/-- Four real midpoint/rotated-diagonal equations are equivalent to
the four face-adapted equations in the crossing argument. -/
theorem winding_square_equations (R x1 x2 x3 a b c u d : ℝ) :
    ((R+x1)+(-R-x3)=(-b)+u ∧
     a-c=(R+x2)+(-R-d) ∧
     (-b)-u=-(a+c) ∧
     (R+x2)-(-R-d)=(R+x1)-(-R-x3)) ↔
    (a+x1-x2-u=0 ∧ b+x1-x3-u=0 ∧
     c-x3+x2-u=0 ∧ d+x2-x1-x3=0) := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Tangential residuals are strictly negative on the lower face. -/
theorem winding_tangent_lower (v x y u h eps : ℝ)
    (hv : v ≤ -h) (hx : |x| ≤ eps) (hy : |y| ≤ eps)
    (hu : |u| < h-2*eps) : v+x-y-u < 0 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hu' := abs_lt.mp hu
  linarith [hx'.2,hy'.1,hu'.1]

/-- Tangential residuals are strictly positive on the upper face. -/
theorem winding_tangent_upper (v x y u h eps : ℝ)
    (hv : h ≤ v) (hx : |x| ≤ eps) (hy : |y| ≤ eps)
    (hu : |u| < h-2*eps) : 0 < v+x-y-u := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hu' := abs_lt.mp hu
  linarith [hx'.1,hy'.2,hu'.2]

theorem winding_radial_lower (d x1 x2 x3 eps : ℝ)
    (hd : d < -3*eps)
    (h1 : |x1| ≤ eps) (h2 : |x2| ≤ eps) (h3 : |x3| ≤ eps) :
    d+x2-x1-x3 < 0 := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  linarith [h1'.1,h2'.2,h3'.1]

theorem winding_radial_upper (d x1 x2 x3 eps : ℝ)
    (hd : 3*eps < d)
    (h1 : |x1| ≤ eps) (h2 : |x2| ≤ eps) (h3 : |x3| ≤ eps) :
    0 < d+x2-x1-x3 := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  linarith [h1'.2,h2'.1,h3'.2]

/-- A zero of the square equations cannot be a collapsed diagonal. -/
theorem winding_diagonal_nonzero (R eps x1 x3 : ℝ)
    (hR : eps < R) (h1 : |x1| ≤ eps) (h3 : |x3| ≤ eps) :
    0 < (R+x1)-(-R-x3) := by
  have h1' := abs_le.mp h1
  have h3' := abs_le.mp h3
  linarith [h1'.1,h3'.1]

/-- At a solution the midpoint and quarter-turn relations imply equal
squared diagonal lengths and perpendicularity. -/
theorem winding_rotated_diagonal (x y u v : ℝ)
    (hu : u = -y) (hv : v = x) :
    u^2+v^2=x^2+y^2 ∧ x*u+y*v=0 := by
  subst u
  subst v
  constructor <;> ring

theorem winding_annulus_error (R w r c : ℝ)
    (hR : 0 ≤ R) (hw : 0 ≤ w) (hr : |r-R| ≤ w) (hc : |c| ≤ 1) :
    |r*c-R| ≤ w+R*(1-c) := by
  have he : r*c-R=(r-R)*c-R*(1-c) := by ring
  rw [he]
  calc
    |(r-R)*c-R*(1-c)| ≤ |(r-R)*c|+|R*(1-c)| := abs_sub _ _
    _ ≤ w+R*(1-c) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hR (sub_nonneg.mpr (abs_le.mp hc).2))]
      have hh := mul_le_mul hr hc (abs_nonneg c) hw
      linarith

theorem winding_annulus_tangent (R w r s S : ℝ)
    (hw : w ≤ R) (hr : R-w ≤ r)
    (hs : 0 ≤ S) (hS : S ≤ s) :
    (R-w)*S ≤ r*s := by
  exact mul_le_mul hr hS hs (by linarith)

theorem winding_defect_length (eps delta L : ℝ)
    (hd : 0 < delta) (h : eps ≤ delta*L/2) :
    2*eps/delta ≤ L := by
  apply (div_le_iff₀ hd).2
  linarith

theorem winding_competing_length (eps delta C L B : ℝ)
    (hd : 0 < delta) (hC : 0 < C)
    (h : 2*eps ≤ delta*L) (hGH : L ≤ C*B) :
    2*eps/(delta*C) ≤ B := by
  apply (div_le_iff₀ (mul_pos hd hC)).2
  calc
    2*eps ≤ delta*L := h
    _ ≤ delta*(C*B) := mul_le_mul_of_nonneg_left hGH hd.le
    _ = B*(delta*C) := by ring

theorem winding_intersection_count (eps delta C m : ℝ)
    (hd : 0 < delta)
    (h : eps ≤ (1+2*C+Real.pi*(m-1))*delta^2) :
    1+eps/(Real.pi*delta^2)-(1+2*C)/Real.pi ≤ m := by
  have hds : 0 < delta^2 := pow_pos hd 2
  have hp := Real.pi_pos
  have h' : eps/(Real.pi*delta^2) ≤ (1+2*C+Real.pi*(m-1))/Real.pi := by
    apply (div_le_iff₀ (mul_pos hp hds)).2
    calc
      eps ≤ (1+2*C+Real.pi*(m-1))*delta^2 := h
      _ = ((1+2*C+Real.pi*(m-1))/Real.pi)*(Real.pi*delta^2) := by
        field_simp [ne_of_gt hp] <;> ring
  have he : (1+2*C+Real.pi*(m-1))/Real.pi=(1+2*C)/Real.pi+(m-1) := by
    field_simp [ne_of_gt hp] <;> ring
  rw [he] at h'
  linarith

/-- Boundary argument oscillation loses at most two full turns in the
logarithmic transfer (one for the radial/chord correction and one
for the removed zero). -/
theorem winding_argument_transfer (w H W : ℝ)
    (h1 : 2*Real.pi*w ≤ H+2*Real.pi)
    (h2 : H ≤ W+2*Real.pi) :
    2*Real.pi*w-4*Real.pi ≤ W := by linarith

theorem winding_integral_transfer (eps delta J I : ℝ)
    (harea : eps-delta^2/2 ≤ J)
    (hwind : 2*Real.pi*J-4*Real.pi^2*delta^2 ≤ I) :
    2*Real.pi*eps-(Real.pi+4*Real.pi^2)*delta^2 ≤ I := by
  have h := mul_le_mul_of_nonneg_left harea (show 0 ≤ 2*Real.pi by positivity)
  nlinarith only [h,hwind]

theorem winding_pointwise_transfer (eps delta w W : ℝ)
    (hd : 0 < delta)
    (h1 : eps/(Real.pi*delta^2)-1/(2*Real.pi) ≤ w)
    (h2 : 2*Real.pi*w-4*Real.pi ≤ W) :
    2*eps/delta^2-1-4*Real.pi ≤ W := by
  have hp := Real.pi_pos
  have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*Real.pi by positivity)
  have he : 2*Real.pi*(eps/(Real.pi*delta^2)-1/(2*Real.pi)) =
      2*eps/delta^2-1 := by
    field_simp [ne_of_gt hp, ne_of_gt hd] <;> ring
  rw [he] at h
  linarith

theorem winding_dyadic_cauchy_budget (B E C J : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : J^2 ≤ B*(C*E)) :
    |J| ≤ Real.sqrt (B*C*E) := by
  have hn : 0 ≤ B*C*E := by positivity
  have hs := Real.sq_sqrt hn
  have hj : |J|^2 = J^2 := sq_abs J
  by_contra! hc
  have hprod : 0 < (|J| - Real.sqrt (B*C*E)) *
      (|J| + Real.sqrt (B*C*E)) :=
    mul_pos (sub_pos.mpr hc)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (Real.sqrt_nonneg (B*C*E)) hc)
        (Real.sqrt_nonneg (B*C*E)))
  nlinarith only [h,hs,hj,hprod]

theorem winding_concentration_excludes_small_integral (eps delta I : ℝ)
    (he : 0 < eps)
    (h : 2*Real.pi*eps-(Real.pi+4*Real.pi^2)*delta^2 ≤ I)
    (hs : (Real.pi+4*Real.pi^2)*delta^2 ≤ Real.pi*eps) :
    Real.pi*eps ≤ I := by linarith

/-- The centered area of a chord equals the area expression using
the displacement instead of its endpoint. -/
theorem winding_chord_displacement (x y u v : ℝ) :
    x*v-y*u=x*(v-y)-y*(u-x) := by ring

end SquarePeg
