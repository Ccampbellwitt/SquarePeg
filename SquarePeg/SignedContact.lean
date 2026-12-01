import Mathlib

namespace SquarePeg

theorem signed_contact_cross (w v m s t : ℝ)
    (h : w - v = m * (t * v - s * w)) :
    w * (1 + m * s) = v * (1 + m * t) := by
  linarith [h]

theorem signed_contact_quadratic (s t : ℝ) :
    (1+s^2)*(1+t^2) = (1+s*t)^2+(s-t)^2 := by
  ring

theorem signed_contact_width (H K L M d : ℝ)
    (h : K*M-H*L=d*L) :
    K*M=(H+d)*L := by
  linarith [h]

theorem signed_contact_coupling (k j d m s t : ℝ)
    (h : (k+d)*(1+m*t) ≤ j*(1+m*s)) :
    d*(1+m*t) ≤ (j-k)*(1+m*t)+j*m*(s-t) := by
  nlinarith [h]

theorem signed_contact_normalization (H L r s : ℝ)
    (h : H=L+r*s*L) : H=(1+r*s)*L := by
  linarith [h]

theorem signed_contact_boundary (a b c d : ℝ) :
    (b-a)+(d-c)=(d-a)+(b-c) := by
  ring

theorem signed_contact_displacement (D e q f L : ℝ)
    (he : 0 ≤ e) (hD : D ≤ 2*e*|q|)
    (hq : |q| ≤ f*L) : D ≤ 2*e*f*L := by
  calc
    D ≤ 2*e*|q| := hD
    _ ≤ 2*e*(f*L) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2*e*f*L := by ring

theorem signed_contact_mixed_numerator (m r s t : ℝ) :
    (1+m*s)*(1+r*t)-(1+m*t)*(1+r*s)=(m-r)*(s-t) := by
  ring

end SquarePeg


namespace SquarePeg

/-- The affine shift and narrow scale can be built directly into
the four squared radii of an actual square. -/
theorem adaptive_spiral_square_radii (x y q e l t u v : ℝ)
    (hm : x^2+y^2+q^2=e+l*t)
    (hu : 2*x*q=l*u) (hv : 2*y*q=l*v) :
    (x+q)^2+y^2=e+l*(t+u) ∧
    x^2+(y+q)^2=e+l*(t+v) ∧
    (x-q)^2+y^2=e+l*(t-u) ∧
    x^2+(y-q)^2=e+l*(t-v) := by
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hm,hu,hv]

/-- The exponential tangent has a nonzero differential rank
coefficient at every point. Its derivatives are supplied explicitly. -/
theorem exponential_spiral_rank (t : ℝ) :
    (-Real.exp (-t))*(-Real.exp (-t))-2*(Real.exp (-t))^2 < 0 := by
  have h := sq_pos_of_pos (Real.exp_pos (-t))
  nlinarith only [h]

/-- A narrow relative radial window bounds the physical square
circumradius whenever the large-root square model is used. -/
theorem adaptive_spiral_radius_bounds (e m q2 root : ℝ)
    (he : 0 < e) (hm1 : e/2 ≤ m) (hm2 : m ≤ 2*e)
    (hr1 : 0 ≤ root) (hr2 : root ≤ m)
    (hq : q2=(m+root)/2) :
    e/4 ≤ q2 ∧ q2 ≤ 2*e := by
  constructor <;> linarith only [hm1,hm2,hr1,hr2,hq]

/-- Quantitative reciprocal control used in the self-neglecting
scale argument. -/
theorem adaptive_scale_reciprocal_error (v d : ℝ)
    (hd : 0 ≤ d) (hd2 : d ≤ 1/2) (hv : |v-1| ≤ d) :
    |1/v-1| ≤ 2*d := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have hp : 0 < v := by linarith
  have h1 : 1/2 ≤ v := by linarith
  have hh := mul_nonneg hd (show 0 ≤ 2*v-1 by linarith)
  apply abs_le.mpr
  constructor
  · have h : -2*d*v ≤ 1-v := by nlinarith only [hu,hh]
    have h' := (le_div_iff₀ hp).2 h
    rw [sub_div,div_self (ne_of_gt hp)] at h'
    linarith only [h']
  · have h : 1-v ≤ 2*d*v := by nlinarith only [hl,hh]
    have h' := (div_le_iff₀ hp).2 h
    rw [sub_div,div_self (ne_of_gt hp)] at h'
    linarith only [h']

end SquarePeg


namespace SquarePeg

/-- Full rank for the centered square of a centrally symmetric
phase profile, conditional on the two scalar rank factors. -/
theorem symmetric_phase_rank_kernel (p b c q x y t : ℝ)
    (hp : 0 < p) (hbc : b ≠ c) (hdet : 4*p^2+b*c ≠ 0)
    (h0 : -2*p*q-2*p*x+b*y+b*t=0)
    (h1 : -2*p*q-c*x-2*p*y+c*t=0)
    (h2 : -2*p*q+2*p*x-b*y+b*t=0)
    (h3 : -2*p*q+c*x+2*p*y+c*t=0) :
    q=0 ∧ x=0 ∧ y=0 ∧ t=0 := by
  have htprod : (b-c)*t=0 := by linarith only [h0,h1,h2,h3]
  have ht : t=0 := (mul_eq_zero.mp htprod).resolve_left (sub_ne_zero.mpr hbc)
  have hqprod : p*q=0 := by
    rw [ht] at h0 h2
    linarith only [h0,h2]
  have hq : q=0 := (mul_eq_zero.mp hqprod).resolve_left (ne_of_gt hp)
  have hx : -2*p*x+b*y=0 := by linarith only [h0,h2]
  have hy : -c*x-2*p*y=0 := by linarith only [h1,h3]
  have hxp : (4*p^2+b*c)*x=0 := by
    calc
      (4*p^2+b*c)*x = (-2*p)*(-2*p*x+b*y)-b*(-c*x-2*p*y) := by ring
      _ = 0 := by rw [hx,hy]; ring
  have hx0 : x=0 := (mul_eq_zero.mp hxp).resolve_left hdet
  have hyp : p*y=0 := by rw [hx0] at hy; linarith only [hy]
  have hy0 : y=0 := (mul_eq_zero.mp hyp).resolve_left (ne_of_gt hp)
  exact ⟨hq,hx0,hy0,ht⟩

/-- Interpolated turn values stay between the two adjacent
integer-level values, independently of the spacing of the radii. -/
theorem nested_turn_interp_bounds (l h u : ℝ)
    (hl : l ≤ h) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    l ≤ (1-u)*l+u*h ∧ (1-u)*l+u*h ≤ h := by
  have h1 := mul_nonneg hu0 (sub_nonneg.mpr hl)
  have h2 := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hl)
  constructor <;> nlinarith only [h1,h2]

end SquarePeg


namespace SquarePeg

/-- Alternating quarter-turn samples change sign under cyclic shift. -/
theorem continuous_phase_alternating_shift (a b c d : ℝ) :
    (b-c+d-a)/4 = -(a-b+c-d)/4 := by ring

/-- Alternating sample errors are bounded by the largest individual error. -/
theorem continuous_phase_alternating_error (a b c d E : ℝ)
    (ha : |a| ≤ E) (hb : |b| ≤ E)
    (hc : |c| ≤ E) (hd : |d| ≤ E) :
    |(a-b+c-d)/4| ≤ E := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The linear radial margin dominates the total phase oscillation
when the box width is chosen proportional to that oscillation. -/
theorem continuous_phase_radial_margin (k O eps h : ℝ)
    (hk : 0<k) (hO : 0<O) (he : 0<eps)
    (hh : k*h=eps*O) (hsmall : 2*h^2<1) :
    eps*O/2 < k*h/(1+2*h^2) := by
  have hp : 0<eps*O := mul_pos he hO
  have hm := mul_pos hp (show 0<1-2*h^2 by linarith)
  apply (lt_div_iff₀ (show 0<1+2*h^2 by positivity)).2
  nlinarith only [hh,hm]

/-- The orientation face signs persist under an error strictly
smaller than the nonzero alternating component. -/
theorem continuous_phase_orientation_margin (a e f : ℝ)
    (ha : 0<a) (he : |e|<a) (hf : |f|<a) :
    0<a+e ∧ -a+f<0 := by
  obtain ⟨hel,heu⟩ := abs_lt.mp he
  obtain ⟨hfl,hfu⟩ := abs_lt.mp hf
  constructor <;> linarith

end SquarePeg


namespace SquarePeg

/-- Connector endpoint lattice indices differ by an odd integer,
regardless of the angular winding of the connecting path. -/
theorem curved_connector_odd_index (m n : ℤ) :
    2*m ≠ 2*n-1 := by omega

/-- Subtracting the initial angle controls the lifted angular drift
using only the radius collar and one lattice cell. -/
theorem curved_connector_angle_drift (s s0 F F0 z delta mesh : ℝ)
    (hs : |s-1| ≤ delta) (hs0 : |s0-1| ≤ delta)
    (hF : |F-F0| ≤ mesh)
    (h : z=(F-F0)-(s-s0)) :
    |z| ≤ mesh+2*delta := by
  rw [h,abs_sub_comm (F-F0) (s-s0)]
  calc
    |(s-s0)-(F-F0)| ≤ |s-s0|+|F-F0| := abs_sub _ _
    _ ≤ 2*delta+mesh := by
      have hss : |s-s0| ≤ |s-1|+|s0-1| := by
        have he : s-s0=(s-1)-(s0-1) := by ring
        rw [he]
        exact abs_sub _ _
      linarith
    _ = mesh+2*delta := by ring

/-- An angular defect strictly inside one lattice step makes the
residual have opposite signs at the two endpoints of a cell. -/
theorem curved_connector_crossing_faces (L mesh tau B0 B1 : ℝ)
    (ht : 0<tau) (hm : mesh=Real.pi*tau)
    (hb0 : B0<Real.pi) (hb1 : 0<B1) :
    L+tau*B0-(L+mesh)<0 ∧
    0<L+mesh+tau*B1-(L+mesh) := by
  have h0 := mul_lt_mul_of_pos_left hb0 ht
  have h1 := mul_pos ht hb1
  constructor <;> nlinarith only [hm,h0,h1]

end SquarePeg


namespace SquarePeg

/-- Polar Cauchy--Riemann equations relate the angular
derivative of squared distance to the radial signed action. -/
theorem paired_winding_polar_action
    (a b ax bx at' bt' x : ℝ)
    (ha : at' = -x*bx) (hb : bt' = x*ax) :
    2*a*at'+2*b*bt' = -4*x*((a*bx-b*ax)/2) := by
  rw [ha,hb]
  ring

/-- A radial action survives transfer to a boundary flank
when the area and endpoint corrections are small. -/
theorem paired_winding_transfer (A W c e : ℝ)
    (hA : c ≤ A) (he : |A-W| ≤ e) (hsmall : e ≤ c/2) :
    c/2 ≤ W := by
  linarith only [hA,(abs_le.mp he).2,hsmall]

/-- Pointwise common positive winding is bounded below by
one positive part minus the discrepancy of the winding values. -/
theorem paired_winding_common_positive (a b : ℝ) :
    max a 0 - |a-b| ≤ min (max a 0) (max b 0) := by
  apply le_min
  · have h := abs_nonneg (a-b)
    linarith only [h]
  · by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]
      have h := (le_abs_self (a-b))
      have hb := le_max_left b (0:ℝ)
      linarith only [h,hb]
    · rw [max_eq_right (le_of_not_ge ha)]
      have h := abs_nonneg (a-b)
      have hb := le_max_right b (0:ℝ)
      linarith only [h,hb]

/-- Nonzero common winding mass supported in a shrinking
disk requires a large common winding multiplicity. -/
theorem paired_winding_multiplicity (c rho N : ℝ)
    (hr : 0 < rho) (h : c ≤ Real.pi*rho^2*N) :
    c/(Real.pi*rho^2) ≤ N := by
  apply (div_le_iff₀ (show 0 < Real.pi*rho^2 by positivity)).2
  simpa [mul_comm] using h

end SquarePeg


namespace SquarePeg

/-- For the three nonanchor square contacts, the chosen
linear transform cancels the two free center coordinates. -/
theorem anchored_connector_contact_transform
    (f₁ f₂ f₃ : ℝ)
    (h₁ : -(f₁+f₃)/2=0)
    (h₂ : (f₁-f₃)/2=0)
    (h₃ : f₁+f₃-f₂=0) :
    f₁=0 ∧ f₂=0 ∧ f₃=0 := by
  exact ⟨by linarith only [h₁,h₂,h₃],
    by linarith only [h₁,h₂,h₃],
    by linarith only [h₁,h₂,h₃]⟩

/-- Uniform errors in the three radial contacts give the
two center face estimates and the radial-anchor estimate. -/
theorem anchored_connector_error_budget
    (f₁ f₂ f₃ a u y E : ℝ)
    (h₁ : |f₁-(-u+y)| ≤ E)
    (h₂ : |f₂-(-a-2*u)| ≤ E)
    (h₃ : |f₃-(-u-y)| ≤ E) :
    |-(f₁+f₃)/2-u| ≤ E ∧
    |(f₁-f₃)/2-y| ≤ E ∧
    |(f₁+f₃-f₂)-a| ≤ 3*E := by
  obtain ⟨l₁,r₁⟩ := abs_le.mp h₁
  obtain ⟨l₂,r₂⟩ := abs_le.mp h₂
  obtain ⟨l₃,r₃⟩ := abs_le.mp h₃
  exact ⟨abs_le.mpr ⟨by linarith only [r₁,r₃],by linarith only [l₁,l₃]⟩,
    abs_le.mpr ⟨by linarith only [l₁,r₃],by linarith only [r₁,l₃]⟩,
    abs_le.mpr ⟨by linarith only [l₁,l₃,r₂],by linarith only [r₁,r₃,l₂]⟩⟩

/-- A sufficiently thin annulus absorbs the quadratic radial
error uniformly, leaving strict degree margins. -/
theorem anchored_connector_thin_budget (R e : ℝ)
    (hR : 0 < R) (he : 0 < e) (hthin : 200*e ≤ R) :
    e+60*e^2/R < 2*e ∧ 3*(e+60*e^2/R) < 6*e := by
  have hmul := mul_le_mul_of_nonneg_right hthin (le_of_lt he)
  have hq : 60*e^2/R ≤ 3*e/10 := by
    apply (div_le_iff₀ hR).2
    nlinarith only [hmul]
  exact ⟨by linarith only [hq,he],by linarith only [hq,he]⟩

/-- The anchored square's radius cannot collapse even if the
anchor traverses the band nonmonotonically. -/
theorem anchored_connector_radius_lower (R e u radius : ℝ)
    (hu : u ≤ 2*e) (h : R-u ≤ radius) :
    R-2*e ≤ radius := by linarith only [hu,h]

end SquarePeg
