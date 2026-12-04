import SquarePeg.ConformalSpiralIndex

namespace SquarePeg

/-! Scalar support for the global branch, winding and radial balance
arguments. The analytic, degree and geometric extraction steps remain
in the research note. -/

theorem winding_orientation_flux (a b c : ℤ) (h : b-a+2*c=0) :
    b % 2 = a % 2 := by omega

theorem winding_second_order (R t Q A B C D : ℝ)
    (hA : A=0) (hB : B=0) (hC : C=0)
    (h : Q+A+B+C+D-R*t^2=0) :
    D=R*t^2-Q := by linarith

theorem winding_second_order_bound (R t Q D : ℝ)
    (h : D=R*t^2-Q) (hD : D≤0) : R*t^2≤Q := by linarith

theorem winding_level_reparam (a b c d t : ℝ)
    (h : a+b+c+d=0) :
    a*t^2+b*t^2+c*t^2+d*t^2=0 := by
  linear_combination t^2*h

theorem winding_completion_midpoint (ax ay bx by : ℝ) :
    ax+(bx-(by-ay))=bx+(ax-(by-ay)) ∧
    ay+(by+(bx-ax))=by+(ay+(bx-ax)) := by
  constructor <;> ring

theorem winding_completion_perpendicular (x y : ℝ) :
    x*(-y)+y*x=0 := by ring

theorem winding_completion_diagonal (x y : ℝ) :
    (x-y)^2+(y+x)^2=2*(x^2+y^2) := by ring

theorem winding_sector_difference (P Q A B R S U V : ℝ)
    (hP : P=A+R-U) (hQ : Q=B+S-V) :
    P-Q=(A-B)+(R-S)-(U-V) := by linarith

theorem winding_endpoint_area (a b c d : ℝ) :
    (a*d-b*c)/2+(c*b-d*a)/2=0 := by ring

theorem winding_arc_difference (a b c d e : ℝ)
    (h : e<a-b) (h' : c-d<e/2) :
    e/2<(a-c)-(b-d) := by linarith

theorem winding_arc_budget (a b e : ℝ)
    (h : e/2<a-b) : e/4<a ∨ b< -(e/4) := by
  by_contra hn
  push_neg at hn
  linarith

theorem winding_mass_budget (A M e : ℝ)
    (hA : 0<A) (h : e≤A*M) : e/A≤M :=
  (div_le_iff₀ hA).2 (by linarith)

theorem winding_mass_concentration (A M e K : ℝ)
    (hM : M≤K) (hA : 0≤A) (h : e≤A*M) :
    e≤A*K :=
  le_trans h (mul_le_mul_of_nonneg_left hM hA)

theorem winding_dyadic_product (a b : ℝ) :
    2*a*b≤a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem winding_radius_zero (x y r : ℝ) :
    (x+r)^2+y^2=x^2+y^2+r^2+2*r*x := by ring

theorem winding_radius_one (x y r : ℝ) :
    x^2+(y+r)^2=x^2+y^2+r^2+2*r*y := by ring

theorem winding_radius_two (x y r : ℝ) :
    (x-r)^2+y^2=x^2+y^2+r^2-2*r*x := by ring

theorem winding_radius_three (x y r : ℝ) :
    x^2+(y-r)^2=x^2+y^2+r^2-2*r*y := by ring

theorem winding_radial_balance (x y r : ℝ) :
    ((x+r)^2+y^2)+((x-r)^2+y^2)=
      (x^2+(y+r)^2)+(x^2+(y-r)^2) := by ring

theorem winding_radial_coordinates (a b c S U V : ℝ)
    (hS : S=(a+c)/2) (hU : U=(a-c)/2) (hV : V=b-S) :
    S+U=a ∧ S+V=b ∧ S-U=c ∧ S-V=a+c-b := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem winding_radial_discriminant (S U V : ℝ)
    (h : U^2+V^2<S^2) : 0<S^2-U^2-V^2 := by linarith

theorem winding_radial_quadratic (S U V t d : ℝ)
    (ht : 2*t=S+d) (hd : d^2=S^2-U^2-V^2) :
    4*t^2-4*S*t+U^2+V^2=0 := by
  have h : (2*t-S)^2=d^2 := by rw [show 2*t-S=d by linarith]
  nlinarith only [h,hd]

theorem winding_radial_reconstruct (x y r S U V : ℝ)
    (hr : 0<r) (hx : 2*r*x=U) (hy : 2*r*y=V)
    (h : 4*r^4-4*S*r^2+U^2+V^2=0) :
    x^2+y^2+r^2=S := by
  have hq : (2*r*x)^2+(2*r*y)^2=U^2+V^2 := by rw [hx,hy]
  have he : (4*r^2)*(x^2+y^2+r^2-S)=0 := by
    nlinarith only [hq,h]
  rcases mul_eq_zero.mp he with hz | hz
  · exact (ne_of_gt (show 0<4*r^2 by positivity) hz).elim
  · linarith

theorem winding_radial_box (a b c d : ℝ)
    (ha : 1-d≤a) (ha' : a≤1+d)
    (hb : 1-d≤b) (hb' : b≤1+d)
    (hc : 1-d≤c) (hc' : c≤1+d) :
    1-3*d≤a+c-b ∧ a+c-b≤1+3*d := by
  constructor <;> linarith

theorem winding_radial_box_coordinates (a b c d S U V : ℝ)
    (ha : 1-d≤a) (ha' : a≤1+d)
    (hb : 1-d≤b) (hb' : b≤1+d)
    (hc : 1-d≤c) (hc' : c≤1+d)
    (hS : S=(a+c)/2) (hU : U=(a-c)/2) (hV : V=b-S) :
    1-d≤S ∧ S≤1+d ∧ -d≤U ∧ U≤d ∧ -2*d≤V ∧ V≤2*d := by
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem winding_radial_safe_box (S U V : ℝ)
    (hS : 19/20≤S) (hU : -(1/20)≤U) (hU' : U≤1/20)
    (hV : -(1/10)≤V) (hV' : V≤1/10) :
    U^2+V^2<S^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hU') (show 0≤1/20+U by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hV') (show 0≤1/10+V by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr hS) (show 0≤S+19/20 by linarith)
  nlinarith only [h₁,h₂,h₃]

theorem winding_miranda_lower_face (s R l : ℝ)
    (hs : s=l) (hR : l≤R) : s-R≤0 := by linarith

theorem winding_miranda_upper_face (s R u : ℝ)
    (hs : s=u) (hR : R≤u) : 0≤s-R := by linarith

theorem winding_miranda_fourth (a b c d A B C D : ℝ)
    (ha : a=A) (hb : b=B) (hc : c=C)
    (hd : d=a+c-b) (h : A+C-B-D=0) : d=D := by linarith

theorem winding_gap_total (a b c d : ℝ)
    (ha : a=180) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=360) :
    b<180 ∧ c<180 ∧ d<180 := by
  exact ⟨by linarith,by linarith,by linarith⟩

end SquarePeg
