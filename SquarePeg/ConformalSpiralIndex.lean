import SquarePeg.GlobalSquareImbalance

namespace SquarePeg

/-! Exact algebra for equal-level square detection, projection barriers,
conformal scaling and spiral ratio phase derivatives. Analytic estimates,
relative degree and numerical enumeration are not formalized here. -/

theorem spiral_equal_level (a b c d x y : ℝ) (he : x^2+y^2=1) :
    (a+c-b-d=0 ∧ squareImbalance a b c d x y=(0,0)) ↔
      a=b ∧ b=c ∧ c=d := by
  constructor
  · rintro ⟨h,hv⟩
    obtain ⟨hac,hbd⟩ := global_imbalance_zero a b c d x y he hv
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hab,hbc,hcd⟩
    simp [hab,hbc,hcd,squareImbalance]

theorem spiral_ordered_projection (a b : ℝ) (ha : b<a) (hb : 0<b) :
    b > -a ∧ -a < a ∧ a > -b := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem spiral_strip_bound (a b W : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hab : b≤a) (hw : 2*a≤W) : 4*(a^2+b^2)≤2*W^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) (show 0≤a+b by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hw) (show 0≤W+2*a by linarith)
  nlinarith only [h₁,h₂]

theorem spiral_energy_budget (d v E : ℝ) (h : (1/20 : ℝ) ≤ d*v)
    (hE : (d*v)^2/4≤E) : (1/1600 : ℝ)≤E := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤d*v+1/20 by linarith)
  nlinarith only [hh,hE]

theorem spiral_disjoint_annuli (R r : ℝ) (hR : 0<R) (hr : r=R/16) :
    3*r < R/4 := by linarith

theorem spiral_exponent_disk (a b : ℝ) :
    (a-1)^2+b^2<1 ↔ a^2+b^2<2*a := by
  constructor <;> intro h <;> nlinarith only [h]

theorem spiral_exponent_positive (a b : ℝ) (h : a^2+b^2<2*a) :
    0<a := by nlinarith [sq_nonneg a,sq_nonneg b]

theorem spiral_exponent_coordinates (a b k m : ℝ) (ha : 0<a)
    (hk : b=a*k) (hm : m*a=a^2+b^2) :
    m=a*(1+k^2) := by
  have h : a*(m-a*(1+k^2))=0 := by rw [hk] at hm; nlinarith only [hm]
  rcases mul_eq_zero.mp h with hz | hz
  · exact (ne_of_gt ha hz).elim
  · linarith

theorem spiral_coordinate_positive (a k : ℝ) (ha : 0<a) :
    0<a*(1+k^2) := by positivity

theorem spiral_coordinate_angle (a b k x y : ℝ) (h : b=k*a) :
    (b*x+a*y)-k*(a*x-b*y)=a*(1+k^2)*y := by rw [h]; ring

theorem spiral_complement_angle (m : ℝ) :
    -(2-m)/2 = m/2-1 := by ring

theorem spiral_conjugate_exponent (a b : ℝ) :
    a^2+(-b)^2=a^2+b^2 := by ring

theorem spiral_phase_factor (k : ℝ) :
    (1 : ℝ)*1-(-k)*k=1+k^2 ∧ (1 : ℝ)*k+(-k)*1=0 := by
  constructor <;> ring

/-- Imaginary numerator of u M'(u)/M(u) for adjacent-pair ratios. -/
theorem spiral_adjacent_critical (x y : ℝ) :
    (-2*x)*(2*x^2+4*x*y-2*y^2-6*y-2) -
      (2*y)*(-2*x^2+4*x*y+6*x+2*y^2-2)
      = -4*(x+y)*(x^2+y^2-1) := by ring

theorem spiral_opposite_critical (x y : ℝ) :
    (4*x)*(2*x^2-2*y^2+2)-(-4*y)*(4*x*y)
      = 8*x*(x^2+y^2+1) := by ring

theorem spiral_triple_critical (x y : ℝ) :
    (-2*x+2*y)*(2*x+2*y-2)-(2*x+2*y)*(-2*x+2*y)
      = 4*(x-y) := by ring

theorem spiral_adjacent_critical_zero (x y : ℝ) (h : x^2+y^2≠1) :
    -4*(x+y)*(x^2+y^2-1)=0 ↔ x+y=0 := by
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · rcases mul_eq_zero.mp h₁ with h₃ | h₃
      · norm_num at h₃
      · exact h₃
    · exact (h (sub_eq_zero.mp h₂)).elim
  · intro hz
    rw [hz]
    ring

theorem spiral_opposite_critical_zero (x y : ℝ) :
    8*x*(x^2+y^2+1)=0 ↔ x=0 := by
  have hp : 0<x^2+y^2+1 := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h₁ | h₂
    · rcases mul_eq_zero.mp h₁ with h₃ | h₃
      · norm_num at h₃
      · exact h₃
    · exact (ne_of_gt hp h₂).elim
  · intro h
    rw [h]
    ring

theorem spiral_triple_critical_zero (x y : ℝ) :
    4*(x-y)=0 ↔ x=y := by
  constructor <;> intro h <;> linarith

theorem spiral_transverse_numerator (x k : ℝ) (hx : 0<x) :
    0<4*x*(1+k^2) := by positivity

end SquarePeg
