import SquarePeg.MovingDiskContact
import Mathlib.Topology.Order.IntermediateValue

namespace SquarePeg

/-- Continuous one-gap difference crossing gives an exact axis-aligned square
on a graph and its vertical translate. -/
theorem translatedGraph_equal_height (f : ℝ → ℝ) (a b h : ℝ)
    (hab : a ≤ b) (hf : Continuous f)
    (ha : f (a+h)-f a ≤ 0) (hb : 0 ≤ f (b+h)-f b) :
    ∃ x ∈ Set.Icc a b, f (x+h)=f x := by
  let D : ℝ → ℝ := fun x => f (x+h)-f x
  have hD : Continuous D := (hf.comp (continuous_id.add continuous_const)).sub hf
  have hz : (0:ℝ) ∈ Set.Icc (D a) (D b) := ⟨ha,hb⟩
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hab hD.continuousOn hz
  refine ⟨x,hx,?_⟩
  change f (x+h)-f x=0 at hx0
  linarith

theorem translatedGraph_square_coordinates (x y h : ℝ) (hh : 0 < h) :
    0 < h^2 ∧ ((x+h-x)^2+(y-y)^2 = (x+h-(x+h))^2+(y+h-y)^2) ∧
    (x+h-x)*(x+h-(x+h))+(y-y)*(y+h-y)=0 := by
  refine ⟨by positivity,?_ ,?_⟩ <;> ring

/-- Equal increments with strictly opposite signs are impossible. -/
theorem translatedGraph_opposite_increment (v l r : ℝ)
    (heq : l=r)
    (hp : 0 < v → l < 0 ∧ 0 < r)
    (hn : v < 0 → 0 < l ∧ r < 0) : v=0 := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have hs := hn hv
    linarith [hs.1,hs.2]
  · exact hv
  · have hs := hp hv
    linarith [hs.1,hs.2]

/-- Linearized four contacts on distinct tangent lines have trivial kernel. -/
theorem translatedGraph_tangent_kernel (m n a b c d : ℝ)
    (hm : m ≠ n)
    (hx : d-a = c-b)
    (hy : m*(d-a)=n*(c-b))
    (hrot1 : d-a = -(n*b-m*a))
    (hrot2 : m*(d-a)=b-a) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have he : (m-n)*(d-a)=0 := by
    rw [← hx] at hy
    nlinarith only [hy]
  have hda : d-a=0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hm)
  have hba : b=a := by
    rw [hda, mul_zero] at hrot2
    linarith only [hrot2]
  have hmna : (n-m)*a=0 := by rw [hba] at hrot1; nlinarith only [hrot1,hda]
  have ha : a=0 := (mul_eq_zero.mp hmna).resolve_left (sub_ne_zero.mpr (Ne.symm hm))
  exact ⟨ha,by linarith,by linarith,by linarith⟩

theorem angularGate_strip_budget (R h : ℝ)
    (hh : 0 < h) (hR : 200*h ≤ R) :
    h/20 + 9*h^2/(2*(R-3*h)) < h/10 := by
  have hp : 0 < 2*(R-3*h) := by linarith
  have hm : 0 ≤ h*(R-200*h) := mul_nonneg hh.le (by linarith)
  have hsq : 0 < h^2 := by positivity
  have hc : 9*h^2/(2*(R-3*h)) < h/20 := by
    apply (div_lt_iff₀ hp).2
    nlinarith only [hm,hsq]
  linarith

theorem angularGate_sine_margin (R h : ℝ)
    (hh : 0 < h) (hR : 200*h ≤ R) :
    3*h < 4*h - (32/3)*h^3/R^2 := by
  have hRp : 0 < R := by linarith
  have hs : 0 < R^2 := by positivity
  have hb : 0 ≤ (R-200*h)*(R+200*h) :=
    mul_nonneg (by linarith) (by linarith)
  have hh2 : 0 < h^2 := by positivity
  have hc : (32/3:ℝ)*h^2 < R^2 := by nlinarith only [hb,hh2]
  have hd := mul_lt_mul_of_pos_right hc hh
  have he : (32/3:ℝ)*h^3/R^2 < h := by
    apply (div_lt_iff₀ hs).2
    nlinarith only [hd]
  linarith

end SquarePeg
