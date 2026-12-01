import SquarePeg.EnvelopeAreaBudget
import SquarePeg.BoundedTurning

namespace SquarePeg

/-! Finite algebra supporting the anchored-envelope arc-winding and
intrinsic-distance arguments. The topological and conformal hypotheses
are not asserted by these scalar theorems. -/

/-- The two completed vertices have identical signed Jacobians
when the original vertices are independently parametrized. -/
theorem envelope_completion_jacobian (ax ay bx bY : ℝ) :
    (ax+ay)*bx-(ay-ax)*(-bY) =
      ay*(bY+bx)-(-ax)*(bx-bY) := by ring

/-- The difference of signed vertex area forms is conserved
at a differentiable square motion, in coordinates. -/
theorem envelope_vertex_area_form (x y u v X Y U V : ℝ) :
    ((x-v)*(Y+U)-(y+u)*(X-V)) -
      ((x+u-v)*(Y+V+U)-(y+v+u)*(X+U-V)) =
    (x*Y-y*X)-((x+u)*(Y+V)-(y+v)*(X+U)) := by ring

/-- Complementary arc indices cannot both vanish. -/
theorem envelope_complement_nonzero (k : ℤ) :
    k ≠ 0 ∨ 1-k ≠ 0 := by omega

/-- If neither tail carries both indices nonzero, the indices split. -/
theorem envelope_split_indices (k l : ℤ)
    (h₁ : ¬ (k ≠ 0 ∧ l ≠ 0))
    (h₂ : ¬ (1-k ≠ 0 ∧ 1-l ≠ 0)) :
    (k=0 ∧ l=1) ∨ (k=1 ∧ l=0) := by omega

/-- One of two complementary equal-index tails has odd index. -/
theorem envelope_common_odd (k : ℤ) :
    Odd k ∨ Odd (1-k) := by
  rcases Int.even_or_odd k with he | ho
  · right
    obtain ⟨m, hm⟩ := he
    exact ⟨-m, by omega⟩
  · exact Or.inl ho

/-- Opposite-ray square completion gives the radial bound 5r². -/
theorem envelope_opposite_ray_radius (s t r : ℝ)
    (hr : 0 ≤ r) (hs : r ≤ s) (ht : r ≤ t) :
    5*r^2 ≤ s^2+(s+t)^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+r by linarith)
  have h2 := mul_nonneg (show 0 ≤ s+t-2*r by linarith)
    (show 0 ≤ s+t+2*r by linarith)
  nlinarith only [h1,h2]

/-- Maximal side length and an inradius lower bound force equality. -/
theorem envelope_maximal_side_eq (s t r S : ℝ)
    (hs : r ≤ s) (ht : r ≤ t) (hS : S ≤ 2*r)
    (hmax : s+t ≤ S) : s+t=S := by linarith

/-- Any future chord through an interior point with clearance r has
length at least 2r. The chord additivity is supplied geometrically. -/
theorem envelope_future_chord_clearance (s t r L : ℝ)
    (hs : r ≤ s) (ht : r ≤ t) (hL : L=s+t) : 2*r ≤ L := by linarith

/-- At a base crossing, at least one of the two squared distances
from the upper vertices is at least 5/4 times side squared. -/
theorem envelope_split_diameter_sq (L x u v : ℝ)
    (hu : u=x^2+L^2) (hv : v=(L-x)^2+L^2) :
    5*L^2/4 ≤ max u v := by
  have h1 := le_max_left u v
  have h2 := le_max_right u v
  nlinarith only [h1,h2,hu,hv,sq_nonneg (x-L/2)]

/-- Supporting-line inequality for the Euclidean detour: if u is
the distance from (0,L) to (x,0), then sqrt(5)u >= x+2L. -/
theorem envelope_detour_support (L x u : ℝ)
    (hL : 0 ≤ L) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hs : u^2=x^2+L^2) :
    x+2*L ≤ Real.sqrt 5*u := by
  have h5 : (Real.sqrt (5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (5:ℝ)*u := mul_nonneg (Real.sqrt_nonneg _) hu
  have hsq : (x+2*L)^2 ≤ (Real.sqrt 5*u)^2 := by
    rw [mul_pow,h5,hs]
    nlinarith only [sq_nonneg (2*x-L)]
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (show 0 < x+2*L+Real.sqrt 5*u by linarith)
  nlinarith only [hp,hsq]

/-- Sharp Euclidean lower bound for two legs through the base. -/
theorem envelope_split_detour (L x u v : ℝ)
    (hL : 0 ≤ L) (hx : 0 ≤ x) (hxL : x ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u^2=x^2+L^2) (ht : v^2=(L-x)^2+L^2) :
    Real.sqrt 5*L ≤ u+v := by
  have h1 := envelope_detour_support L x u hL hx hu hs
  have h2 := envelope_detour_support L (L-x) v hL (sub_nonneg.mpr hxL) hv ht
  have h5 : (Real.sqrt (5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  apply le_of_not_gt
  intro hn
  have hm := mul_lt_mul_of_pos_left hn hp
  nlinarith only [h1,h2,h5,hm,congrArg (fun z : ℝ => z*L) h5]

/-- Product bound behind the logarithmic polar detour estimate. -/
theorem envelope_split_crossing_product (L x : ℝ) :
    x*(L-x) ≤ L^2/4 := by
  nlinarith only [sq_nonneg (x-L/2)]

/-- Logarithmic contribution at any crossing of the base. -/
theorem envelope_split_log_budget (L x : ℝ)
    (hx : 0 < x) (hxL : x < L) :
    Real.log 4 ≤ Real.log (L/x)+Real.log (L/(L-x)) := by
  have hL : 0 < L := lt_trans hx hxL
  have hsub : 0 < L-x := sub_pos.mpr hxL
  have hp : 0 < x*(L-x) := mul_pos hx hsub
  have hprod : 4 ≤ (L/x)*(L/(L-x)) := by
    rw [div_mul_div_comm]
    apply (le_div_iff₀ hp).2
    have h := envelope_split_crossing_product L x
    nlinarith only [h]
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<4) hprod
  rw [Real.log_mul (ne_of_gt (div_pos hL hx))
    (ne_of_gt (div_pos hL hsub))] at hlog
  exact hlog

end SquarePeg
