import SquarePeg.EndpointAnnularAccess

namespace SquarePeg

/-! Scalar certificates only. Pocket topology, variation allocation, degree
and contact-existence arguments are paper-level. -/

theorem pocketBudget_radial_step (r d : ℝ) (j : ℕ)
    (h : (j : ℝ)*d ≤ r) (hnext : r+d ≤ r+d) :
    ((j+1 : ℕ) : ℝ)*d ≤ r+d := by
  push_cast
  nlinarith only [h]

theorem pocketBudget_area_weight (A phi s X : ℝ)
    (hA : A ≤ phi*s^2) (hX : 0 ≤ X) :
    A*X ≤ phi*s^2*X :=
  mul_le_mul_of_nonneg_right hA hX

theorem pocketBudget_endpoint_sum (N1 N2 d V : ℝ)
    (hd : 0 ≤ d) (h1 : d*N1^2 ≤ 2*V)
    (h2 : d*N2^2 ≤ 2*V) :
    d*(N1+N2)^2 ≤ 8*V := by
  have h := mul_nonneg hd (sq_nonneg (N1-N2))
  nlinarith only [h,h1,h2]

theorem pocketBudget_shared_two_scales (c1 c2 v1 v2 V : ℝ)
    (h1 : c1 ≤ v1) (h2 : c2 ≤ v2) (hV : v1+v2 ≤ V) :
    c1+c2 ≤ V := by linarith

theorem pocketBudget_shape_hybrid (A S X V : ℝ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (h : X ≤ V) (harea : A ≤ S) :
    A*X ≤ S*V := by
  have h1 := mul_le_mul_of_nonneg_left h hA
  have hV : 0 ≤ V := hX.trans h
  have h2 := mul_le_mul_of_nonneg_right harea hV
  exact h1.trans h2

theorem pocketBudget_area_exchange (M E L : ℝ)
    (hL : 0 < L) (h : M ≤ L*E) :
    M/L ≤ E := by
  apply (div_le_iff₀ hL).2
  nlinarith only [h]

theorem pocketBudget_exchange_positive (S D L E : ℝ)
    (hS : 0 < S) (hD : 0 < D) (hL : 0 < L)
    (h : S^2 ≤ 4*D*L*E) :
    0 < E := by
  by_contra hn
  have he : E ≤ 0 := le_of_not_gt hn
  have hp : 0 ≤ 4*D*L := by positivity
  have hz := mul_nonpos_of_nonneg_of_nonpos hp he
  have hs : 0 < S^2 := by positivity
  linarith

theorem pocketBudget_reflected_radius (a h l u m n d : ℝ)
    (hm1 : a-h ≤ m) (hm2 : m ≤ a+h)
    (hn1 : a-h ≤ n) (hn2 : n ≤ a+h)
    (hd1 : l ≤ d) (hd2 : d ≤ u) :
    2*a-2*h-u ≤ m+n-d ∧ m+n-d ≤ 2*a+2*h-l := by
  constructor <;> linarith

theorem pocketBudget_opposite_faces (a h l u : ℝ)
    (hgap : 4*h < u-l) :
    2*a+2*h-u < 2*a-2*h-l := by linarith

theorem pocketBudget_anticoncentration (T M K : ℝ)
    (hT : 48*Real.pi < T) (hM : M = 2*T/3)
    (hK1 : T/6 ≤ K) (hK2 : K ≤ T/3) :
    8*Real.pi < K ∧ K < M-8*Real.pi := by
  have hp : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith

theorem pocketBudget_reflection_composition (a b x : ℝ) :
    2*b-(2*a-x) = x+2*(b-a) := by ring

theorem pocketBudget_translation_width (E e : ℝ) :
    (E+3*e)+3*e = E+6*e := by ring

end SquarePeg
