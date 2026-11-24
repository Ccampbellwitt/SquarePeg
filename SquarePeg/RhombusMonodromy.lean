import Mathlib

namespace SquarePeg

theorem collapse_gaps_disjoint (a b eta : ℝ)
    (hab : a + b ≤ 1) (he : eta < 1 / 2)
    (ha : 1 - eta < a) (hb : 1 - eta < b) : False := by
  linarith

theorem collision_face_energy (a b c d : ℝ)
    (h : 1 ≤ (a-c)^2 + (b-d)^2) :
    1 / 2 ≤ a^2+b^2+c^2+d^2 := by
  nlinarith [sq_nonneg (a+c), sq_nonneg (b+d)]

theorem collision_overlap_bound (m p : ℝ)
    (hp : 1 / 2 ≤ m^2 + 2*p)
    (hm : 1 / 2 ≤ m^2 - 2*p) :
    1 / 2 ≤ m^2 := by
  linarith

theorem imbalance_swap (a b : ℝ) :
    (b-a)/(b+a) = -((a-b)/(a+b)) := by
  rw [show b+a = a+b by ring, show b-a = -(a-b) by ring, neg_div]

theorem imbalance_zero (a b : ℝ) (h : 0 < a+b)
    (hz : (a-b)/(a+b) = 0) : a = b := by
  have hn : a+b ≠ 0 := ne_of_gt h
  rcases div_eq_zero_iff.mp hz with h0 | h0
  · linarith
  · exact (hn h0).elim

theorem mean_winding_identity (n k : ℝ) :
    4*(n+k/4) = 4*n+k := by ring

theorem endpoint_odd_sign (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * (-b) < 0 := mul_neg_of_pos_of_neg ha (neg_neg_of_pos hb)

end SquarePeg
