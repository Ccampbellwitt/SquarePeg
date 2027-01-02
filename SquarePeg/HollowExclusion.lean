import SquarePeg.HollowShape

/-!
# A square-free arm with unlimited winding at a positive radius

Use the excess of the squared radius over one. At an outermost
vertex the counterclockwise adjacent vertex must be over half a
turn away in the lift. The other adjacent vertex is too close
in phase for the required radial drop.
-/

noncomputable section
namespace SquarePeg.Hollow
open Real

variable {f : ℝ → ℝ} {a b c d : ℝ}

theorem Slower.far_neighbor (hf : Slower f) (hb : 0 < b) (hba : b ≤ a)
    (hx : 0 < cross (point f a) (point f b)) :
    16 * b * (1+a)^2 < a^2 := by
  apply hf.long hb hba
  by_contra! hn
  have hs := sin_nonneg_of_nonneg_of_le_pi (hf hb hba).1 hn
  rw [cross_point] at hx
  exact (not_le_of_gt hx) (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hs)

theorem Slower.near_neighbor (hf : Slower f) (hc : 0 < c) (hca : c ≤ a)
    (ht : a ≤ 2*c) :
    a * (-2 * cross (point f a) (point f c)) ≤ 0.04 * (1+a) * (a-c) := by
  have ha := hc.trans_le hca
  have hp := (hf hc hca).1
  have hs := Real.sin_le hp
  have he : √(1+a)*√(1+c) ≤ 1+a := by
    calc
      _ ≤ √(1+a)*√(1+a) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      _ = _ := Real.mul_self_sqrt (by linarith)
  have hshort : a*(f a - f c) ≤ 0.02*(a-c) := by
    linarith [mul_le_mul_of_nonneg_right ht hp,hf.short hc hca]
  have hv : √(1+a)*√(1+c) * sin (f a - f c) ≤ (1+a)*(f a - f c) :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (mul_le_mul_of_nonneg_right he hp)
  rw [cross_point]
  linarith [mul_le_mul_of_nonneg_left hv ha.le,mul_le_mul_of_nonneg_left hshort
    (show 0 ≤ 1+a by linarith)]

theorem Slower.no_max (hf : Slower f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hba : b ≤ a) (hca : c ≤ a)
    (h : Quad (point f a) (point f b) (point f c) (point f d)) : False := by
  have hl := h.lower
  have hu := h.upper
  have hs := h.sum
  have hp := h.side_pos
  rw [level_point f ha,level_point f hc] at hl
  rw [level_point f ha,level_point f hb] at hu
  rw [level_point f ha,level_point f hb,level_point f hc,level_point f hd] at hs
  have ht := hf.far_neighbor hb hba (by linarith)
  have hs' : 16 * b * (1+a) < a^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1+a ≤ (1+a)^2 by nlinarith) hb.le]
  have hsmall : 2*b < a := by
    by_contra! hv
    nlinarith [mul_le_mul_of_nonneg_right hv ha.le]
  have hk := hf.near_neighbor hc hca (by linarith)
  have hbound : a * (a-b) < 0.04 * (1+a) * b := by
    have h₁ : a-b < -2 * cross (point f a) (point f c) := by linarith
    have h₂ : a-c ≤ b := by linarith
    linarith [mul_lt_mul_of_pos_left h₁ ha,mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ 1+a by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hsmall ha]

/-- No four points anywhere on this arm form a nondegenerate square. -/
theorem Slower.no_quad (hf : Slower f)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ¬ Quad (point f a) (point f b) (point f c) (point f d) := by
  intro h
  rcases le_total (max a d) (max b c) with h₁|h₁
  · rcases le_total b c with h₂|h₂
    · rw [max_eq_right h₂] at h₁
      exact hf.no_max hc ha hd hb (le_max_left _ _ |>.trans h₁)
        (le_max_right _ _ |>.trans h₁) h.next.next.next
    · rw [max_eq_left h₂] at h₁
      exact hf.no_max hb hd ha hc (le_max_right _ _ |>.trans h₁)
        (le_max_left _ _ |>.trans h₁) h.next
  · rcases le_total a d with h₂|h₂
    · rw [max_eq_right h₂] at h₁
      exact hf.no_max hd hc hb ha (le_max_right _ _ |>.trans h₁)
        (le_max_left _ _ |>.trans h₁) h.next.next
    · rw [max_eq_left h₂] at h₁
      exact hf.no_max ha hb hc hd (le_max_left _ _ |>.trans h₁)
        (le_max_right _ _ |>.trans h₁) h

theorem twist_no_quad (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ¬ Quad (point twist a) (point twist b) (point twist c) (point twist d) :=
  slower_twist.no_quad ha hb hc hd

end SquarePeg.Hollow
