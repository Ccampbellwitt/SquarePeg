import SquarePeg.ArcReturnPolar
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {O U V : ℂ} {r x a b w : ℝ}

theorem sum_trig_one (hx : x ∈ Icc (0:ℝ) (π/2)) : 1 ≤ cos x + sin x := by
  have sc := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos])
  have cc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1,pi_pos]) hx.2
  nlinarith [Real.sin_sq_add_cos_sq x,mul_nonneg sc cc]

theorem far_bound (rp : 0 < r) (ra : r ≤ a) (rb : r ≤ b) (hw : 1 ≤ w) :
    5*r^2 ≤ 2*a^2 + b^2 + 2*a*b*w := by
  have ap := rp.trans_le ra
  have bp := rp.trans_le rb
  have p := mul_le_mul ra rb rp.le ap.le
  nlinarith [pow_le_pow_left₀ rp.le ra 2,pow_le_pow_left₀ rp.le rb 2,
    mul_le_mul_of_nonneg_left hw (mul_pos ap bp).le]

theorem turn_far (rp : 0 < r) (u : r ≤ ‖O-U‖) (v : r ≤ ‖O-V‖) (hx : x ∈ Icc (0:ℝ) (π/2))
    (h : bearing (O-V) / bearing (O-U) = Circle.exp (x+π)) :
    5*r^2 ≤ ‖third U V-O‖^2 ∧ 5*r^2 ≤ ‖fourth U V-O‖^2 := by
  obtain ⟨i,j,_⟩ := polar_values h
  rw [i,j]
  exact ⟨far_bound rp u v (sum_trig_one hx),by linarith only [far_bound rp v u (sum_trig_one hx)]⟩

theorem product_bound (rp : 0 < r) (ra : r ≤ a) (rb : r ≤ b)
    (g : w^2 = 2*a^2 + b^2 + 2*a*b) :
    r * w ≤ √5 * (a*b) := by
  have ap := rp.trans_le ra
  have bp := rp.trans_le rb
  have a1 : (r*a)^2 ≤ (a*b)^2 :=
    pow_le_pow_left₀ (mul_pos rp ap).le (by nlinarith) 2
  have b1 : (r*b)^2 ≤ (a*b)^2 :=
    pow_le_pow_left₀ (mul_pos rp bp).le (by nlinarith) 2
  have w1 : (r*w)^2 ≤ (√5*(a*b))^2 := by
    rw [mul_pow,g,mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith only [a1,b1,sq_nonneg (r*a-r*b)]
  exact le_of_sq_le_sq w1 (by positivity)

theorem cost (rp : 0 < r) (ra : r ≤ a) (rb : r ≤ b)
    (g : w^2 = 2*a^2 + b^2 + 2*a*b) {d : ℝ} (dn : 0 ≤ d) (small : √10*d < r) :
    √2*d*w < a*b := by
  have ap := rp.trans_le ra
  have bp := rp.trans_le rb
  have eq : √2*√5 = √10 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have est := mul_le_mul_of_nonneg_left (product_bound rp ra rb g)
    (show 0 ≤ √2*d by positivity)
  have est' := mul_lt_mul_of_pos_right small (mul_pos ap bp)
  rw [← eq] at est'
  apply lt_of_mul_lt_mul_left _ rp.le
  linarith only [est,est']

end SquarePeg.ArcReturn
