import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Distances from a moving probe on the short circular arc

The point o+w is the probe and w is the actual radius vector. The
parameter t is half the central angle from that vector. Three successive
steps of size φ describe the long sides BQ, QC and CM.
-/

noncomputable section
namespace SquarePeg.CyclicRays
open Real

def point (o w : ℂ) (t : ℝ) : ℂ := o + w * (Circle.exp (2*t) : ℂ)

private theorem double_angle (t : ℝ) :
    (Circle.exp (2*t) : ℂ) - 1 =
      (↑(2 * sin t) : ℂ) * Complex.I * (Circle.exp t : ℂ) := by
  apply Complex.ext <;>
    simp only [Circle.coe_exp,Complex.sub_re,Complex.one_re,Complex.sub_im,
      Complex.one_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,cos_two_mul,sin_two_mul]
  · nlinarith [sin_sq_add_cos_sq t]
  · ring

/-- All directions and lengths are taken from the same probe. -/
theorem vector (o w : ℂ) (t : ℝ) :
    point o w t - (o+w) =
    w * (↑(2 * sin t) : ℂ) * Complex.I * (Circle.exp t : ℂ) := by
  unfold point
  rw [add_sub_add_left_eq_sub,← mul_sub_one,double_angle]
  ring

theorem distance (o w : ℂ) {t : ℝ} (lo : 0 < t) (hi : t < π) :
    dist (point o w t) (o+w) = 2 * ‖w‖ * sin t := by
  rw [dist_eq_norm, vector, norm_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg (mul_nonneg (by norm_num) (sin_pos_of_pos_of_lt_pi lo hi).le),
    Complex.norm_I, Circle.norm_coe]
  ring

private theorem three (o w : ℂ) {z φ : ℝ} (hz : 0 < z) (hp : 0 < φ)
    (ht : z + 2*φ < π) :
    dist (point o w z) (o+w) + dist (point o w (z+2*φ)) (o+w) =
    2 * cos φ * dist (point o w (z+φ)) (o+w) := by
  rw [distance _ _ hz (by linarith),distance _ _ (by linarith) ht,
    distance _ _ (by linarith) (by linarith)]
  have h : sin z + sin (z + 2*φ) = 2 * cos φ * sin (z+φ) := by
    have h₁ := sin_sub (z + φ) φ
    have h₂ := sin_add (z + φ) φ
    rw [add_sub_cancel_right] at h₁
    rw [show z + φ + φ = z + 2*φ by ring] at h₂
    linarith
  linear_combination (2 * ‖w‖) * h

/-- Lower bound at both interior vertices from the two endpoint distances.
The angle is strictly greater than π/4. Equality is excluded even when
the two outside distances are equal. -/
theorem long_pair {b q c m φ r : ℝ} (hp : π / 4 < φ) (ht : φ < π / 3)
    (hr : 0 < r) (hb : r ≤ b) (hm : r ≤ m)
    (e₁ : b + c = 2 * cos φ * q) (e₂ : q + m = 2 * cos φ * c) :
    (1 + √2) * r < q ∧ (1 + √2) * r < c := by
  let k := 2 * cos φ
  have hπ := pi_pos
  have lo : 1 < k := by
    unfold k
    linarith [cos_pi_div_three,cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ φ by linarith) (show π/3 ≤ π by linarith) ht]
  have hi : k < √2 := by
    unfold k
    linarith [cos_pi_div_four,cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ π/4 by linarith) (show φ ≤ π by linarith) hp]
  have strict : (k - 1) * ((1 + √2) * r) < r := by
    have h : (k - 1) * (1 + √2) < 1 := by
      have lt := mul_lt_mul_of_pos_right (show k - 1 < √2 - 1 by linarith) (show 0 < 1 + √2 by positivity)
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right h hr).trans_eq (one_mul _)
  change b + c = k * q at e₁
  change q + m = k * c at e₂
  have pos := sub_pos.mpr lo
  rcases le_total q c with h | h
  · have hq : (1 + √2) * r < q := by
      apply lt_of_mul_lt_mul_left _ pos.le
      exact strict.trans_le (by linarith)
    exact ⟨hq,hq.trans_le h⟩
  · have hc : (1 + √2) * r < c := by
      apply lt_of_mul_lt_mul_left _ pos.le
      exact strict.trans_le (by linarith)
    exact ⟨hc.trans_le h,hc⟩

/-- A common arc incidence, with no assumptions about radial uniqueness
or how often the curve returns to either of the intermediate rays. -/
theorem probe_bound (o w : ℂ) {z φ r : ℝ} (hz : 0 < z)
    (hp : π / 4 < φ) (ht : z + 3*φ < π) (hr : 0 < r)
    (hb : r ≤ dist (point o w z) (o+w))
    (hm : r ≤ dist (point o w (z+3*φ)) (o+w)) :
    (1 + √2) * r < dist (point o w (z+φ)) (o+w) ∧
    (1 + √2) * r < dist (point o w (z+2*φ)) (o+w) := by
  have pos : 0 < φ := by linarith [pi_pos]
  apply long_pair hp (by linarith) hr hb hm (three _ _ hz pos (by linarith))
  have eq := three o w (z := z+φ) (by linarith) pos (by linarith)
  rw [show z + φ + 2*φ = z + 3*φ by ring, show z + φ + φ = z + 2*φ by ring] at eq
  exact eq

/-- The same physical chord length occurs at every angular step. -/
theorem step (o w : ℂ) (t : ℝ) {φ : ℝ} (hp : 0 < φ) (ht : φ < π) :
    dist (point o w (t+φ)) (point o w t) = 2 * ‖w‖ * sin φ := by
  have eq : point o w (t+φ) = point o (w * (Circle.exp (2*t) : ℂ)) φ := by
    unfold point
    rw [mul_add,Circle.exp_add,Circle.coe_mul,mul_assoc]
  rw [eq]
  exact (distance o (w * (Circle.exp (2*t) : ℂ)) hp ht).trans
    (by rw [norm_mul,Circle.norm_coe,mul_one])

/-- The probe distance to Q and the actual leg on that same configuration
are comparable, strictly even when the arc approaches an endpoint. -/
theorem leg_interval (o w : ℂ) (hw : w ≠ 0) {z φ : ℝ} (hz : 0 < z)
    (hp : π / 4 < φ) (ht : z + 3*φ < π) :
    let L := dist (point o w (z+φ)) (point o w z)
    L < dist (point o w (z+φ)) (o+w) ∧
    dist (point o w (z+φ)) (o+w) < √2 * L := by
  have hπ := pi_pos
  have hφ : 0 < φ := by linarith
  have lt := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π / 2) ≤ φ by linarith) (show z+φ ≤ π/2 by linarith) (by linarith)
  have gt := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π / 2) ≤ z+φ by linarith)
    (show π-2*φ ≤ π/2 by linarith) (by linarith)
  rw [sin_pi_sub,sin_two_mul] at gt
  have k : 2 * cos φ < √2 := by
    linarith [cos_pi_div_four,cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ π/4 by linarith) (show φ ≤ π by linarith) hp]
  have bound : sin (z+φ) < √2 * sin φ := by
    apply lt_trans gt
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right k (sin_pos_of_pos_of_lt_pi hφ (by linarith))
  have pos := mul_pos (show (0:ℝ) < 2 by norm_num) (norm_pos_iff.mpr hw)
  dsimp only
  rw [step _ _ _ hφ (by linarith),distance _ _ (by linarith) (by linarith)]
  exact ⟨mul_lt_mul_of_pos_left lt pos,
    (mul_lt_mul_of_pos_left bound pos).trans_eq (mul_left_comm _ _ _)⟩

end SquarePeg.CyclicRays
