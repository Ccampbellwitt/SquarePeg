import SquarePeg.TiltedPairs

/-!
# Perpendicular chords in nested diameter disks

If the distance between the centers is at most the difference
of radii, every pair of endpoints on different chords is separated
by at least half the smaller chord length. Equality of the centers
and internal tangency are both allowed.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set

def Ends (a : Edge) : Set ℂ := {a.1,a.2}

theorem dir_mul (a : Edge) (ha : 0 < len a) : dir a * (len a : ℂ) = vec a :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')

theorem dir_unit (a : Edge) (ha : 0 < len a) : ‖dir a‖ = 1 := by
  rw [dir,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact div_self ha.ne'

private theorem signed_end {a : Edge} (ha : 0 < len a) {z : ℂ} (hz : z ∈ Ends a) :
    ∃ t : ℝ, |t| = len a ∧ 2*z - total a = dir a * (t:ℂ) := by
  rcases (show z = a.1 ∨ z = a.2 from hz) with rfl|rfl
  · refine ⟨-len a,by rw [abs_neg,abs_of_pos ha],?_⟩
    rw [Complex.ofReal_neg,mul_neg,dir_mul _ ha]
    unfold vec total
    ring
  · refine ⟨len a,abs_of_pos ha,?_⟩
    rw [dir_mul _ ha]
    unfold vec total
    ring

theorem cross_lower {p : Pair} (ha : 0 < len p.1) (hb : 0 < len p.2)
    (per : dir p.2 = Complex.I * dir p.1) {z w : ℂ} (hz : z ∈ Ends p.1) (hw : w ∈ Ends p.2) :
    len p.2 ≤ 2 * ‖w - z‖ + ‖disp p‖ := by
  obtain ⟨t,_,et⟩ := signed_end ha hz
  obtain ⟨s,hs,es⟩ := signed_end hb hw
  have eq : 2 * (w-z) - disp p = dir p.1 * (Complex.I * (s:ℂ) - t) := by
    rw [show 2 * (w-z) - disp p = (2*w - total p.2) - (2*z - total p.1) by
        unfold disp; ring,et,es,per]
    ring
  calc
    len p.2 = |(Complex.I * (s:ℂ) - t).im| := by simp [hs]
    _ ≤ ‖Complex.I * (s:ℂ) - t‖ := Complex.abs_im_le_norm _
    _ = ‖2 * (w-z) - disp p‖ := by rw [eq,norm_mul,dir_unit _ ha,one_mul]
    _ ≤ ‖2 * (w-z)‖ + ‖disp p‖ := norm_sub_le _ _
    _ = 2 * ‖w-z‖ + ‖disp p‖ := by rw [norm_mul]; norm_num

/-- Uniform separation, including the boundary of internal tangency. -/
theorem nested_separation {p : Pair} (ha : 0 < len p.1) (hb : 0 < len p.2)
    (per : dir p.2 = Complex.I * dir p.1) (nest : ‖disp p‖ ≤ delta p)
    {z w : ℂ} (hz : z ∈ Ends p.1) (hw : w ∈ Ends p.2) :
    len p.1 / 2 ≤ ‖w - z‖ := by
  unfold delta at nest
  linarith [cross_lower ha hb per hz hw]

theorem nested_of_slope {p : Pair} {q b : ℝ} (ball : q^2 + b^2 ≤ 1)
    (x : (disp p).re = q * delta p) (y : |(disp p).im| ≤ b * delta p)
    (nonneg : 0 ≤ delta p) : ‖disp p‖ ≤ delta p := by
  have i := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs,mul_pow] at i
  have sq : ‖disp p‖^2 ≤ (delta p)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,x]
    nlinarith [mul_le_mul_of_nonneg_right ball (sq_nonneg (delta p))]
  exact le_of_sq_le_sq sq nonneg

end SquarePeg.Bisector
