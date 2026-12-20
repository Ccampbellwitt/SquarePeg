import SquarePeg.MirrorPower

/-! Alternating visits to opposite parts of the same circle through R,C,P,P′. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

namespace Reading
variable (d : Reading)

def index (t : ℝ) := d.φ t - d.φ d.c

def ratio (t : ℝ) : ℝ :=
  ‖cross P (P*d.R) (d.γ t)‖ / ‖cross P (P*d.R) (d.γ d.c)‖

theorem cross_pos (t : ℝ) : 0 < ‖cross P (P*d.R) (d.γ t)‖ :=
  norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr (d.off t).1)
    ((map_ne_zero _).mpr (sub_ne_zero.mpr (d.off t).2)))

theorem ratio_pos (t : ℝ) : 0 < d.ratio t := div_pos (d.cross_pos t) (d.cross_pos d.c)

theorem radial {t s : ℝ}
    (e : cross P (P*d.R) (d.γ t) = s * cross P (P*d.R) (d.γ d.c)) :
    ‖d.γ t‖^2 = 2-s := by
  have p := power d.unit (d.γ t)
  rw [e,mul_left_comm,Complex.re_ofReal_mul,power d.unit,d.data.atC,Complex.norm_I] at p
  apply mul_left_cancel₀ d.factor_pos.ne'
  linarith

theorem relative_spin (t : ℝ) :
    cross P (P*d.R) (d.γ t) = (d.ratio t:ℂ) *
      (Circle.exp (2*π*d.index t) : ℂ) * cross P (P*d.R) (d.γ d.c) := by
  have h := (d.data.valid t).2.2
  have k := (d.data.valid d.c).2.2
  unfold Spin at h k
  rw [index,mul_sub,Circle.exp_sub,Circle.coe_div,ratio,Complex.ofReal_div,← k,← h]
  simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,Circle.norm_coe,mul_one]
  have p := Complex.ofReal_ne_zero.mpr (d.cross_pos d.c).ne'
  have q := Circle.coe_ne_zero (Circle.exp (2*π*d.φ d.c))
  field_simp

theorem outside {t : ℝ} {k : ℤ} (h : d.index t = 1/2 + (k:ℝ)) :
    2 < ‖d.γ t‖^2 := by
  have a := d.relative_spin t
  rw [h,mul_add,Circle.exp_add,Circle.exp_two_pi_mul_int,mul_one,
    show 2*π*(1/2) = π by ring,Circle.coe_exp,Complex.exp_pi_mul_I,
    mul_neg_one,← Complex.ofReal_neg] at a
  linarith [d.radial a,d.ratio_pos t]

theorem inside {t : ℝ} {k : ℤ} (h : d.index t = k) : ‖d.γ t‖^2 < 2 := by
  have a := d.relative_spin t
  rw [h,Circle.exp_two_pi_mul_int,Circle.coe_one,mul_one] at a
  linarith [d.radial a,d.ratio_pos t]

end Reading
end SquarePeg.Mirror
