import SquarePeg.ArcReturnMoving
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
open scoped ComplexConjugate
variable {O U V : ℂ} {x r : ℝ}

def skew (Y Q : ℂ) := (Q * conj Y).re + (Q * conj Y).im

theorem skew_c : Continuous (fun p : ℂ × ℂ => skew p.1 p.2) := by
  unfold skew
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  fun_prop

theorem polar_factor (h : bearing (O-V) / bearing (O-U) = Circle.exp (x+π)) :
    (V-O)*conj (U-O) = (↑(‖O-U‖*‖O-V‖) : ℂ) * (-(cos x : ℂ) - (sin x:ℂ)*Complex.I) := by
  have a := Exchange.radial (O-U)
  have b := Exchange.radial (O-V)
  rw [(div_eq_iff_eq_mul).mp h,Circle.coe_mul] at b
  have d : (Circle.exp (x+π):ℂ) = -(cos x:ℂ)-(sin x:ℂ)*Complex.I := by
    rw [Circle.exp_add,Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I,Circle.coe_exp,
      Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    ring
  have n : (bearing (O-U):ℂ) * conj (bearing (O-U):ℂ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    norm_num
  calc
    _ = (O-V)*conj (O-U) := by rw [← neg_sub O V,← neg_sub O U,map_neg,neg_mul_neg]
    _ = _ := by
      conv_lhs => lhs; rw [← b]
      conv_lhs => rhs; arg 2; rw [← a]
      rw [map_mul,Complex.conj_ofReal,d,Complex.ofReal_mul]
      linear_combination (↑‖O-U‖:ℂ)*(↑‖O-V‖:ℂ)*(-(cos x:ℂ)-(sin x:ℂ)*Complex.I)*n

theorem corner_coordinates (O U V : ℂ) :
    ‖third U V-O‖^2 = 2*‖O-U‖^2 + ‖O-V‖^2 - 2*skew (U-O) (V-O) ∧
    ‖fourth U V-O‖^2 = ‖O-U‖^2 + 2*‖O-V‖^2 - 2*skew (U-O) (V-O) ∧
    skew (third U V-O) (fourth U V-O) =
      ((V-O)*conj (U-O)).re - ((V-O)*conj (U-O)).im := by
  simp only [third,fourth,skew,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im]
  constructor
  · ring
  constructor <;> ring

theorem polar_values (h : bearing (O-V) / bearing (O-U) = Circle.exp (x+π)) :
    ‖third U V-O‖^2 = 2*‖O-U‖^2 + ‖O-V‖^2 + 2*‖O-U‖*‖O-V‖*(cos x + sin x) ∧
    ‖fourth U V-O‖^2 = ‖O-U‖^2 + 2*‖O-V‖^2 + 2*‖O-U‖*‖O-V‖*(cos x + sin x) ∧
    skew (third U V-O) (fourth U V-O) = ‖O-U‖*‖O-V‖*(sin x-cos x) := by
  obtain ⟨u,v,w⟩ := corner_coordinates O U V
  rw [u,v,w,skew,polar_factor h]
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im]
  constructor
  · ring
  constructor <;> ring

theorem norm_skew (Y Q : ℂ) : skew Y Q ≤ √2 * ‖Y‖ * ‖Q‖ := by
  let z := Q * conj Y
  have v : skew Y Q ≤ √2 * ‖z‖ := by
    change z.re + z.im ≤ _
    have b : (√2 * ‖z‖)^2 = 2*(z.re^2+z.im^2) := by
      rw [mul_pow,Real.sq_sqrt (by norm_num),Complex.sq_norm,Complex.normSq_apply]
      ring
    nlinarith [sq_nonneg (z.re-z.im),show 0 ≤ √2 * ‖z‖ by positivity]
  unfold z at v
  rw [norm_mul,RCLike.norm_conj] at v
  linarith

theorem skew_change (Y Q Z P : ℂ) :
    skew Z P - skew Y Q ≤ √2 * ‖Z-Y‖ * ‖Q‖ + √2 * ‖Z‖ * ‖P-Q‖ := by
  have h : skew Z P - skew Y Q = skew (Z-Y) Q + skew Z (P-Q) := by
    simp only [skew,map_sub,mul_sub,sub_mul,Complex.sub_re,Complex.sub_im]
    ring
  rw [h]
  exact add_le_add (norm_skew _ _) (norm_skew _ _)

end SquarePeg.ArcReturn
