import Mathlib

/-! Scalar band shearing and affine marker recut.
The geometric degree, support and compactness arguments are paper inputs. -/
namespace SquarePeg.SupportShear
open Complex

theorem high_excluded {x y δ : ℝ}
    (hx : δ < x) (hy : y < 1) (ord : x < y)
    (h : y-x=1-δ ∨ y-x= -δ) (hd : 0<δ) : False := by
  rcases h with h | h <;> linarith

theorem low_excluded {x y δ : ℝ}
    (hx : x < 1-δ) (hy : 0 < y) (ord : y < x)
    (h : y-x=δ ∨ y-x=δ-1) (hd : 0<δ) : False := by
  rcases h with h | h <;> linarith

theorem end_signs {lo hi h q t : ℝ}
    (hh0 : lo<h) (hh1 : h<hi) (hq0 : lo<q) (hq1 : q<hi)
    (ht0 : 0≤t) (ht1 : t≤1) :
    lo-((1-t)*h+t*q)<0 ∧ 0<hi-((1-t)*h+t*q) := by
  by_cases hz : t=0
  · subst t
    constructor <;> linarith
  · have hp : 0<t := lt_of_le_of_ne ht0 (Ne.symm hz)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hh0.le),
        mul_pos hp (sub_pos.mpr hq0)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hh1.le),
        mul_pos hp (sub_pos.mpr hq1)]

theorem right_completion {X Y Z : ℂ} (h : X-Y=I*(Z-Y)) :
    Y=((1+I)/2)*X+((1-I)/2)*Z := by
  linear_combination -((1+I)/2)*h+((Y-Z)/2)*Complex.I_mul_I

theorem opposite_completion {X Y Z : ℂ} (h : X-Y=I*(Z-Y)) :
    X+Z-Y=((1-I)/2)*X+((1+I)/2)*Z := by
  rw [right_completion h]
  ring

theorem kite_affine {A B t : ℂ} :
    (A=I*B ∧ A+B=2*t) ↔
      (A=t*(1+I) ∧ B=t*(1-I)) := by
  constructor
  · rintro ⟨h,hs⟩
    have ea : (1+I)*(A+B)=2*A := by
      rw [h]
      linear_combination B*Complex.I_mul_I
    have eb : (1-I)*(A+B)=2*B := by
      rw [h]
      linear_combination -B*Complex.I_mul_I
    rw [hs] at ea eb
    constructor
    · linear_combination -(1/2:ℂ)*ea
    · linear_combination -(1/2:ℂ)*eb
  · rintro ⟨rfl,rfl⟩
    constructor
    · linear_combination t*Complex.I_mul_I
    · ring

theorem open_marker_parameter {lam t : ℝ}
    (hl : 0<lam) (hu : lam<1) (h : 2*t*lam=1) : 1/2<t := by
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_right hn hl.le
  nlinarith

end SquarePeg.SupportShear
