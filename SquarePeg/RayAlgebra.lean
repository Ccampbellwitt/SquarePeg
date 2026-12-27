import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real diagonal equations in a projected two-arm chart -/

namespace SquarePeg.RayAlgebra

/-- A strict horizontal cone and a nonzero closed horizontal cone
cannot contain perpendicular vectors. -/
theorem cone {x y X Y : ℝ} (h : |y| < |x|) (k : |Y| ≤ |X|) (hx : X ≠ 0) :
    x * X + y * Y ≠ 0 := by
  intro e
  have t := (mul_le_mul_of_nonneg_left k (abs_nonneg y)).trans_lt
    (mul_lt_mul_of_pos_right h (abs_pos.mpr hx))
  rw [← abs_mul, ← abs_mul, show x * X = -(y * Y) by linarith, abs_neg] at t
  exact (lt_irrefl _ t)

theorem strict_cones {x y X Y : ℝ} (h : |y| < |x|) (k : |Y| < |X|) :
    x * X + y * Y ≠ 0 :=
  cone h k.le (abs_pos.mp ((abs_nonneg _).trans_lt k))

/-- Equal lengths force the positive branch. Orthogonality then
determines the two signed heights. -/
theorem branch {p q h m : ℝ} (hm : |m| < p) (hh : -|q| < h)
    (eq : p * q = h * m) :
    |q| < h ∧ (q^2 - p^2 + h^2 - m^2 = 0 → h = p ∧ q = m) := by
  have hp := (abs_nonneg _).trans_lt hm
  have e := congrArg abs eq
  rw [abs_mul, abs_mul, abs_of_pos hp] at e
  have hn : h ≠ 0 := by
    intro z
    rw [z,abs_zero,zero_mul] at e
    have := (mul_eq_zero.mp e).resolve_left hp.ne'
    linarith
  have t := mul_lt_mul_of_pos_left hm (abs_pos.mpr hn)
  have hq : |q| < |h| := lt_of_mul_lt_mul_left (by linarith) hp.le
  have pos : 0 < h := by
    rcases lt_abs.mp hq with g | g <;> linarith [abs_nonneg q]
  rw [abs_of_pos pos] at e hq
  refine ⟨hq,?_⟩
  intro dot
  have s : (h^2-p^2)*(p^2+m^2) = 0 := by
    linear_combination p^2 * dot - (p*q+h*m) * eq
  have a := (mul_eq_zero.mp s).resolve_right
    (ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg _)))
  have b := (mul_eq_zero.mp (show (h-p)*(h+p) = 0 by nlinarith)).resolve_right
    (ne_of_gt (add_pos pos hp))
  have c := sub_eq_zero.mp b
  rw [c] at eq
  exact ⟨c,mul_left_cancel₀ hp.ne' eq⟩

/-- The radial bounds need only be weak. The dot sign is unnecessary
for interiority and the second conclusion uses equality alone. -/
theorem diagonal {a b d c uA uB vD vC : ℝ}
    (span : a-b = c-d)
    (sel : uA + vC ≤ uB + vD)
    (hu : |uA-uB| < a-b) (hv : |vC-vD| < c-d)
    (height : -|d-b| < uA + vC)
    (bu : |uB| ≤ b) (dv : |vD| ≤ d)
    (eq : (d-a)^2 + (-vD-uA)^2 = (c-b)^2 + (-vC-uB)^2) :
    0 < b ∧ 0 < d ∧
    ((d-a)*(c-b) + (-vD-uA)*(-vC-uB) = 0 →
      (a-b)+(d-b) = uA+vD ∧ (a-b)-(d-b) = uB+vC) := by
  let h := (uA + vC + (uB + vD))/2
  let m := (uA - uB - (vC - vD))/2
  have hm : |m| < a-b := by
    dsimp [m]
    rw [abs_lt] at hu hv ⊢
    constructor <;> linarith
  have hh : -|d-b| < h := by dsimp [h]; linarith
  have prod : (a-b)*(d-b) = h*m := by
    dsimp [h,m]
    rw [show c = a-b+d by linarith] at eq
    linear_combination -eq / 4
  obtain ⟨hq,sq⟩ := branch hm hh prod
  have lim : |d-b| < b+d := by
    dsimp [h] at hq
    linarith [(abs_le.mp bu).2,(abs_le.mp dv).2]
  obtain ⟨l,r⟩ := abs_lt.mp lim
  refine ⟨by linarith,by linarith,?_⟩
  intro dot
  have z : (d-b)^2 - (a-b)^2 + h^2 - m^2 = 0 := by
    dsimp [h,m]
    rw [show c = a-b+d by linarith] at dot
    linear_combination dot
  obtain ⟨x,y⟩ := sq z
  dsimp [h,m] at x y
  constructor <;> linarith

end SquarePeg.RayAlgebra
