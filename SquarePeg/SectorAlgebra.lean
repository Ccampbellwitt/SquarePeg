import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic bounds for paired sectors

The two sector inequalities yield a universal upper bound of 2/11.
All arguments here concern real variables only.
-/

namespace SquarePeg.SectorAlgebra
open Set

def Bound (U V l : ℝ) : Prop :=
  (V + (1 - V + l) * U) * (U + l) ≤ (1 - l * U) * (V - l)

/-- Use the reverse bound at zero to control the first sector. -/
theorem threshold {U V l : ℝ} (hu : U ∈ Icc (0:ℝ) 1) (hv : V ∈ Icc (0:ℝ) 1)
    (h : Bound U V l) (k : Bound V U 0) : l ≤ 2/11 := by
  unfold Bound at h k
  let D := 1 - V + V^2
  have hD : 0 < D := by
    dsimp [D]
    linarith only [sq_nonneg (V - 1/2)]
  have hk : V^2 ≤ U * D := by
    dsimp [D]
    linarith only [k]
  have hcoef : 0 ≤ (11*V+2)*D + (13-11*V)*(U*D+V^2) :=
    add_nonneg (mul_nonneg (by linarith only [hv.1]) hD.le)
      (mul_nonneg (by linarith only [hv.2]) (add_nonneg ((sq_nonneg V).trans hk) (sq_nonneg V)))
  have hsign : (V-2)*(3*V-1)^2*(V^2+1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hv.2]) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) zero_le_one)
  by_contra! hl
  have hpos : 0 < (9*V-2) - (11*V+2)*U - (13-11*V)*U^2 := by
    have hc : 0 < 1 + V + U + U^2 := by linarith only [hu.1, hv.1, sq_nonneg U]
    linarith only [h, mul_lt_mul_of_pos_right hl hc]
  have e :
      D^2 * ((9*V-2) - (11*V+2)*U - (13-11*V)*U^2) =
        (V-2)*(3*V-1)^2*(V^2+1) -
          (U*D-V^2)*((11*V+2)*D + (13-11*V)*(U*D+V^2)) := by
    dsimp [D]
    ring
  have hp := mul_pos (pow_pos hD 2) hpos
  rw [e] at hp
  exact (not_lt_of_ge (sub_nonpos.mpr (hsign.trans (mul_nonneg (sub_nonneg.mpr hk) hcoef)))) hp

/-- Eliminate the two auxiliary variables before normalizing by the positive scale. -/
theorem estimate {U V l F a b m : ℝ} (hu : U ∈ Icc (0:ℝ) 1) (hv : V ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hm : F - U*b ≤ m)
    (hp : F + l*(a+m) ≤ a-b) (hd : m+l*(a+m) ≤ V*(b+m)) :
    ((1-V+l)*(F/a)+l)*(1-l*U) ≤ (V+(1-V+l)*U)*(1-l-(1+l)*(F/a)) := by
  have hc : 0 ≤ 1-V+l := add_nonneg (sub_nonneg.mpr hv.2) hl.1
  have h₁ : (1-V+l)*F + l*a ≤ (V+(1-V+l)*U)*b := by
    linarith only [hd, mul_le_mul_of_nonneg_left hm hc]
  have h₂ : (1-l*U)*b ≤ (1-l)*a - (1+l)*F := by
    linarith only [hp, mul_le_mul_of_nonneg_left hm hl.1]
  have h₃ : 0 ≤ 1-l*U := sub_nonneg.mpr
    ((mul_le_of_le_one_right hl.1 hu.2).trans hl.2)
  have h₄ : 0 ≤ V+(1-V+l)*U := add_nonneg hv.1 (mul_nonneg hc hu.1)
  field_simp
  apply div_le_div_of_nonneg_right _ ha.le
  linarith only [mul_le_mul_of_nonneg_right h₁ h₃, mul_le_mul_of_nonneg_left h₂ h₄]

end SquarePeg.SectorAlgebra
