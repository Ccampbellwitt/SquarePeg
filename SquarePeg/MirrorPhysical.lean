import SquarePeg.MirrorCenter

/-! The second pairing is ordinary Euclidean inversion in the normalized frame. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

namespace Reading
variable (d : Reading)

private theorem equal_power {Z : ℂ} (h : Complex.normSq (Z - center d.R) = radiusSq d.R) :
    (Z - center d.R) * conj (Complex.I - Z) =
       -(Complex.I - Z) * conj (Complex.I - center d.R) := by
  have r : (Z - center d.R) * conj (Z - center d.R) =
      (Complex.I - center d.R) * conj (Complex.I - center d.R) := by
    rw [Complex.mul_conj,Complex.mul_conj,h]; rfl
  simp only [map_sub] at *
  linear_combination -r

theorem chart_factor :
    conj (mob d.R (d.γ d.c)) * (P - center d.R) =
      mob d.R (d.γ d.c) * (P*d.R - center d.R) := by
  have off := d.off d.c
  rw [d.data.atC] at off ⊢
  rw [mob,map_div₀,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_div_iff ((map_ne_zero _).mpr (sub_ne_zero.mpr off.2))
    (sub_ne_zero.mpr off.2)).mpr
  rw [mul_comm _ (P - center d.R),d.equal_power d.on_circle.1,
    mul_assoc (Complex.I-P),d.equal_power d.on_circle.2.1]
  ring

theorem chart_inverse {x y : ℝ} (eq : d.position y = conj (d.position x)) :
    (d.γ y - center d.R) * conj (d.γ x - center d.R) = (radiusSq d.R : ℂ) := by
  rw [position,position,map_div₀] at eq
  have e := (div_eq_div_iff (d.off _).ne ((map_ne_zero _).mpr (d.off _).ne)).mp eq
  have m : mob d.R (d.γ y) * (P*d.R-center d.R) =
      conj (mob d.R (d.γ x)) * (P-center d.R) := by
    apply mul_right_cancel₀ (d.off d.c).ne
    rw [mul_assoc,mul_comm (P*d.R-center d.R),← d.chart_factor,← mul_assoc,e]
    ring
  rw [mob,mob,map_div₀,div_mul_eq_mul_div,div_mul_eq_mul_div] at m
  have h := (div_eq_div_iff (sub_ne_zero.mpr (d.off y).2)
    ((map_ne_zero _).mpr (sub_ne_zero.mpr (d.off x).2))).mp m
  have v : P*d.R-P ≠ 0 := sub_ne_zero.mpr (fun p =>
    d.ne (mul_left_cancel₀ P_ne (p.trans (mul_one P).symm)))
  have r : (P - center d.R) * conj (P - center d.R) = (radiusSq d.R : ℂ) := by
    rw [Complex.mul_conj,d.on_circle.1]
  have s : (P*d.R - center d.R) * conj (P*d.R - center d.R) = (radiusSq d.R : ℂ) := by
    rw [Complex.mul_conj,d.on_circle.2.1]
  apply mul_left_cancel₀ v
  simp only [map_sub] at h r s ⊢
  linear_combination h + (d.γ y - P) * s - (d.γ y - P*d.R) * r

theorem physical {k : ℤ} {x y : ℝ} (a : d.Inverse k x y) :
    (d.γ y - center d.R) * conj (d.γ x - center d.R) = (radiusSq d.R : ℂ) :=
  d.chart_inverse a.2.1

end Reading
end SquarePeg.Mirror
