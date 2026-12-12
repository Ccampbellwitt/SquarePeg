import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SquarePeg

/-! For A = r, B = r+x-iy, D = r+y+ix, C = r+x+y+i(x-y),
compute the imaginary and real parts of B D conjugate(C) in real coordinates.
The final estimates concern the phase tangent only. -/

theorem oblique_radius_sum (r x y : ℝ) :
    (r+x)^2+y^2 + ((r+y)^2+x^2) = r^2 + ((r+x+y)^2+(x-y)^2) := by ring

theorem oblique_im (r x y : ℝ) :
    ((r+x)*x-y*(r+y))*(r+x+y) - ((r+x)*(r+y)+y*x)*(x-y) =
      (x-y)*(r*(x+y)+x^2+y^2) := by ring

theorem oblique_re (r x y : ℝ) :
    ((r+x)*(r+y)+y*x)*(r+x+y) + ((r+x)*x-y*(r+y))*(x-y) =
      (r+x+y)*(r^2+(r*(x+y)+x^2+y^2)) := by ring

noncomputable def obliquePhaseTan (r x y : ℝ) : ℝ :=
  (x-y)*(r*(x+y)+x^2+y^2) / ((r+x+y)*(r^2+(r*(x+y)+x^2+y^2)))

theorem oblique_phase_bound (r x y : ℝ) (hr : 0 < r) (hy : 0 < y) (hyx : y < x) :
    0 < obliquePhaseTan r x y ∧ obliquePhaseTan r x y ≤ x^2/r^2 := by
  have hx := hy.trans hyx
  have hd := sub_pos.mpr hyx
  have hs := add_pos (add_pos hr hx) hy
  let p := r*(x+y)+x^2+y^2
  have hp : 0 < p :=
    add_pos (add_pos (mul_pos hr (add_pos hx hy)) (pow_pos hx 2)) (pow_pos hy 2)
  have hr2 := pow_pos hr 2
  have hden := mul_pos hs (add_pos hr2 hp)
  refine ⟨div_pos (mul_pos hd hp) hden, (div_le_div_iff₀ hden hr2).2 ?_⟩
  have h : p ≤ (x+y)*(r+x+y) := by
    unfold p
    nlinarith only [mul_pos hx hy]
  calc
    (x-y)*p*r^2 ≤ (x-y)*((x+y)*(r+x+y))*r^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hd.le) hr2.le
    _ = (x^2-y^2)*((r+x+y)*r^2) := by ring
    _ ≤ x^2*((r+x+y)*r^2) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg y)) (mul_pos hs hr2).le
    _ ≤ x^2*((r+x+y)*(r^2+p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) hs.le) (sq_nonneg x)

theorem oblique_phase_bound_swapped (r x y : ℝ) (hr : 0 < r) (hx : 0 < x) (hxy : x < y) :
    -(y^2/r^2) ≤ obliquePhaseTan r x y ∧ obliquePhaseTan r x y < 0 := by
  have h : obliquePhaseTan r x y = -obliquePhaseTan r y x := by
    unfold obliquePhaseTan
    rw [← neg_div, ← neg_mul, neg_sub]
    congr 1 <;> ring
  rw [h]
  obtain ⟨ha, hb⟩ := oblique_phase_bound r y x hr hx hxy
  exact ⟨neg_le_neg hb, neg_neg_of_pos ha⟩

end SquarePeg
