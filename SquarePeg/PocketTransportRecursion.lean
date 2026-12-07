import SquarePeg.SpiralFourContactRank

namespace SquarePeg

/-! Scalar certificates for the one-cap graph localization, escape-orbit
recurrence and diagonal-cap cone obstruction. Jordan separation, measure
decomposition and graph flux are paper-level arguments, not formalized here. -/

theorem pocketRecursion_tip_contact (x L h k : ℝ)
    (hk : 0 ≤ k) (hk' : k ≤ 1/4) (hx : x < L)
    (hh : 0 ≤ h) (hd : (1-k^2)*h ≤ 2*k*(L-x)) :
    x+(1+k)*h < L := by
  have hpos : 0 < 1+k := by linarith
  have h1 : (1-k)*((1+k)*h) ≤ 2*k*(L-x) := by
    nlinarith only [hd]
  have h2 : 0 < (1-3*k)*(L-x) := by
    apply mul_pos <;> linarith
  by_contra hn
  have hn' : 0 ≤ (1+k)*h-(L-x) := by linarith
  have hm := mul_nonneg (show 0 ≤ 1-k by linarith) hn'
  nlinarith only [h1,h2,hm]

theorem pocketRecursion_entrance_contact (t w h k : ℝ)
    (hw : 0 < w) (hk : 0 ≤ k) (hk' : k ≤ 1/4)
    (ht : 2*w ≤ t) (hh : 0 ≤ h)
    (hd : (1+2*k-k^2)*h ≤ w+2*k*t) :
    0 < t-(1+k)*h := by
  have hk2 : k^2 ≤ 1/16 := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hk')]
  have ht0 : 0 ≤ t := by linarith
  have hprod := mul_nonneg (show 0 ≤ 1/16-k^2 by linarith) ht0
  have hkw := mul_nonneg (show 0 ≤ 1/4-k by linarith) hw.le
  have hmargin : 0 < (1-3*k^2)*t-(1+k)*w := by
    nlinarith only [hprod,hkw,ht,hw]
  have hden : 0 ≤ 1+2*k-k^2 := by linarith
  by_contra hn
  have hn' : 0 ≤ (1+k)*h-t := by linarith
  have hmul := mul_nonneg hden hn'
  have hmul2 := mul_nonneg (show 0 ≤ 1+k by linarith)
    (sub_nonneg.mpr hd)
  nlinarith only [hmul,hmul2,hmargin]

theorem pocketRecursion_width_squared (H w F : ℝ)
    (hl : (8/25)*H^2 ≤ F) (hu : F ≤ (32/7)*w^2) :
    7*H^2 ≤ 100*w^2 := by linarith

theorem pocketRecursion_shear_inverse (x y : ℝ) :
    (x+y)-y=x := by ring

theorem pocketRecursion_orbit_weight (x y L n : ℝ)
    (hx : 0 ≤ x) (hy : 0 < y) (h : x+n*y ≤ L) :
    (n+1)*y ≤ L+y := by nlinarith only [hx,h]

theorem pocketRecursion_area_density (A D L M S : ℝ)
    (hD : 0 < D) (hL : 0 < L) (hLD : L ≤ D) (hS : 0 ≤ S)
    (hm : A^2 ≤ 2*L*M) (hM : M ≤ 2*D*S) :
    A^2 ≤ 4*D^2*S := by
  have h1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hLD (show 0 ≤ 4*D*S by positivity)
  nlinarith only [hm,h1,h2]

theorem pocketRecursion_quadratic_cap (A D S K W : ℝ)
    (hD : 0 ≤ D) (h : A^2 ≤ 4*D^2*S)
    (hc : S ≤ K*W^2) :
    A^2 ≤ 4*D^2*K*W^2 := by
  have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*D^2 by positivity)
  nlinarith only [h,h1]

-- u is the signed normal coordinate to the diagonal; v is the
-- cap-parallel coordinate, scaled by sqrt(2): u=y-x, v=x+y.
theorem pocketRecursion_cone_height (x y w k : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hk : 0 ≤ k) (hk' : k ≤ 1/4)
    (hc : x+y ≤ 2*w+k*|y-x|) :
    3*y ≤ 8*w := by
  have habs : |y-x| ≤ x+y := by
    apply abs_le.mpr
    constructor <;> linarith
  have h1 := mul_le_mul_of_nonneg_left habs hk
  have h2 := mul_le_mul_of_nonneg_right hk' (show 0 ≤ x+y by linarith)
  linarith

theorem pocketRecursion_parallel_overshoot (x y w e : ℝ)
    (hx : 0 ≤ x) (hc : x+y ≤ 2*w+e) : y ≤ 2*w+e := by linarith

end SquarePeg
