import SquarePeg.PocketTransportRecursion

namespace SquarePeg

/-! Scalar certificates for the two-center contact test, radius-band
reconstruction and radial-wall packing. The contact degree, crossing
topology and extraction hypotheses are paper-level, not formalized. -/

noncomputable def twoCenterDet (e : ℝ) : ℝ :=
  (-e/2)*((-e)*(1-3*e/2)-(1-e/2)*(1-2*e)) -
  (1-e)*((1-e/2)*(1-3*e/2)-(1-e/2)*(1-e)) +
  (1-e)*((1-e/2)*(1-2*e)-(-e)*(1-e))

theorem twoCenter_det (e : ℝ) :
    twoCenterDet e = 1-3*e/2 := by
  unfold twoCenterDet
  ring

theorem twoCenter_det_lower (e : ℝ) (he : e ≤ 1/20) :
    9/10 < twoCenterDet e := by
  rw [twoCenter_det]
  linarith

theorem twoCenter_four_det (e a : ℝ) (he : e ≤ 1/20)
    (ha : a ≠ 0) : a*twoCenterDet e ≠ 0 := by
  exact mul_ne_zero ha (ne_of_gt (by
    have h := twoCenter_det_lower e he
    linarith : 0 < twoCenterDet e))

theorem twoCenter_reference_square (r e : ℝ) :
    (-r*e)^2+(r*e/2)^2 = 5*r^2*e^2/4 ∧
    (-r*e/2)^2+(-r*e)^2 = 5*r^2*e^2/4 ∧
    (-r*e)*(-r*e/2)+(r*e/2)*(-r*e)=0 := by
  constructor
  · ring
  constructor <;> ring

theorem twoCenter_radial_inner_margin (A B r e d : ℝ)
    (he : 0 ≤ e) (hA : A+d ≤ r) (hd : 0 < d)
    (hr : r ≤ B) (h : 2*e*B ≤ d/2) :
    A+d/2 ≤ r*(1-2*e) := by
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*e by positivity)
  nlinarith only [hm,hA,h]

theorem twoCenter_radial_outer_margin (B r e : ℝ)
    (hB : 0 < B) (he : 0 < e) (he' : e ≤ 1/20)
    (hr : r ≤ B) :
    r*(1-e/3) ≤ B-e*B/3 := by
  have hm := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 1-e/3 by linarith)
  nlinarith only [hm]

theorem twoCenter_scale_contact (a h b y f : ℝ)
    (ha : a ≠ 0) (hf : a*h+b*y=f) :
    h=(f-b*y)/a := by
  apply (eq_div_iff ha).2
  nlinarith only [hf]

theorem twoCenter_balance (a b m n p E e : ℝ)
    (hm : |m-b| ≤ E+e) (hn : |n-b| ≤ E+e)
    (hp : |p-a| ≤ 2*e) :
    |m+n-p-(2*b-a)| ≤ 2*E+4*e := by
  rcases abs_le.mp hm with ⟨hm1,hm2⟩
  rcases abs_le.mp hn with ⟨hn1,hn2⟩
  rcases abs_le.mp hp with ⟨hp1,hp2⟩
  apply abs_le.mpr
  constructor <;> linarith

theorem twoCenter_band_error_ratio (e d t E : ℝ)
    (hd : 0 < d) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hE : E ≤ 6*t*e) :
    E*d ≤ 6*e*(t*d) := by
  have hm := mul_le_mul_of_nonneg_right hE hd.le
  nlinarith only [hm]

theorem twoCenter_wall_box_bound (x y a b u v : ℝ)
    (hx : |x-a| ≤ u) (hy : |y-b| ≤ v) :
    (x-a)^2+(y-b)^2 ≤ u^2+v^2 := by
  have h1 : (x-a)^2 ≤ u^2 := by
    have hu : 0 ≤ u := le_trans (abs_nonneg _) hx
    rcases abs_le.mp hx with ⟨hl,hh⟩
    have hm := mul_nonneg (show 0 ≤ u-(x-a) by linarith)
      (show 0 ≤ u+(x-a) by linarith)
    nlinarith only [hm]
  have h2 : (y-b)^2 ≤ v^2 := by
    rcases abs_le.mp hy with ⟨hl,hh⟩
    have hm := mul_nonneg (show 0 ≤ v-(y-b) by linarith)
      (show 0 ≤ v+(y-b) by linarith)
    nlinarith only [hm]
  linarith

end SquarePeg
