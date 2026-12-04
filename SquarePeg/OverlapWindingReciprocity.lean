import SquarePeg.WeightedContinuationArea

open scoped BigOperators

namespace SquarePeg

/-! Algebraic support for the signed overlap and reciprocity argument.
Analytic area formulas, distributions, PDE, and shape derivatives are
paper-level in the accompanying note. -/

def overlapDot (a b : ℝ × ℝ) : ℝ := a.1*b.1+a.2*b.2

noncomputable def overlapP (a : ℝ × ℝ) : ℝ × ℝ :=
  ((a.1+a.2)/2,(a.2-a.1)/2)

noncomputable def overlapQ (a : ℝ × ℝ) : ℝ × ℝ :=
  ((a.1-a.2)/2,(a.2+a.1)/2)

theorem overlap_jacobian_c (a b : ℝ × ℝ) :
    contactDet (overlapP a) (overlapQ b) = overlapDot a b/2 := by
  simp only [contactDet, overlapP, overlapQ, overlapDot]
  ring

theorem overlap_jacobian_d (a b : ℝ × ℝ) :
    contactDet (overlapQ a) (overlapP b) = -overlapDot a b/2 := by
  simp only [contactDet, overlapP, overlapQ, overlapDot]
  ring

theorem overlap_jacobian_cancel (a b : ℝ × ℝ) :
    contactDet (overlapP a) (overlapQ b) +
      contactDet (overlapQ a) (overlapP b) = 0 := by
  rw [overlap_jacobian_c, overlap_jacobian_d]
  ring

theorem overlap_pq_adjoint (a b : ℝ × ℝ) :
    overlapDot (overlapP a) b = overlapDot a (overlapQ b) := by
  simp only [overlapDot, overlapP, overlapQ]
  ring

theorem overlap_green_mixed (a b : ℝ × ℝ) :
    overlapDot (overlapP a) (overlapP b) +
      overlapDot (overlapQ a) (overlapQ b) = overlapDot a b := by
  simp only [overlapDot, overlapP, overlapQ]
  ring

theorem overlap_green_skew (hxx hxy hyy : ℝ) :
    (hxx+hxy-hxy-hyy)/4 + (-hxx+hxy-hxy+hyy)/4 = 0 := by ring

/-- Frobenius contraction of a symmetric Hessian with the two pure
square-completion coefficient blocks vanishes. -/
theorem overlap_hessian_cancel (hxx hxy hyy : ℝ) :
    ((hxx+hxy)-(hxy+hyy))/4 +
      ((hyy+hxy)-(hxy+hxx))/4 = 0 := by ring

theorem overlap_completion_norm (a b : ℝ × ℝ) :
    overlapDot (contactC a b) (contactC a b) +
      overlapDot (contactD a b) (contactD a b) =
      overlapDot a a + overlapDot b b := by
  simp only [overlapDot, contactC, contactD]
  ring

theorem overlap_center_change (mx my vx vy : ℝ) :
    contactC (mx-vy,my+vx) (mx+vy,my-vx) = (mx+vx,my+vy) ∧
      contactD (mx-vy,my+vx) (mx+vy,my-vx) = (mx-vx,my-vy) := by
  constructor <;> apply Prod.ext <;> simp [contactC, contactD] <;> ring

theorem overlap_wave_symbol (mx my vx vy : ℝ) :
    ((mx+vx)/2)*((mx-vx)/2)+((my+vy)/2)*((my-vy)/2) =
      (mx^2+my^2-vx^2-vy^2)/4 := by ring

theorem overlap_green_volume_factor (x : ℝ) :
    4*(-(1/2:ℝ))*(x/4) = -x/2 := by ring

theorem overlap_product_difference (a b c d : ℝ) :
    a*b-c*d = (a-c)*b+c*(b-d) := by ring

theorem overlap_triple_difference (a b c x y z : ℝ) :
    a*b*c-x*y*z = (a-x)*b*c+x*(b-y)*c+x*y*(c-z) := by ring

theorem overlap_four_difference (a b c d w x y z : ℝ) :
    a*b*c*d-w*x*y*z =
      (a-w)*b*c*d+w*(b-x)*c*d+w*x*(c-y)*d+w*x*y*(d-z) := by ring

theorem overlap_indicator_split (a b c : ℝ) :
    a*b*c+a*b*(1-c)=a*b := by ring

theorem overlap_four_split (a b c d : ℝ) :
    a*b*c*d+a*b*c*(1-d)=a*b*c := by ring

theorem overlap_reciprocal_scale (l x y : ℝ) (hl : l ≠ 0) :
    ((-(l*y))/l,l*x/l)=(-y,x) := by
  apply Prod.ext <;> simp <;> field_simp [hl] <;> ring

theorem overlap_scale_density (l s : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) :
    l^2/(l*s)^2=1/s^2  := by
  field_simp [hl, hs] <;> ring

theorem overlap_symmetric_shell (p q t B : ℝ)
    (ht : t ≠ 0) (h : p-q= -t*B) :
    (p-q)/(2*t) = -B/2 := by
  rw [h]
  field_simp [ht] <;> ring

theorem overlap_split_derivative (B3 B4 L M S : ℝ)
    (hL : L= -B4/2) (hS : S=B3/2+L+M) :
    S=(B3-B4)/2+M := by linarith

theorem overlap_positive_shell (B p R r : ℝ)
    (hp : 0 < p) (hr : r < R) (hB : 2*p^2*(R-r)^2 ≤ B) :
    -B/2 < 0 := by
  have h₁ : 0 < p^2 := sq_pos_of_ne_zero (ne_of_gt hp)
  have h₂ : 0 < (R-r)^2 := sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr hr))
  have h₃ := mul_pos h₁ h₂
  nlinarith only [hB,h₃]

theorem overlap_collar_bound (M V e : ℝ)
    (hM : 0 ≤ M) (hV : V ≤ e) : M*V ≤ M*e :=
  mul_le_mul_of_nonneg_left hV hM

theorem overlap_cutoff_clearance (u v g : ℝ)
    (hg : 0 < g) (h : g ≤ max u v) (hv : v < g/3) :
    g ≤ u := by
  by_contra hn
  have hu : u < g := lt_of_not_ge hn
  have hv' : v < g := by linarith
  exact (not_lt_of_ge h) (max_lt hu hv')

theorem overlap_winding_balance (p n : ℝ) (h : p-n=0) : p=n := by linarith

end SquarePeg
