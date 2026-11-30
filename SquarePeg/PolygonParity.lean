import SquarePeg.ContactExistence
namespace SquarePeg

theorem polygon_parity_triangle_det (k : ℝ) :
    (-1 : ℝ)*(-1-k) + k = 1+2*k := by ring

theorem polygon_parity_triangle_contact (a s k : ℝ)
    (h₁ : a=k*s) (h₂ : a+s+k*s=1) :
    (1+2*k)*s=1 := by nlinarith

theorem polygon_parity_triangle_unique (s t k : ℝ)
    (hk : 0 < 1+2*k)
    (hs : (1+2*k)*s=1) (ht : (1+2*k)*t=1) :
    s=t := by
  apply mul_left_cancel₀ (ne_of_gt hk)
  linarith

theorem polygon_parity_contact_monotone (x y e k : ℝ)
    (h : x < y) (he : 0 < 1-e^2)
    (hk : (1-e^2)*(y-x) ≤ k) : 0 < k := by
  exact lt_of_lt_of_le (mul_pos he (sub_pos.mpr h)) hk

theorem polygon_parity_interp_positive (x y t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < (1-t)*x+t*y := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h, hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hx.le) (mul_pos h hy)

theorem polygon_parity_interp_error (t : ℝ) :
    t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]

theorem polygon_parity_quadratic_zero (l t : ℝ)
    (hl : -1 < l) (hu : l < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 2*l+t*l^2=0) : l=0 := by
  have hp : 0 < 2+t*l := by
    nlinarith [mul_nonneg ht (show 0 ≤ l+1 by linarith)]
  have hz : l*(2+t*l)=0 := by nlinarith
  exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hp)

theorem polygon_parity_three : (3 : ZMod 2)=1 := by decide

end SquarePeg


namespace SquarePeg

/-- Interpolating a contraction residual with its linearization at the
fixed point never creates or destroys zeros. -/
theorem contact_residual_interp_zero (T : ℝ → ℝ) (c l L t : ℝ)
    (hc : c < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hfix : T L=L)
    (hLip : |T l-T L| ≤ c*|l-L|) :
    (1-t)*(l-T l)+t*(l-L)=0 ↔ l=L := by
  constructor
  · intro hz
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hneg : l-T l < 0 := by
        rw [abs_of_neg (sub_neg.mpr h), hfix] at hLip
        have hp := mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)
        linarith only [(abs_le.mp hLip).1,hp]
      have hh := polygon_parity_interp_positive (-(l-T l)) (-(l-L)) t
        (neg_pos.mpr hneg) (by linarith) ht ht1
      linarith only [hh,hz]
    · have hpos : 0 < l-T l := by
        rw [abs_of_pos (sub_pos.mpr h), hfix] at hLip
        have hp := mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)
        linarith only [(abs_le.mp hLip).2,hp]
      have hh := polygon_parity_interp_positive (l-T l) (l-L) t
        hpos (sub_pos.mpr h) ht ht1
      linarith only [hh,hz]
  · intro h
    subst l
    simp [hfix]

/-- Simultaneous elimination of the two horizontal offsets, interpolation of
the first vertical residual, and freezing of the second at the contact width. -/
def cuspResidualHomotopy (f g : ℝ → ℝ) (a L l u v t : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let m := (1-t)*l+t*L
  (u, v,
    (1-t)*(l-f a+g (a+f (a+l)-f a+(1-t)*u))+t*(l-L),
    g (a+m+f (a+m)-f a+(1-t)*v)-f (a+m)+m)

theorem cusp_residual_homotopy_zero (f g : ℝ → ℝ) (a L l u v t e : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hfix : contactOperator f g a L=L) :
    cuspResidualHomotopy f g a L l u v t = (0,0,0,0) ↔
      u=0 ∧ v=0 ∧ l=L ∧ f (a+L)-L-g (a+L+f (a+L)-f a)=0 := by
  have he2 : e*e < 1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hLip := contactOperator_bound f g a l L e e he hf hg
  have hi := contact_residual_interp_zero (contactOperator f g a)
    (e*e) l L t he2 ht ht1 hfix hLip
  have hres : l-f a+g (a+f (a+l)-f a)=l-contactOperator f g a l := by
    unfold contactOperator
    ring
  simp only [cuspResidualHomotopy, Prod.mk.injEq]
  constructor
  · rintro ⟨hu,hv,h3,h4⟩
    have hzero : (1-t)*(l-contactOperator f g a l)+t*(l-L)=0 := by
      simpa only [hu,mul_zero,add_zero,hres] using h3
    have hl := hi.mp hzero
    have hm : (1-t)*l+t*L=L := by rw [hl]; ring
    rw [hm,hv,mul_zero,add_zero] at h4
    exact ⟨hu,hv,hl,by linarith only [h4]⟩
  · rintro ⟨hu,hv,hl,hd⟩
    have hm : (1-t)*l+t*L=L := by rw [hl]; ring
    refine ⟨hu,hv,?_,?_⟩
    · simpa only [hu,mul_zero,add_zero,hres] using hi.mpr hl
    · rw [hm,hv,mul_zero,add_zero]
      linarith only [hd]

end SquarePeg
