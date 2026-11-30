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


namespace SquarePeg

/-- Scalar second-contact defect at the prescribed first-contact width. -/
def localContactDefect (f g : ℝ → ℝ) (a L : ℝ) : ℝ :=
  f (a+L)-L-g (a+L+f (a+L)-f a)

/-- Centered coordinates put the variable-width tube into a fixed box. -/
def centeredCuspResidual (f g L : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  cuspResidualHomotopy f g z.1 (L z.1) (L z.1+z.2.1)
    z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem centered_cusp_residual_continuous (f g L : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hL : Continuous L) :
    Continuous (centeredCuspResidual f g L) := by
  unfold centeredCuspResidual cuspResidualHomotopy
  fun_prop

/-- No zeros on any of the eight faces of the centered configuration box. -/
theorem cusp_homotopy_boundary_nonzero (f g L : ℝ → ℝ)
    (A B a w u v t e eta : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hfix : contactOperator f g a (L a)=L a)
    (hA : 0 < localContactDefect f g A (L A))
    (hB : 0 < localContactDefect f g B (L B))
    (heta : 0 < eta)
    (hb : a=A ∨ a=B ∨ |w|=eta ∨ |u|=eta ∨ |v|=eta) :
    centeredCuspResidual f g L (a,w,u,v,t) ≠ (0,0,0,0) := by
  intro hz
  change cuspResidualHomotopy f g a (L a) (L a+w) u v t = (0,0,0,0) at hz
  obtain ⟨hu,hv,hw,hd⟩ :=
    (cusp_residual_homotopy_zero f g a (L a) (L a+w) u v t e
      he he1 ht ht1 hf hg hfix).mp hz
  have hw0 : w=0 := by linarith only [hw]
  change localContactDefect f g a (L a)=0 at hd
  rcases hb with h | h | h | h | h
  · rw [h] at hd
    linarith only [hA,hd]
  · rw [h] at hd
    linarith only [hB,hd]
  · rw [hw0,abs_zero] at h
    linarith only [h,heta]
  · rw [hu,abs_zero] at h
    linarith only [h,heta]
  · rw [hv,abs_zero] at h
    linarith only [h,heta]

/-- Second leg: interpolate the reduced scalar defect to the negative constant. -/
def cuspScalarDeformation (D : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (z.2.2.1,z.2.2.2.1,z.2.1,-((1-z.2.2.2.2)*D z.1+z.2.2.2.2))

theorem cusp_scalar_deformation_continuous (D : ℝ → ℝ) (hD : Continuous D) :
    Continuous (cuspScalarDeformation D) := by
  unfold cuspScalarDeformation
  fun_prop

theorem cusp_homotopy_endpoint (f g L : ℝ → ℝ) (a w u v : ℝ) :
    centeredCuspResidual f g L (a,w,u,v,1) =
      cuspScalarDeformation (fun x => localContactDefect f g x (L x)) (a,w,u,v,0) := by
  simp [centeredCuspResidual,cuspResidualHomotopy,cuspScalarDeformation,
    localContactDefect]
  <;> ring

theorem cusp_scalar_boundary_nonzero (D : ℝ → ℝ) (A B a w u v t eta : ℝ)
    (hA : 0 < D A) (hB : 0 < D B) (heta : 0 < eta)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hb : a=A ∨ a=B ∨ |w|=eta ∨ |u|=eta ∨ |v|=eta) :
    cuspScalarDeformation D (a,w,u,v,t) ≠ (0,0,0,0) := by
  intro hz
  simp only [cuspScalarDeformation, Prod.mk.injEq] at hz
  obtain ⟨hu,hv,hw,hd⟩ := hz
  rcases hb with h | h | h | h | h
  · rw [h] at hd
    have hh := polygon_parity_interp_positive (D A) 1 t hA (by norm_num) ht ht1
    linarith only [hh,hd]
  · rw [h] at hd
    have hh := polygon_parity_interp_positive (D B) 1 t hB (by norm_num) ht ht1
    linarith only [hh,hd]
  · rw [hw,abs_zero] at h
    linarith only [h,heta]
  · rw [hu,abs_zero] at h
    linarith only [h,heta]
  · rw [hv,abs_zero] at h
    linarith only [h,heta]

theorem cusp_scalar_final_nonzero (D : ℝ → ℝ) (a w u v : ℝ) :
    cuspScalarDeformation D (a,w,u,v,1) ≠ (0,0,0,0) := by
  simp [cuspScalarDeformation]

end SquarePeg


namespace SquarePeg

/-- Second-contact defect for a horizontal upper branch and positive gap h. -/
theorem horizontal_gap_contact (h : ℝ → ℝ) (a : ℝ) :
    contactOperator (fun _ => 0) (fun x => -h x) a (h a)=h a ∧
      localContactDefect (fun _ => 0) (fun x => -h x) a (h a)=
        h (a+h a)-h a := by
  simp [contactOperator,localContactDefect]
  <;> ring

/-- For two e-Lipschitz graphs the gap increment controls the defect
up to the second-order horizontal shift error. -/
theorem contact_defect_gap_error (f g : ℝ → ℝ) (a l e : ℝ)
    (he : 0 ≤ e) (hl : 0 ≤ l)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hfix : contactOperator f g a l=l) :
    |localContactDefect f g a l -
      ((f (a+l)-g (a+l))-(f a-g a))| ≤ 2*e^2*l := by
  let q := f (a+l)-f a
  have hq : |q| ≤ e*l := by
    dsimp [q]
    simpa only [show a+l-a=l by ring,abs_of_nonneg hl] using hf (a+l) a
  have h1 : |g (a+l)-g (a+l+q)| ≤ e*|q| := by
    simpa only [show a+l-(a+l+q) = -q by ring,abs_neg] using hg (a+l) (a+l+q)
  have h2 : |g (a+q)-g a| ≤ e*|q| := by
    simpa only [show a+q-a=q by ring] using hg (a+q) a
  have h3 := mul_le_mul_of_nonneg_left hq he
  have hfix' : f a-g (a+q)=l := by
    unfold contactOperator at hfix
    dsimp [q]
    convert hfix using 2 <;> ring
  have hEq : localContactDefect f g a l-
      ((f (a+l)-g (a+l))-(f a-g a)) =
        (g (a+l)-g (a+l+q))+(g (a+q)-g a) := by
    unfold localContactDefect
    rw [show a+l+f (a+l)-f a=a+l+q by dsimp [q]; ring]
    linarith only [hfix']
  rw [hEq]
  nlinarith only [abs_add (g (a+l)-g (a+l+q)) (g (a+q)-g a),h1,h2,h3]

/-- A parabolic gap can carry a single crossing even at arbitrarily
small positive curvature. -/
theorem parabolic_gap_defect (e a : ℝ) :
    localContactDefect (fun _ => 0) (fun x => -(1+e*x^2)) a (1+e*a^2)=
      e*(1+e*a^2)*(2*a+1+e*a^2) := by
  unfold localContactDefect
  simp <;> ring

theorem parabolic_gap_endpoint_signs (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    localContactDefect (fun _ => 0) (fun x => -(1+e*x^2)) (-1) (1+e*(-1)^2)<0 ∧
    0<localContactDefect (fun _ => 0) (fun x => -(1+e*x^2)) 0 (1+e*0^2) := by
  rw [parabolic_gap_defect,parabolic_gap_defect]
  constructor
  · have hp : 0 < e*(1+e*(-1)^2) := by positivity
    exact mul_neg_of_pos_of_neg hp (by nlinarith)
  · simpa using he

theorem parabolic_gap_unique_crossing (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∃! a : ℝ, a ∈ Set.Icc (-1) 0 ∧ 2*a+1+e*a^2=0 := by
  let F : ℝ → ℝ := fun a => 2*a+1+e*a^2
  have hF : Continuous F := by unfold F; fun_prop
  have hz : (0:ℝ) ∈ Set.Icc (F (-1)) (F 0) := by
    constructor <;> dsimp [F] <;> nlinarith
  obtain ⟨a,ha,haz⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num)
    hF.continuousOn hz
  refine ⟨a,⟨ha,haz⟩,?_⟩
  intro b hb
  have hf : (b-a)*(2+e*(a+b))=0 := by
    have h1 := hb.2
    change 2*a+1+e*a^2=0 at haz
    linear_combination h1-haz
  have hpos : 0 < 2+e*(a+b) := by
    have hm := mul_nonneg he.le (show 0 ≤ a+b+2 by linarith [ha.1,hb.1.1])
    nlinarith only [hm,he1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hpos))

end SquarePeg
