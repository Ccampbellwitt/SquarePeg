import SquarePeg.OverlapWindingReciprocity

namespace SquarePeg

/-! Algebraic support for radial slits, radial deficit, centered-chord
balance and the four-equation square degree criterion. Relative degree,
continuum arguments and analytic identities are documented separately. -/

noncomputable def squareInterp (t a b : ℝ) : ℝ :=
  (1-t)*min a b+t*max a b

def squareImbalance (a b c d x y : ℝ) : ℝ × ℝ :=
  ((a-c)*x-(b-d)*y,(a-c)*y+(b-d)*x)

theorem global_interp_swap (t a b : ℝ) :
    squareInterp t b a = squareInterp t a b := by
  simp [squareInterp, min_comm, max_comm]

theorem global_interp_equal (t a : ℝ) : squareInterp t a a = a := by
  simp [squareInterp] <;> ring

theorem global_interp_half (a b : ℝ) :
    squareInterp (1/2) a b = (a+b)/2 := by
  rcases le_total a b with h | h
  · simp [squareInterp, min_eq_left h, max_eq_right h] <;> ring
  · simp [squareInterp, min_eq_right h, max_eq_left h] <;> ring

theorem global_interp_zero (t a b : ℝ) (h : a=b)
    (hz : squareInterp t a b=0) : a=0 ∧ b=0 := by
  rw [h, global_interp_equal] at hz
  exact ⟨h.trans hz,hz⟩

theorem global_interp_inside (a b : ℝ) (h : squareInterp 0 a b=0) :
    0 ≤ a ∧ 0 ≤ b := by
  have hm : min a b=0 := by simpa [squareInterp] using h
  constructor
  · rw [← hm]; exact min_le_left a b
  · rw [← hm]; exact min_le_right a b

theorem global_interp_outside (a b : ℝ) (h : squareInterp 1 a b=0) :
    a ≤ 0 ∧ b ≤ 0 := by
  have hm : max a b=0 := by simpa [squareInterp] using h
  constructor
  · rw [← hm]; exact le_max_left a b
  · rw [← hm]; exact le_max_right a b

theorem global_interp_sign (t a b : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < squareInterp t a b := by
  unfold squareInterp
  have hm : 0 < min a b := lt_min ha hb
  have hM : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  by_cases hz : t=0
  · simp [hz, hm]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (le_of_lt hm))
      (mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) hM)

theorem global_interp_negative (t a b : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a < 0) (hb : b < 0) : squareInterp t a b < 0 := by
  unfold squareInterp
  have hm : min a b < 0 := lt_of_le_of_lt (min_le_left a b) ha
  have hM : max a b < 0 := max_lt ha hb
  by_cases hz : t=0
  · simp [hz, hm]
  · exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (le_of_lt hm))
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm hz)) hM)

theorem global_imbalance_rotation (a b c d x y : ℝ) :
    squareImbalance b c d a (-y) x = squareImbalance a b c d x y := by
  apply Prod.ext <;> simp [squareImbalance] <;> ring

theorem global_imbalance_norm (a b c d x y : ℝ) :
    (squareImbalance a b c d x y).1^2 +
      (squareImbalance a b c d x y).2^2 =
      ((a-c)^2+(b-d)^2)*(x^2+y^2) := by
  simp only [squareImbalance]
  ring

theorem global_imbalance_zero (a b c d x y : ℝ)
    (he : x^2+y^2=1) (hv : squareImbalance a b c d x y=(0,0)) :
    a=c ∧ b=d := by
  have hx := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hv
  change (a-c)*x-(b-d)*y=0 at hx
  change (a-c)*y+(b-d)*x=0 at hy
  constructor
  · linear_combination x*hx+y*hy-(a-c)*he
  · linear_combination -y*hx+x*hy-(b-d)*he

/-- The interpolated scalar equations and the label-invariant vector
vanish jointly exactly at four simultaneous zero signed distances. -/
theorem global_four_zero (t a b c d x y : ℝ) (he : x^2+y^2=1) :
    (squareInterp t a c=0 ∧ squareInterp t b d=0 ∧
      squareImbalance a b c d x y=(0,0)) ↔
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  constructor
  · rintro ⟨hP,hQ,hV⟩
    obtain ⟨hac,hbd⟩ := global_imbalance_zero a b c d x y he hV
    obtain ⟨ha,hc⟩ := global_interp_zero t a c hac hP
    obtain ⟨hb,hd⟩ := global_interp_zero t b d hbd hQ
    exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    simp [ha,hb,hc,hd,squareInterp,squareImbalance]

theorem global_sum_diff_zero (a b : ℝ) :
    (a+b=0 ∧ a-b=0) ↔ a=0 ∧ b=0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem global_inward_homotopy (a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < (1-t)*a+t*b := by
  by_cases hz : t=0
  · simpa [hz] using ha
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (le_of_lt ha))
      (mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) hb)

theorem global_linear_distance_vector (r nx ny x y : ℝ)
    (he : x^2+y^2=1) :
    squareImbalance (2*r*(nx*x+ny*y))
      (2*r*(-nx*y+ny*x)) 0 0 x y = (2*r*nx,2*r*ny) := by
  apply Prod.ext
  · simp only [squareImbalance]
    linear_combination (2*r*nx)*he
  · simp only [squareImbalance]
    linear_combination (2*r*ny)*he

theorem global_support_radius (r d a b : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ d) (h₂ : b ≤ d) (he : r^2=a^2+b^2) :
    r^2 ≤ 2*d^2 := by
  have hA := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ d+a by linarith)
  have hB := mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ d+b by linarith)
  nlinarith only [hA,hB,he]

theorem global_radial_deficit_decompose (h p q : ℝ) :
    h^2+(h+p+q)^2-2*(h+p)*(h+q)=p^2+q^2 := by ring

theorem global_radial_deficit_bound (h p q a b : ℝ)
    (ha : h^2 ≤ a) (hb : (h+p+q)^2 ≤ b) :
    (p+q)^2/2 ≤ a+b-2*(h+p)*(h+q) := by
  nlinarith [sq_nonneg (p-q)]

theorem global_asymmetry_threshold (D E a P : ℝ)
    (hP : 0 < P) (ha : 0 ≤ a) (hE : a ≤ E)
    (hD : E^2 ≤ 16*P*D) :
    a^2 ≤ 16*P*D := by
  have hh := mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ E+a by linarith)
  nlinarith only [hD,hh]

theorem global_inner_radial_bound (R r s e : ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ e) (hr : R ≤ r) (hs : R ≤ s)
    (h : r^2+s^2 ≤ 2*(R+e)^2) : r ≤ R+2*e := by
  have hS := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+R by linarith)
  by_contra hn
  have hp : R+2*e < r := lt_of_not_ge hn
  have hpos := mul_pos (sub_pos.mpr hp) (show 0 < r+(R+2*e) by linarith)
  nlinarith only [h,hS,hpos,sq_nonneg e]

theorem global_outer_radial_bound (L r s e : ℝ)
    (hL : 0 < L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hs : 0 ≤ s) (hsL : s ≤ L)
    (h : 2*(L-e)^2 ≤ r^2+s^2) :
    L-r ≤ 4*e := by
  have hS := mul_nonneg (sub_nonneg.mpr hsL) (show 0 ≤ L+s by linarith)
  have hR := mul_nonneg hr (sub_nonneg.mpr hrL)
  have hb : L*(L-r) ≤ 4*L*e := by
    nlinarith only [h,hS,hR,sq_nonneg e]
  by_contra hn
  have hp : 4*e < L-r := lt_of_not_ge hn
  have hh := mul_pos hL (sub_pos.mpr hp)
  nlinarith only [hb,hh]

theorem global_slit_budget (g e k : ℝ)
    (hg : 0 < g) (he : e=g/32) (hk : k ≤ 25)
    (h : g ≤ k*e) : False := by
  have he' : 0 ≤ e := by linarith
  have hb := mul_nonneg (sub_nonneg.mpr hk) he'
  nlinarith only [he,hg,h,hb]

theorem global_perpendicular_error (r s : ℝ) :
    ((s-r)/2)^2+((r-s)/2)^2=(s-r)^2/2 := by ring

theorem global_radial_average_moment (a b : ℝ) :
    (a^2+b^2)/2-((a+b)/2)^2=(a-b)^2/4 := by ring

theorem global_rectangle_radius (t : ℝ) :
    ((1-t)^2+(3+t)^2)/4 = 2+(t+1)^2/2 := by ring

theorem global_rectangle_strict (t : ℝ) (ht : -1 < t) :
    2 < 2+(t+1)^2/2 := by
  have h := sq_pos_of_ne_zero (ne_of_gt (show 0 < t+1 by linarith))
  linarith

theorem global_chord_derivative (ux uy wx wy hx hy : ℝ) :
    (ux*wy-uy*wx)*(hx^2+hy^2) -
      (ux*hx+uy*hy)*(hx*wy-hy*wx) =
      (ux*hy-uy*hx)*(hx*wx+hy*wy) := by ring

theorem global_hessian_trace (ux uy wx wy : ℝ) :
    (-uy)*(-wy)+ux*wx=ux*wx+uy*wy := by ring

theorem global_parity_separate : (1+0 : ℕ)%2=1 ∧
    (0+1 : ℕ)%2=1 ∧ (1*0+0*1 : ℕ)=0 := by decide

theorem global_packing_budget (A n w vol V : ℝ)
    (hw : 0 < w) (hv : 0 ≤ vol) (hcover : A ≤ n*w) (hvol : n*vol ≤ V) :
    A*vol ≤ V*w := by
  have h₁ := mul_le_mul_of_nonneg_right hcover hv
  have h₂ := mul_le_mul_of_nonneg_right hvol (le_of_lt hw)
  nlinarith only [h₁,h₂]

end SquarePeg
