import Mathlib

namespace SquarePeg

theorem projection_energy (a b u v : ℝ) (hn : a^2+b^2=1) :
    (a*u+b*v)^2+(-a*v+b*u)^2=u^2+v^2 := by
  calc
    _ = (a^2+b^2)*(u^2+v^2) := by ring
    _ = _ := by rw [hn, one_mul]

theorem strip_radius_bound (A B s e : ℝ)
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (henergy : A^2+B^2=s^2)
    (hp : (A+B)^2 ≤ (2*e)^2)
    (hm : (A-B)^2 ≤ (2*e)^2) :
    s/2 ≤ e := by
  have h : s^2 ≤ (2*e)^2 := by nlinarith
  by_contra hbad
  have hlt : 2*e < s := by linarith
  have hpos : 0 < s+2*e := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

theorem adjacent_collision_energy (a b c d : ℝ) :
    a^2+b^2+c^2+d^2=(a-c)^2+(b-d)^2+2*(a*c+b*d) := by ring

theorem collision_residual_bound (R : ℝ)
    (hR : 0 ≤ R) (h : 1 ≤ R^2+2*R) :
    Real.sqrt 2 - 1 ≤ R := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra hn
  have hl : R+1 < Real.sqrt 2 := by linarith
  have hp : 0 < Real.sqrt 2 + (R+1) := by linarith
  nlinarith [mul_pos (sub_pos.mpr hl) hp]

theorem linear_square_coordinates
    (x0 y0 x1 y1 x2 y2 x3 y3 : ℝ)
    (h1 : x2-x1+(y1-y0)=0)
    (h2 : y2-y1-(x1-x0)=0)
    (h3 : x3-x0+(y1-y0)=0)
    (h4 : y3-y0-(x1-x0)=0) :
    x2=x1-(y1-y0) ∧ y2=y1+(x1-x0) ∧
    x3=x0-(y1-y0) ∧ y3=y0+(x1-x0) := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cyclic_midpoint_sign (p q r z : ℝ) :
    q+z-r-p = -(p+r-q-z) := by ring

theorem cyclic_diagonal_energy_sign (p q r z : ℝ) :
    (q-z)^2-(r-p)^2 = -((p-r)^2-(q-z)^2) := by ring

theorem cyclic_dot_sign (p q r z : ℝ) :
    (q-z)*(r-p) = -((p-r)*(q-z)) := by ring

end SquarePeg


namespace SquarePeg

/-- The complex diagonal factorization, written as a squared-distance
identity. The two factors measure the two possible quarter turns. -/
theorem diagonal_rotation_error_product (a b c d : ℝ) :
    ((c+b)^2+(d-a)^2)*((c-b)^2+(d+a)^2) =
      ((a^2+b^2)-(c^2+d^2))^2+4*(a*c+b*d)^2 := by
  ring

/-- If one diagonal has squared length at least 1/4, small normalized
length and dot errors imply proximity to one of its quarter turns.
The squared error bound is 20 times the squared residual tolerance. -/
theorem normalized_diagonal_rotation_bound (a b c d e : ℝ)
    (he : 0 ≤ e) (ha : 1/4 ≤ a^2+b^2)
    (hE : |(a^2+b^2)-(c^2+d^2)| ≤ e)
    (hO : |a*c+b*d| ≤ e) :
    min ((c+b)^2+(d-a)^2) ((c-b)^2+(d+a)^2) ≤ 20*e^2 := by
  let P := (c+b)^2+(d-a)^2
  let Q := (c-b)^2+(d+a)^2
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hq : 0 ≤ Q := by dsimp [Q]; positivity
  have hsum : P+Q=2*(a^2+b^2+c^2+d^2) := by dsimp [P,Q]; ring
  obtain ⟨hEl,hEu⟩ := abs_le.mp hE
  obtain ⟨hOl,hOu⟩ := abs_le.mp hO
  have hEsq : ((a^2+b^2)-(c^2+d^2))^2 ≤ e^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ e+((a^2+b^2)-(c^2+d^2)) by linarith)
      (show 0 ≤ e-((a^2+b^2)-(c^2+d^2)) by linarith)]
  have hOsq : (a*c+b*d)^2 ≤ e^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ e+(a*c+b*d) by linarith)
      (show 0 ≤ e-(a*c+b*d) by linarith)]
  have hprod : P*Q ≤ 5*e^2 := by
    dsimp [P,Q]
    rw [diagonal_rotation_error_product]
    linarith only [hEsq,hOsq]
  have hsum' : 1/2 ≤ P+Q := by
    rw [hsum]
    nlinarith only [ha,sq_nonneg c,sq_nonneg d]
  have aux (p q : ℝ) (hp : 0 ≤ p) (h : p ≤ q)
      (hs : 1/2 ≤ p+q) (hm : p*q ≤ 5*e^2) : p ≤ 20*e^2 := by
    have hbig : 1/4 ≤ q := by linarith only [h,hs]
    have hmul := mul_le_mul_of_nonneg_left hbig hp
    nlinarith only [hmul,hm]
  change min P Q ≤ 20*e^2
  rcases le_total P Q with h | h
  · rw [min_eq_left h]
    exact aux P Q hp h hsum' hprod
  · rw [min_eq_right h]
    exact aux Q P hq h (by simpa only [add_comm Q P] using hsum')
      (by simpa only [mul_comm Q P] using hprod)

/-- A unit diameter and a small midpoint and length residual force
both diagonal norms away from zero. The diameter triangle inequality
supplies the max-norm hypothesis in the geometric application. -/
theorem normalized_diagonal_norm_lower (a b e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (he8 : e ≤ 1/8)
    (hmax : 1 ≤ max a b+e/2) (hE : |a^2-b^2| ≤ e) :
    1/2 ≤ a ∧ 1/2 ≤ b := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hE
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hbig : 1 ≤ x+e/2) (hdiff : x^2-y^2 ≤ e) : 1/2 ≤ y := by
    by_contra! h
    have hx' : 3/4 ≤ x := by linarith only [hbig,he8]
    have hs := mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x+3/4 by linarith)
    have ht := mul_nonneg (show 0 ≤ 1/2-y by linarith) (show 0 ≤ 1/2+y by linarith)
    nlinarith only [hs,ht,hdiff,he8]
  rcases le_total a b with h | h
  · rw [max_eq_right h] at hmax
    exact ⟨aux b a hb ha hmax (by linarith only [hlo]),by linarith only [hmax,he8]⟩
  · rw [max_eq_left h] at hmax
    exact ⟨by linarith only [hmax,he8],aux a b ha hb hmax hhi⟩

end SquarePeg


namespace SquarePeg

/-- A finite family of disjoint corridors with total area at most A
has a member of area at most 2A divided by the family size.
The factor two avoids using an exact minimizer. -/
theorem winding_corridor_area_pigeonhole (n : ℕ) (A : ℝ) (w : ℕ → ℝ)
    (hn : 0 < n) (hA : 0 < A)
    (hs : (∑ i ∈ Finset.range n, w i) ≤ A) :
    ∃ i < n, w i ≤ 2*A/(n:ℝ) := by
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : (∑ i ∈ Finset.range n, 2*A/(n:ℝ)) ≤
      ∑ i ∈ Finset.range n, w i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (h i (Finset.mem_range.mp hi)).le
  have he : (∑ i ∈ Finset.range n, 2*A/(n:ℝ)) = 2*A := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [ne_of_gt hn']
  rw [he] at hb
  linarith only [hb,hs,hA]

/-- The weighted radial measure controls the squared width of any
radial interval, even when the interval approaches the center. -/
theorem winding_corridor_radial_width (u v W : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hW : v^2-u^2 ≤ 2*W) :
    (v-u)^2 ≤ 2*W := by
  have h := mul_nonneg hu (sub_nonneg.mpr huv)
  nlinarith only [h,hW]

/-- Away from the polar center the weighted measure gives a linear
rather than square-root bound on the radial interval width. -/
theorem winding_corridor_radial_width_away (u v r W : ℝ)
    (hr : 0 < r) (hru : r ≤ u) (huv : u ≤ v)
    (hW : v^2-u^2 ≤ 2*W) :
    v-u ≤ W/r := by
  apply (le_div_iff₀ hr).2
  have h := mul_nonneg (sub_nonneg.mpr huv)
    (show 0 ≤ v+u-2*r by linarith)
  nlinarith only [h,hW]

end SquarePeg


namespace SquarePeg

/-- A two-sided bound on a normalized family follows by iterating
a dyadic upper doubling inequality in both directions. -/
theorem spiral_doubling_iterate (v : ℕ → ℝ) (C : ℝ)
    (hC : 1 ≤ C) (h : ∀ n, v (n+1) ≤ C*v n) (n : ℕ) :
    v n ≤ C^n*v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      v (n+1) ≤ C*v n := h n
      _ ≤ C*(C^n*v 0) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = C^(n+1)*v 0 := by rw [pow_succ]; ring

theorem spiral_doubling_lower_iterate (v : ℕ → ℝ) (C : ℝ)
    (hC : 1 ≤ C) (h : ∀ n, v n ≤ C*v (n+1)) (n : ℕ) :
    v 0 ≤ C^n*v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      v 0 ≤ C^n*v n := ih
      _ ≤ C^n*(C*v (n+1)) :=
        mul_le_mul_of_nonneg_left (h n) (pow_nonneg (by linarith) _)
      _ = C^(n+1)*v (n+1) := by rw [pow_succ]; ring

/-- The elementary normalized record inequality. The exponents
are supplied as positive weights by the geometric argument. -/
theorem spiral_record_ratio (a b p q : ℝ)
    (hb : 0 < b) (hp : 0 < p)
    (h : p*a ≤ q*b) :
    a/b ≤ q/p := by
  apply (div_le_div_iff₀ hb hp).2
  nlinarith only [h]

/-- A positive, decreasing convex profile with two equal samples
must be constant to their right if the three-point secant inequality
and monotonicity hold. -/
theorem spiral_convex_plateau (x y z a b c : ℝ)
    (hxy : x < y) (hyz : y < z)
    (hab : a=b) (hbc : c ≤ b)
    (hconv : (b-a)*(z-y) ≤ (c-b)*(y-x)) :
    c=b := by
  by_contra hn
  have hc : c < b := lt_of_le_of_ne hbc hn
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sub_pos.mpr hxy)
  rw [hab,sub_self,zero_mul] at hconv
  linarith only [hconv,hneg]

end SquarePeg


namespace SquarePeg

/-- First harmonic is invertible for all positive radial powers. -/
theorem quarter_phase_first_harmonic_kernel (p b x y : ℝ)
    (hp : 0 < p)
    (hx : -2*p*x+b*y=0) (hy : -b*x-2*p*y=0) :
    x=0 ∧ y=0 := by
  have hd : 0 < 4*p^2+b^2 := by
    nlinarith only [sq_pos_of_pos hp,sq_nonneg b]
  have hxp : (4*p^2+b^2)*x=0 := by
    calc
      (4*p^2+b^2)*x = (-2*p)*(-2*p*x+b*y)-b*(-b*x-2*p*y) := by ring
      _ = 0 := by rw [hx,hy]; ring
  have hx0 : x=0 := (mul_eq_zero.mp hxp).resolve_left (ne_of_gt hd)
  have hyp : p*y=0 := by rw [hx0] at hy; linarith only [hy]
  exact ⟨hx0,(mul_eq_zero.mp hyp).resolve_left (ne_of_gt hp)⟩

/-- A constant quadratic coefficient would force positive
logarithmic-slope derivative, impossible for a periodic slope. -/
theorem quarter_phase_constant_coefficient (p b bp : ℝ)
    (hp : 0 < p)
    (h : p-bp/4=(4*p^2-b^2)/(8*p)) :
    0<bp := by
  have hh : (p-bp/4)*(8*p)=4*p^2-b^2 :=
    (eq_div_iff (show 8*p ≠ 0 by positivity)).1 h
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hp.le hn
  nlinarith only [hh,hm,sq_pos_of_pos hp,sq_nonneg b]

/-- Three distinct slope samples exclude a nonzero quadratic
polynomial vanishing throughout the slope range. -/
theorem quarter_phase_imaginary_coefficient (p R I x y z : ℝ)
    (hp : 0<p) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z)
    (hx : x/2=I*(4*p^2-x^2)+R*4*p*x)
    (hy : y/2=I*(4*p^2-y^2)+R*4*p*y)
    (hz : z/2=I*(4*p^2-z^2)+R*4*p*z) :
    I=0 ∧ R*4*p=1/2 := by
  have h1 : (x-y)*(1/2+I*(x+y)-R*4*p)=0 := by
    linear_combination hx-hy
  have h2 : (y-z)*(1/2+I*(y+z)-R*4*p)=0 := by
    linear_combination hy-hz
  have h3 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h4 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hyz)
  have h5 : I*(x-z)=0 := by linear_combination h3-h4
  have hI : I=0 := (mul_eq_zero.mp h5).resolve_right (sub_ne_zero.mpr hxz)
  exact ⟨hI,by rw [hI] at h3; linarith only [h3]⟩

end SquarePeg


namespace SquarePeg

/-- Three squared-radius samples determine the fourth via opposite
balance, and determine the model mean and independent offsets. -/
theorem plateau_phase_radius_coordinates (a b c : ℝ) :
    let m := (a+c)/2
    let u := (a-c)/2
    let v := b-m
    m+u=a ∧ m+v=b ∧ m-u=c ∧ m-v=a+c-b := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The two affine squared-radius spiral tracks differ by a
half-turn, so equality of radii is impossible at an integer
turn separation. -/
theorem paired_coil_half_turn_separation (a b x y : ℝ) (n : ℤ)
    (hb : b ≠ 0)
    (hr : a-b*x=a-b*y-b*Real.pi)
    (ha : x-y=2*Real.pi*(n:ℝ)) : False := by
  have hz : b*(x-y-Real.pi)=0 := by linarith only [hr]
  have h := (mul_eq_zero.mp hz).resolve_left hb
  have hp : Real.pi*(2*(n:ℝ)-1)=0 := by nlinarith only [h,ha]
  have hn := (mul_eq_zero.mp hp).resolve_left Real.pi_ne_zero
  have hi : (2*n:ℤ)=1 := by exact_mod_cast (show 2*(n:ℝ)=1 by linarith only [hn])
  omega

/-- Signed swept area of an affine squared-radius inward track:
a winding budget N*R²=1 leaves a fixed positive area. -/
theorem paired_coil_area_budget (N R : ℝ)
    (h : N*R^2=1) :
    (2*Real.pi*N)*(R^2+R^2/4)/4=5*Real.pi/8 := by
  calc
    (2*Real.pi*N)*(R^2+R^2/4)/4 = (5*Real.pi/8)*(N*R^2) := by ring
    _ = 5*Real.pi/8 := by rw [h]; ring

end SquarePeg


namespace SquarePeg

/-- Real-coordinate identity underlying the radial flux formula
for the signed-area form on a holomorphic level circle.
The polar Cauchy--Riemann equations give the two angular derivatives. -/
theorem conformal_action_radial_flux (x y xr yr xt yt r : ℝ)
    (hx : xt = -r*yr) (hy : yt = r*xr) :
    (x*yt-y*xt)/2 = r*(2*x*xr+2*y*yr)/4 := by
  rw [hx,hy]
  ring

/-- Adding a uniformly small perturbation and an increment
of a continuous area primitive preserves local action control. -/
theorem conformal_action_decomposition_budget
    (A H M E h m e : ℝ)
    (hA : A=H/4+M+E)
    (hH : |H| ≤ h) (hM : |M| ≤ m) (hE : |E| ≤ e) :
    |A| ≤ h/4+m+e := by
  obtain ⟨hl,hu⟩ := abs_le.mp hH
  obtain ⟨ml,mu⟩ := abs_le.mp hM
  obtain ⟨el,eu⟩ := abs_le.mp hE
  exact abs_le.mpr ⟨by linarith only [hA,hl,ml,el],
    by linarith only [hA,hu,mu,eu]⟩

/-- Conversely, concentration not accounted for by the
area distribution must occur in the harmonic term. -/
theorem conformal_action_harmonic_concentration
    (A H M E c : ℝ) (hc : 0 < c)
    (hA : A=H/4+M+E)
    (ha : c ≤ |A|) (hm : |M| ≤ c/8) (he : |E| ≤ c/8) :
    3*c ≤ |H| := by
  have hb := conformal_action_decomposition_budget A H M E
    |H| (c/8) (c/8) hA (le_refl _) hm he
  linarith only [ha,hb]

end SquarePeg


namespace SquarePeg

/-- The approximate-endpoint loop bounds the excursion by the
two crosscuts and the two connector diameters. If the connector
diameter budget is small relative to the excursion, it is absorbed. -/
theorem dyadic_crosscut_absorb_drift (d L T e : ℝ)
    (h : d ≤ L+T+e) (he : e ≤ d/2) :
    d ≤ 2*(L+T) := by
  linarith only [h,he]

/-- On stable blocks the imbalance is controlled by the two
crosscut energies, with no derivative of the welding involved. -/
theorem dyadic_crosscut_stable_imbalance (D d q L T e : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (h : d ≤ L+T+e) (he : e ≤ d/2)
    (hqL : q ≤ L) (hD : |D| ≤ 2*d*q) :
    |D| ≤ 4*L^2+4*L*T := by
  have hd := dyadic_crosscut_absorb_drift d L T e h he
  have h1 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*q by positivity)
  have h2 := mul_le_mul_of_nonneg_left hqL
    (show 0 ≤ 4*(L+T) by positivity)
  nlinarith only [hD,h1,h2]

/-- If both crosscuts are narrow, their two boundary connector
diameters cannot both be small. -/
theorem dyadic_crosscut_secondary_excursion (d L T e₁ e₂ eps : ℝ)
    (h : d ≤ L+T+e₁+e₂) (hL : L ≤ eps*d) (hT : T ≤ eps*d) :
    (1-2*eps)*d/2 ≤ e₁ ∨ (1-2*eps)*d/2 ≤ e₂ := by
  by_contra hn
  push_neg at hn
  linarith only [h,hL,hT,hn.1,hn.2]

/-- A crosscut whose length is not small relative to the
excursion can be charged to the mixed crosscut energy product. -/
theorem dyadic_crosscut_long_opposite_budget (D d q L T k : ℝ)
    (hk : 0 < k) (hL : 0 ≤ L) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hD : |D| ≤ 2*d*q) (hqL : q ≤ L) (hgap : k*d ≤ T) :
    |D| ≤ 2*L*T/k := by
  apply (le_div_iff₀ hk).2
  have h1 := mul_le_mul_of_nonneg_right hD (le_of_lt hk)
  have h2 := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 2*q by positivity)
  have h3 := mul_le_mul_of_nonneg_right hqL (show 0 ≤ 2*T by positivity)
  nlinarith only [h1,h2,h3]

end SquarePeg


namespace SquarePeg

/-- The four signed contacts are equivalent to their mean,
two opposite differences and alternating contrast. -/
theorem annular_contact_transform_zero (a b c d : ℝ)
    (hm : a+b+c+d=0) (hx : a-c=0) (hy : b-d=0)
    (ha : a-b+c-d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  exact ⟨by linarith only [hm,hx,hy,ha],
    by linarith only [hm,hx,hy,ha],
    by linarith only [hm,hx,hy,ha],
    by linarith only [hm,hx,hy,ha]⟩

/-- If the four radial residuals have the leading mean and
translation terms plus bounded errors, the first three
transformed coordinates remain in the same error budget. -/
theorem annular_contact_normal_budget
    (a b c d x y s e : ℝ)
    (ha : |a-(s+x)| ≤ e) (hb : |b-(s+y)| ≤ e)
    (hc : |c-(s-x)| ≤ e) (hd : |d-(s-y)| ≤ e) :
    |(a+b+c+d)/4-s| ≤ e ∧
      |(a-c)/2-x| ≤ e ∧ |(b-d)/2-y| ≤ e := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  obtain ⟨dl,du⟩ := abs_le.mp hd
  exact ⟨abs_le.mpr ⟨by linarith only [al,bl,cl,dl],
       by linarith only [au,bu,cu,du]⟩,
    abs_le.mpr ⟨by linarith only [al,cu],by linarith only [au,cl]⟩,
    abs_le.mpr ⟨by linarith only [bl,du],by linarith only [bu,dl]⟩⟩

/-- A robust alternating radial contrast determines the sign
of the last transformed contact despite the four errors. -/
theorem annular_contact_contrast_budget
    (a b c d g₀ g₁ g₂ g₃ x y s e : ℝ)
    (ha : |a-(s+x-g₀)| ≤ e) (hb : |b-(s+y-g₁)| ≤ e)
    (hc : |c-(s-x-g₂)| ≤ e) (hd : |d-(s-y-g₃)| ≤ e) :
    |(a-b+c-d)+(g₀-g₁+g₂-g₃)| ≤ 4*e := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  obtain ⟨dl,du⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [al,bu,cl,du],
    by linarith only [au,bl,cu,dl]⟩

/-- The opposite strict contrast margins give opposite
strict signs for the last residual on the angle faces. -/
theorem annular_contact_contrast_faces (h₀ h₁ f₀ f₁ e : ℝ)
    (ha : |f₀+h₀| ≤ 4*e) (hb : |f₁+h₁| ≤ 4*e)
    (hpos : 4*e < h₀) (hneg : h₁ < -(4*e)) :
    f₀ < 0 ∧ 0 < f₁ := by
  exact ⟨by linarith only [(abs_le.mp ha).2,hpos],
    by linarith only [(abs_le.mp hb).1,hneg]⟩

end SquarePeg


namespace SquarePeg

/-- A local phase lift has integer offsets on the two sides.
If their limiting principal phase values are in [0,1], the
integer jump is at most one in magnitude. -/
theorem local_phase_jump_bound (ni no : ℤ) (ti tout : ℝ)
    (hti₀ : 0 ≤ ti) (hti₁ : ti ≤ 1)
    (hto₀ : 0 ≤ tout) (hto₁ : tout ≤ 1)
    (h : ti+(ni:ℝ)=tout+(no:ℝ)) :
    -1 ≤ ni-no ∧ ni-no ≤ 1 := by
  have hl : (-1:ℝ) ≤ (ni:ℝ)-(no:ℝ) := by
    linarith only [h,hti₁,hto₀]
  have hu : (ni:ℝ)-(no:ℝ) ≤ 1 := by
    linarith only [h,hti₀,hto₁]
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

/-- At a point where both sides have the same principal
phase limit the integer jump vanishes. -/
theorem local_phase_jump_zero (ni no : ℤ) (t : ℝ)
    (h : t+(ni:ℝ)=t+(no:ℝ)) :
    ni-no=0 := by
  have he : (ni:ℝ)=(no:ℝ) := by linarith only [h]
  have hi : ni=no := by exact_mod_cast he
  omega

/-- Weighted differences telescope on an oriented
boundary arc with a constant integer phase jump. -/
theorem local_phase_arc_telescope (j : ℤ) (a : ℕ → ℤ) (n : ℕ) :
    (Finset.range n).sum (fun i => j*(a i-a (i+1))) =
      j*(a 0-a n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- For a closed oriented component, its constant-jump
crossing contributions cancel. -/
theorem local_phase_closed_component_zero
    (j : ℤ) (a : ℕ → ℤ) (n : ℕ) (h : a n=a 0) :
    (Finset.range n).sum (fun i => j*(a i-a (i+1))) = 0 := by
  rw [local_phase_arc_telescope, h]
  simp

/-- A nonzero total contribution cannot arise if every
active arc has identical initial and terminal indices. -/
theorem local_phase_endpoint_sum_zero
    (j a b : ℕ → ℤ) (n : ℕ)
    (h : ∀ i : ℕ, i < n → j i=0 ∨ a i=b i) :
    (Finset.range n).sum (fun i => j i*(a i-b i))=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rcases h i (Finset.mem_range.mp hi) with hz | he
  · simp [hz]
  · simp [he]

end SquarePeg
