import Mathlib

namespace SquarePeg

theorem rhombus_diameter_energy (A B : ℝ) :
    4 * max (A^2) (B^2) =
      2 * (A^2+B^2+|A^2-B^2|) := by
  rcases le_total (A^2) (B^2) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem rhombus_turning_imbalance (A B r q K : ℝ)
    (hr : 0 < r) (he : A^2+B^2=r^2)
    (hq : q*r^2=A^2-B^2)
    (hd : 4*max (A^2) (B^2) ≤ K^2*r^2) :
    2*(1+|q|) ≤ K^2 := by
  have h := rhombus_diameter_energy A B
  rw [he, ← hq, abs_mul, abs_of_nonneg (sq_nonneg r)] at h
  apply le_of_not_gt
  intro hn
  have hp := mul_pos (sub_pos.mpr hn) (pow_pos hr 2)
  nlinarith only [h,hd,hp]

theorem rhombus_turning_excludes (q K : ℝ)
    (h : 2*(1+|q|) ≤ K^2) (hk : K^2 < 2) : False := by
  linarith [abs_nonneg q]

theorem rhombus_turning_q_bound (q K : ℝ)
    (h : 2*(1+|q|) ≤ K^2) : |q| ≤ K^2/2-1 := by
  linarith

theorem rhombus_combined_obstruction (r b q K : ℝ)
    (hs : r^2*(1-q^2) ≤ 4*b^2)
    (ht : 2*(1+|q|) ≤ K^2) :
    r^2*K^2*(4-K^2) ≤ 16*b^2 := by
  have h1 : 0 ≤ K^2/2-1-|q| := by linarith
  have h2 : 0 ≤ K^2/2-1+|q| := by linarith [abs_nonneg q]
  have h3 := mul_nonneg h1 h2
  have ha : |q|^2=q^2 := sq_abs q
  have h4 : 0 ≤ (K^2/2-1)^2-q^2 := by nlinarith only [h3,ha]
  have h5 := mul_nonneg h4 (sq_nonneg r)
  nlinarith only [h5,hs]

end SquarePeg


namespace SquarePeg

/-- The short-arc flatness budget contradicts a projected reversal
whose two matching projection points enclose a transverse excursion. -/
theorem small_strip_turning_reversal_impossible (K h w diam chord : ℝ)
    (hK : 1 ≤ K) (hh : 0 < h) (hw : 0 ≤ w)
    (hbudget : K*w ≤ h/50)
    (hdiam : h/4 ≤ diam) (hturn : diam ≤ K*chord)
    (hchord : chord ≤ w) : False := by
  have hmul := mul_le_mul_of_nonneg_left hchord (show 0 ≤ K by linarith)
  linarith only [hbudget,hdiam,hturn,hmul,hh]

/-- An edge of length at least the mesh minimum cannot have small
projection onto the chord direction when its transverse displacement
is at most one fiftieth of that mesh minimum. -/
theorem small_strip_edge_projection (h x y : ℝ)
    (hh : 0 < h)
    (hlen : h^2 ≤ x^2+y^2)
    (hy : |y| ≤ h/50) : h/2 ≤ |x| := by
  by_contra! hx
  have hx' : x^2 ≤ (h/2)^2 := by
    calc
      x^2 = |x|^2 := (sq_abs x).symm
      _ ≤ (h/2)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le)
          (show 0 ≤ h/2+|x| by positivity)]
  have hy' : y^2 ≤ (h/50)^2 := by
    calc
      y^2 = |y|^2 := (sq_abs y).symm
      _ ≤ (h/50)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hy)
          (show 0 ≤ h/50+|y| by positivity)]
  nlinarith only [hlen,hx',hy',sq_pos_of_pos hh]

/-- The above-mesh bound: a strip of width at most d/25 cannot
contain the two orthogonal edge directions of a square of diameter d.
Here x,y are projections of those two unit-direction edges, scaled
to their common side length. -/
theorem small_strip_square_excludes (d x y w : ℝ)
    (hd : 0 < d) (hw : 0 ≤ w) (hwidth : w ≤ d/25)
    (hx : |x| ≤ w) (hy : |y| ≤ w)
    (hsquare : x^2+y^2=d^2/2) : False := by
  have hx' : x^2 ≤ w^2 := by
    calc
      x^2 = |x|^2 := (sq_abs x).symm
      _ ≤ w^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
          (add_nonneg hw (abs_nonneg x))]
  have hy' : y^2 ≤ w^2 := by
    calc
      y^2 = |y|^2 := (sq_abs y).symm
      _ ≤ w^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hy)
          (add_nonneg hw (abs_nonneg y))]
  have hw' : w^2 ≤ (d/25)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hwidth)
      (show 0 ≤ d/25+w by positivity)]
  nlinarith only [hx',hy',hw',hsquare,sq_pos_of_pos hd]

end SquarePeg


namespace SquarePeg

/-- A bounded-turning obstruction stable under spatial perturbation.
Here d is the square diameter, s its side, and r the pointwise error
of the four vertices. -/
theorem approximate_square_turning_budget (d s K r : ℝ)
    (hK : 0 ≤ K)
    (hdiam : d-2*r ≤ K*(s+2*r)) :
    d-K*s ≤ 2*r*(K+1) := by
  linarith only [hdiam]

theorem approximate_square_turning_scale (d s K r : ℝ)
    (hK : 0 ≤ K) (hK2 : K < Real.sqrt 2)
    (hside : s=d/Real.sqrt 2)
    (hdiam : d-2*r ≤ K*(s+2*r)) :
    d ≤ 2*r*(K+1)/(1-K/Real.sqrt 2) := by
  have hs : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < 1-K/Real.sqrt 2 := by
    have h := (div_lt_iff₀ hs).2 (show K<1*Real.sqrt 2 by simpa using hK2)
    linarith
  apply (le_div_iff₀ hk).2
  have hb := approximate_square_turning_budget d s K r hK hdiam
  rw [hside] at hb
  calc
    d*(1-K/Real.sqrt 2)=d-K*(d/Real.sqrt 2) := by ring
    _ ≤ _ := hb

/-- Choosing r<=3m gives an upper diameter bound proportional
to the spatial mesh. The coefficient is independent of m. -/
theorem turning_square_mesh_bound (d K r m : ℝ)
    (hK : 1 ≤ K) (hK2 : K < Real.sqrt 2)
    (hr : r ≤ 3*m)
    (hdiam : d-2*r ≤ K*(d/Real.sqrt 2+2*r)) :
    d ≤ (6*(K+1)/(1-K/Real.sqrt 2))*m := by
  have hs : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < 1-K/Real.sqrt 2 := by
    have h := (div_lt_iff₀ hs).2 (show K<1*Real.sqrt 2 by simpa using hK2)
    linarith
  have hb := approximate_square_turning_scale d (d/Real.sqrt 2) K r
    (by linarith) hK2 rfl hdiam
  have he : 2*r*(K+1) ≤ 6*m*(K+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ K+1 by linarith)]
  calc
    d ≤ 2*r*(K+1)/(1-K/Real.sqrt 2) := hb
    _ ≤ 6*m*(K+1)/(1-K/Real.sqrt 2) := div_le_div_of_nonneg_right he hk.le
    _ = _ := by ring

end SquarePeg

namespace SquarePeg

/-- A uniform packing count and a bound on each contribution give a
finite scale-band budget. -/
theorem scale_band_sum_bound {I : Type*} (s : Finset I)
    (w : I → ℝ) (B N : ℝ)
    (hB : 0 ≤ B) (hN : (s.card : ℝ) ≤ N)
    (hw : ∀ i ∈ s, w i ≤ B) :
    (∑ i ∈ s, w i) ≤ N*B := by
  calc
    _ ≤ ∑ i ∈ s, B := Finset.sum_le_sum hw
    _ = (s.card : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hB

/-- Geometric scale budgets are uniformly summable; this is the
arithmetic input in the paper-level packing-to-variation argument. -/
theorem geometric_scale_budget (A q : ℝ) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, A*q^i) ≤ A/(1-q) := by
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have ht : ∀ k : ℕ, (1-q)*(∑ i ∈ Finset.range k, A*q^i) =
      A*(1-q^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  apply (le_div_iff₀ hp).2
  have hpow : 0 ≤ q^n := pow_nonneg hq _
  have hmul := mul_nonneg hA hpow
  rw [mul_comm, ht]
  nlinarith only [hmul]

/-- An obtuse two-ray corner is diameter-monotone under truncation
of both radii, so it need not be relatively flat despite turning one. -/
theorem obtuse_corner_distance_mono (a b u v c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ≤ 0) (hau : a ≤ u) (hbv : b ≤ v) :
    a^2+b^2-2*c*a*b ≤ u^2+v^2-2*c*u*v := by
  have h1 := mul_nonneg (sub_nonneg.mpr hau) (add_nonneg hu ha)
  have h2 := mul_nonneg (sub_nonneg.mpr hbv) (add_nonneg hv hb)
  have h3 : a*b ≤ u*v := mul_le_mul hau hbv hb hu
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ -2*c by linarith)
  nlinarith only [h1,h2,h4]

end SquarePeg


namespace SquarePeg

/-- Norm linearization in a positive radial direction, with the
constants used in the annular degree argument. -/
theorem annular_radial_norm_error (p q r : ℝ)
    (hp : 3/4 ≤ p) (hr : 0 ≤ r)
    (hq : |q| ≤ 1/8) (hn : r^2=p^2+q^2) :
    0 ≤ r-p ∧ r-p ≤ 1/96 := by
  have hpr : p ≤ r := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (show 0 < p+r by linarith)
    nlinarith only [hm,hn,sq_nonneg q]
  have hq2 : q^2 ≤ (1:ℝ)/64 := by
    have h := mul_nonneg (sub_nonneg.mpr hq)
      (show 0 ≤ 1/8+|q| by positivity)
    nlinarith only [h,sq_abs q]
  have hmul := mul_nonneg (sub_nonneg.mpr hpr)
    (show 0 ≤ r+p-3/2 by linarith)
  exact ⟨sub_nonneg.mpr hpr,by nlinarith only [hmul,hn,hq2]⟩

/-- The mean and first angular harmonics of four samples. -/
noncomputable def annularMean (a b c d : ℝ) : ℝ := (a+b+c+d)/4
noncomputable def annularX (a c : ℝ) : ℝ := (a-c)/2
noncomputable def annularY (b d : ℝ) : ℝ := (b-d)/2
noncomputable def annularAlternating (a b c d : ℝ) : ℝ := (a-b+c-d)/4

/-- Under a cyclic quarter turn the first harmonics rotate but the
remaining alternating harmonic changes sign. -/
theorem annular_quarter_turn (a b c d : ℝ) :
    annularMean b c d a=annularMean a b c d ∧
    annularX b d=annularY b d ∧
    annularY c a= -annularX a c ∧
    annularAlternating b c d a= -annularAlternating a b c d := by
  unfold annularMean annularX annularY annularAlternating
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- All four harmonics zero implies that all four original samples
vanish; no residual equation is lost. -/
theorem annular_harmonics_detect_zero (a b c d : ℝ)
    (hm : annularMean a b c d=0)
    (hx : annularX a c=0) (hy : annularY b d=0)
    (ha : annularAlternating a b c d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  unfold annularMean at hm
  unfold annularX at hx
  unfold annularY at hy
  unfold annularAlternating at ha
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hm,hx,hy,ha]

/-- The perturbation of each of the first three harmonics is
at most the maximum individual sample error. -/
theorem annular_harmonic_error_bound (a b c d e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ e) (hd : |d| ≤ e) :
    |annularMean a b c d| ≤ e ∧
    |annularX a c| ≤ e ∧ |annularY b d| ≤ e := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  unfold annularMean annularX annularY
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith

end SquarePeg


namespace SquarePeg

/-- Leading harmonic rank in the general C^3 tangent profile.
The actual Taylor argument is given in the research note. -/
theorem spiral_tangent_rank_coefficient (a b c u : ℝ) :
    (-b*u)*(b*u)-(-a)*(c*u^2/2) =
      (a*c-2*b^2)*u^2/2 := by ring

theorem spiral_tangent_rank_nonzero (a b c u : ℝ)
    (ha : a*c ≠ 2*b^2) (hu : u ≠ 0) :
    (-b*u)*(b*u)-(-a)*(c*u^2/2) ≠ 0 := by
  rw [spiral_tangent_rank_coefficient]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (pow_ne_zero _ hu)) (by norm_num)

/-- Numerator of the second derivative of a reciprocal slope,
given the standard product-rule equations. -/
theorem reciprocal_slope_second_numerator (a b c g gp gpp : ℝ)
    (h0 : a*g=1) (h1 : b*g+a*gp=0)
    (h2 : c*g+2*b*gp+a*gpp=0) :
    a^3*gpp=2*b^2-a*c := by
  have hgp : a^2*gp= -b := by
    calc
      a^2*gp = a*(b*g+a*gp)-b*(a*g) := by ring
      _ = -b := by rw [h0,h1]; ring
  calc
    a^3*gpp = a^2*(c*g+2*b*gp+a*gpp)-c*a*(a*g)-2*b*(a^2*gp) := by ring
    _ = 2*b^2-a*c := by rw [h2,h0,hgp]; ring

/-- The explicitly log-periodic tangent profile has nonzero rank
coefficient at z=1. -/
theorem log_periodic_spiral_rank :
    (-5:ℝ)*(-73)-2*17^2 = -213 := by norm_num

end SquarePeg


namespace SquarePeg

/-- The envelope ratio three cannot be reconciled with a common
relative approximation of both angular samples by one positive value. -/
theorem spiral_envelope_gap (l h a e : ℝ)
    (ha : 0 < a) (he : 0 ≤ e)
    (hl : |l-a| ≤ e*a) (hh : |h-a| ≤ e*a)
    (hr : 3*l ≤ h) :
    1/2 ≤ e := by
  obtain ⟨hl1,hl2⟩ := abs_le.mp hl
  obtain ⟨hh1,hh2⟩ := abs_le.mp hh
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) ha
  nlinarith only [hl1,hh2,hr,hp]

/-- Opposite-pair sums and differences of the four linearized
phase-modulated angular constraints have trivial common kernel.
The parameter p is the inverse radial power. -/
theorem phase_modulated_spiral_rank (p q x y t : ℝ)
    (hp : 1 ≤ p)
    (h0 : -4*p*q-4*p*x-2*y-2*t=0)
    (h1 : -4*p*q-2*x-4*p*y+2*t=0)
    (h2 : -4*p*q+4*p*x+2*y-2*t=0)
    (h3 : -4*p*q+2*x+4*p*y+2*t=0) :
    q=0 ∧ x=0 ∧ y=0 ∧ t=0 := by
  have hq : p*q=0 := by linarith only [h0,h1,h2,h3]
  have hpn : p ≠ 0 := by linarith
  have hq0 : q=0 := (mul_eq_zero.mp hq).resolve_left hpn
  have ht : t=0 := by linarith only [h0,h2,hq]
  have hx : y= -2*p*x := by linarith only [h0,h2]
  have hy : x= -2*p*y := by linarith only [h1,h3]
  have hxy : (4*p^2-1)*x=0 := by
    calc
      (4*p^2-1)*x = -2*p*(-2*p*x)-x := by ring
      _ = -2*p*y-x := by rw [← hx]
      _ = 0 := by linarith only [hy]
  have hp2 : 0 < 4*p^2-1 := by nlinarith [sq_nonneg (p-1)]
  have hx0 : x=0 := (mul_eq_zero.mp hxy).resolve_left (ne_of_gt hp2)
  have hy0 : y=0 := by rw [hx,hx0]; ring
  exact ⟨hq0,hx0,hy0,ht⟩

end SquarePeg


namespace SquarePeg

/-- A rank-three linear map with a right inverse and a kernel
direction is exactly the transverse coordinate map on the
anchored parameter box (scalar output version). -/
theorem anchored_degree_linear_coordinate (a u v w x y z : ℝ)
    (hk : a=0) (h1 : u=1) (h2 : v=0) (h3 : w=0) :
    a*x+u*y+v*z+w*x=y := by
  simp [hk,h1,h2,h3]

/-- Strict transverse face signs survive a uniform differentiability
remainder. -/
theorem anchored_degree_face_error (h e : ℝ)
    (hh : 0<h) (he : |e|<h) :
    -h+e<0 ∧ 0<h+e := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor <;> linarith only [hl,hu]

/-- The two endpoint values of a radial logarithmic constraint
straddle their mean when the scale gap is positive. -/
theorem anchored_degree_radial_faces (a gap e : ℝ)
    (hg : 0<gap) (he : |e|<gap/2) :
    a+e-(a-gap/2)>0 ∧ (a-gap)+e-(a-gap/2)<0 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor <;> linarith only [hl,hu]

end SquarePeg


namespace SquarePeg

/-- A normalized square with mean squared radius above one has
half-diagonal bounded below if its positive-root model is used. -/
theorem continuous_coil_square_radius_lower (t d q : ℝ)
    (ht : 1 < t) (hd : 0 ≤ d)
    (hq : q ^ 2 = (t+d)/2) :
    1/2 < q ^ 2 := by
  linarith only [ht,hd,hq]

/-- Opposite samples determine the three relative harmonic
coordinates by an invertible linear output change. -/
theorem continuous_coil_harmonic_coordinates (a b c d : ℝ) :
    let d1 := b-a
    let d2 := c-a
    let d3 := d-a
    d2/2=(c-a)/2 ∧
      (d3-d1)/2=(d-b)/2 ∧
      (d2-d1-d3)/2=(a+c)/2-(b+d)/2 := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ring

/-- A common angular adjustment of all four fields preserves
the three relative congruences. -/
theorem continuous_coil_common_shift (a b C mesh shift : ℝ) (m n : ℤ)
    (ha : a+shift=C+mesh*(m:ℝ))
    (hb : b-a=mesh*(n:ℝ)) :
    b+shift=C+mesh*((m+n:ℤ):ℝ) := by
  push_cast
  linarith only [ha,hb]

end SquarePeg


namespace SquarePeg

/-- The difference of two nonnegative squared chord lengths
bounded by a common diameter square is bounded by that square,
not twice the square. -/
theorem angular_chord_imbalance_bound (a b d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ d^2) (hbu : b ≤ d^2) :
    |a-b| ≤ d^2 := by
  exact abs_le.mpr ⟨by linarith only [ha,hbu],
    by linarith only [hb,hau]⟩

/-- An action increment surviving a uniformly small correction
forces a large value of at least one of the two local terms. -/
theorem angular_chord_local_concentration (a b err c : ℝ)
    (h : 3*c ≤ |b-a+err|) (he : |err| ≤ c) :
    c ≤ |a| ∨ c ≤ |b| := by
  by_contra hn
  push_neg at hn
  have h1 := abs_add (b-a) err
  have h2 := abs_sub b a
  linarith only [h,he,h1,h2,hn.1,hn.2]

/-- The logarithmic angular span required for a nonvanishing
local action grows at least as the inverse diameter square. -/
theorem angular_chord_log_span (c d span : ℝ)
    (hd : 0 < d)
    (h : c ≤ d^2*span/(2*Real.pi)) :
    2*Real.pi*c/d^2 ≤ span := by
  have hp : 0 < 2*Real.pi := by positivity
  have h1 := (le_div_iff₀ hp).1 h
  apply (div_le_iff₀ (pow_pos hd 2)).2
  nlinarith only [h1]

end SquarePeg


namespace SquarePeg

/-- For a square with center (x,y) and radius vector (a,b),
the mean and alternating contrast of diagonal quadratic
values decouple from the center. -/
theorem anisotropic_square_mean_contrast
    (l m x y a b : ℝ) :
    let f₀ := l*(x+a)^2+m*(y+b)^2
    let f₁ := l*(x-b)^2+m*(y+a)^2
    let f₂ := l*(x-a)^2+m*(y-b)^2
    let f₃ := l*(x+b)^2+m*(y-a)^2
    (f₀+f₁+f₂+f₃)/4 =
      l*x^2+m*y^2+(l+m)*(a^2+b^2)/2 ∧
    (f₀-f₁+f₂-f₃)/4 = (l-m)*(a^2-b^2)/2 := by
  dsimp
  constructor <;> ring

/-- The two opposite differences recover the center
coordinates when the radius vector is nonzero. -/
theorem anisotropic_square_opposite_differences
    (l m x y a b : ℝ) :
    ((l*(x+a)^2+m*(y+b)^2)-
      (l*(x-a)^2+m*(y-b)^2))/2=2*(l*x*a+m*y*b) ∧
    ((l*(x-b)^2+m*(y+a)^2)-
      (l*(x+b)^2+m*(y-a)^2))/2=2*(-l*x*b+m*y*a) := by
  constructor <;> ring

/-- Determinant of the two center derivative rows. -/
theorem anisotropic_square_center_det
    (l m a b : ℝ) :
    (2*l*a)*(2*m*a)-(-2*l*b)*(2*m*b)=
      4*l*m*(a^2+b^2) := by ring

/-- Determinant of the mean and contrast derivative rows
at the equal-component reference radius vector. -/
theorem anisotropic_square_radius_det
    (l m t : ℝ) :
    ((l+m)*t)*(-(l-m)*t)-((l+m)*t)*((l-m)*t)=
      -2*(l+m)*(l-m)*t^2 := by ring

/-- The two blocks of the transformed Jacobian are invertible
for a positive noncircular quadratic form and positive radius. -/
theorem anisotropic_square_jacobian_nonzero
    (l m t : ℝ) (hl : 0 < l) (hm : 0 < m)
    (ht : 0 < t) (hne : l ≠ m) :
    (8*l*m*t^2)*(-2*(l+m)*(l-m)*t^2) ≠ 0 := by
  have hsum : 0 < l+m := add_pos hl hm
  have hdiff : l-m ≠ 0 := sub_ne_zero.mpr hne
  exact mul_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ne_of_gt hsum)) hdiff) (by positivity))

end SquarePeg
