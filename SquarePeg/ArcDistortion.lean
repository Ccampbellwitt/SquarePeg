import Mathlib

namespace SquarePeg

-- Arithmetic consequences of arc-length bounds, not an integration theorem.
theorem rhombus_arc_length_sum (r a b c : ℝ)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    3*r ≤ a+b+c := by linarith

theorem rhombus_arc_excess (r L : ℝ)
    (h : 3*r ≤ L) : 2*r ≤ L-r := by linarith

theorem rhombus_chord_arc_excludes (r L K : ℝ)
    (hr : 0 < r) (h : 3*r ≤ L) (hk : L ≤ K*r)
    (hK : K < 3) : False := by
  have hp := mul_pos (sub_pos.mpr hK) hr
  nlinarith only [h,hk,hp]

theorem rhombus_arc_variance_squared (r L : ℝ)
    (hr : 0 ≤ r) (h : 3*r ≤ L) :
    9*r^2 ≤ L^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ L+3*r by linarith)
  nlinarith only [hp]

theorem rhombus_arc_variance (r L : ℝ)
    (hr : 0 ≤ r) (hL : 0 < L) (h : 3*r ≤ L) :
    8/9 ≤ 1-r^2/L^2 := by
  have hs := rhombus_arc_variance_squared r L hr h
  have hd : r^2/L^2 ≤ (1:ℝ)/9 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    linarith
  linarith

end SquarePeg


namespace SquarePeg

/-- If the signed area is bounded away from zero but low multiplicity
occupies a shrinking support, the high-multiplicity signed area must
retain mass. This is the scalar step, not a winding integral theorem. -/
theorem signed_winding_tail_concentration (lo hi c M d : ℝ)
    (htotal : c ≤ |lo+hi|)
    (hlow : |lo| ≤ M*Real.pi*d^2) :
    c-M*Real.pi*d^2 ≤ |hi| := by
  have h := abs_add lo hi
  linarith only [htotal,hlow,h]

/-- A lower bound on signed winding area forces inverse-square
multiplicity if the support is contained in a disk of radius d. -/
theorem winding_multiplicity_lower (c M d : ℝ)
    (hd : 0 < d) (h : c ≤ M*Real.pi*d^2) :
    c/(Real.pi*d^2) ≤ M := by
  apply (div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hd 2))).2
  simpa only [mul_assoc] using h

end SquarePeg


namespace SquarePeg

/-- A finite dyadic radial crossing budget: if the kth shell of
radius R*(1/2)^k has count bounded by C*2^k, its weighted energy
is bounded by a summable geometric series. -/
theorem dyadic_radial_crossing_budget (R C : ℝ) (N : ℕ → ℝ)
    (hC : 0 ≤ C) (hN : ∀ k, N k ≤ C*2^k) (n : ℕ) :
    (∑ k ∈ Finset.range n, N k*(R*(1/2:ℝ)^k)^2) ≤ 2*C*R^2 := by
  have hstep (k : ℕ) :
      N k*(R*(1/2:ℝ)^k)^2 ≤ (C*R^2)*(1/2:ℝ)^k := by
    calc
      _ ≤ (C*2^k)*(R*(1/2:ℝ)^k)^2 :=
        mul_le_mul_of_nonneg_right (hN k) (sq_nonneg _)
      _ = (C*R^2)*(1/2:ℝ)^k := by
        have hpow : (2:ℝ)^k*(1/2:ℝ)^k=1 := by
          rw [← mul_pow]
          norm_num
        calc
          _ = C*R^2*((2:ℝ)^k*(1/2:ℝ)^k)*(1/2:ℝ)^k := by ring
          _ = _ := by rw [hpow,mul_one]
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (C*R^2)*(1/2:ℝ)^k) =
      2*C*R^2*(1-(1/2:ℝ)^m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (C*R^2)*(1/2:ℝ)^k :=
      Finset.sum_le_sum (fun k _ => hstep k)
    _ = 2*C*R^2*(1-(1/2:ℝ)^n) := hsum n
    _ ≤ _ := by
      have h := mul_nonneg (show 0 ≤ 2*C*R^2 by positivity)
        (pow_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) n)
      nlinarith only [h]

/-- Dense same-ray returns: a gap budget together with a count
bound yields the quadratic radial spacing estimate. -/
theorem radial_return_gap_bound (c R r N g : ℝ)
    (hc : 0 < c) (hR : 0 < R) (hr : 0 < r)
    (hN : 2 ≤ N) (hcount : c < 16*Real.pi*R*r*N)
    (hgap : 0 ≤ g) (hspan : (N-1)*g ≤ r) :
    g ≤ 32*Real.pi*R*r^2/c := by
  have hn : N*g ≤ 2*r := by
    have h := mul_nonneg (show 0 ≤ N-2 by linarith) hgap
    nlinarith only [h,hspan]
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hcount) hgap
  have hscale := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 16*Real.pi*R*r by positivity)
  apply (le_div_iff₀ hc).2
  nlinarith only [hmul,hscale]

end SquarePeg


namespace SquarePeg

/-- Bootstrap the size of the center and radius corrections at
a zero of the first three harmonic equations. -/
theorem spiral_harmonic_bootstrap (m d : ℝ)
    (hm : 0 ≤ m) (hm8 : m ≤ 1/8) (hd : 0 ≤ d)
    (h : m ≤ d + m^2/(2*(1-2*m))) :
    m ≤ 2*d := by
  have hp : 0 < 2*(1-2*m) := by linarith
  have hquad : m^2/(2*(1-2*m)) ≤ m/12 := by
    apply (div_le_iff₀ hp).2
    have hh := mul_nonneg hm (show 0 ≤ 1/8-m by linarith)
    nlinarith only [hh]
  linarith only [h,hquad,hd]

/-- Small center displacement bounds the angular and radial errors. -/
theorem spiral_harmonic_error (m d : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hd32 : d ≤ 1/32)
    (hb : m ≤ 2*d) :
    m/(1-2*m) ≤ 3*d ∧ m^2/(2*(1-2*m)) ≤ 3*d^2 := by
  have hp : 0 < 1-2*m := by linarith
  have h1 : m^2 ≤ 4*d^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ 2*d+m by linarith)
    nlinarith only [hh]
  constructor
  · apply (div_le_iff₀ hp).2
    have hh := mul_nonneg hd (show 0 ≤ 1/8-2*m by linarith)
    nlinarith only [hh,hb,hd]
  · apply (div_le_iff₀ (show 0 < 2*(1-2*m) by linarith)).2
    have hh := mul_nonneg (sq_nonneg d)
      (show 0 ≤ 1/8-2*m by linarith)
    nlinarith only [hh,h1,sq_nonneg d]

/-- Alternating-sign separation survives the quantified angular
modulus and radial error. -/
theorem spiral_alternating_sign (B H E : ℝ)
    (h : |H+B| ≤ E) :
    (E < B → H < 0) ∧ (B < -E → 0 < H) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> intro hb <;> linarith

end SquarePeg


namespace SquarePeg

/-- Three differences relative to the first sample are equivalent
to the two opposite-pair differences and alternating pair sum. -/
theorem spiral_lattice_harmonics (a b c : ℝ) :
    let A := b/2
    let B := (c-a)/2
    let H := (b-a-c)/2
    (A-B-H,2*A,A+B-H)=(a,b,c) := by
  dsimp
  congr 1 <;> ring_nf

/-- In the reciprocal-power case p=1, the nonzero alternating
harmonic divided by the opposite difference equals the asymmetry u. -/
theorem reciprocal_spiral_harmonic_ratio (u : ℝ)
    (hu : |u| < 1) :
    ((1/(1+u)+1/(1-u))/2-1) =
      u*((1/(1-u)-1/(1+u))/2) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  have h1 : 1+u ≠ 0 := by linarith
  have h2 : 1-u ≠ 0 := by linarith
  field_simp [h1,h2] <;> ring

/-- Normalized square model: the four squared radii are determined
by their common mean and two independent opposite-pair offsets. -/
theorem spiral_normalized_square_radii (x y q u v : ℝ)
    (hm : x^2+y^2+q^2=1) (hu : 2*x*q=u) (hv : 2*y*q=v) :
    (x+q)^2+y^2=1+u ∧ x^2+(y+q)^2=1+v ∧
    (x-q)^2+y^2=1-u ∧ x^2+(y-q)^2=1-v := by
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hm,hu,hv]

/-- Nonzero determinant for the leading harmonic scale-shape
map in the reciprocal case, expressed using its exact ratio. -/
theorem spiral_scale_shape_wronskian (a da b db u : ℝ)
    (hb : b=u*a) (hdb : db=a+u*da) (ha : a≠0) :
    0 < a*db-da*b := by
  rw [hb,hdb]
  nlinarith only [sq_pos_of_ne_zero ha]

end SquarePeg


namespace SquarePeg

/-- Monotone samples bound the mean offset by the half difference.
This needs neither strict monotonicity nor continuity. -/
theorem spiral_monotone_mean_offset (l m r : ℝ)
    (hl : m ≤ l) (hr : r ≤ m) :
    |(l+r)/2-m| ≤ (l-r)/2 := by
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr]

/-- On opposite sides of a limiting jump the same fixed half
difference yields opposite signs, allowing an additional small
mean-offset contribution from the second opposite pair. -/
theorem spiral_jump_opposing_faces (l m r L M R a e b1 b2 : ℝ)
    (he : 0 < e) (ha : 3*e ≤ a)
    (h1 : (l-r)/2=a) (h2 : (L-R)/2=a)
    (hleft : l-m ≤ e) (hright : M-R ≤ e)
    (hb1 : |b1| ≤ e) (hb2 : |b2| ≤ e) :
    (l+r)/2-m-b1 ≤ -e ∧ e ≤ (L+R)/2-M-b2 := by
  obtain ⟨hb1l,hb1u⟩ := abs_le.mp hb1
  obtain ⟨hb2l,hb2u⟩ := abs_le.mp hb2
  constructor <;> linarith only [ha,h1,h2,hleft,hright,hb1l,hb1u,hb2l,hb2u]

/-- Near a plateau the mean offset is controlled by the midpoint
sample even if the offset realizing the half difference is not unique
in the limiting monotone profile. -/
theorem spiral_plateau_mean_offset_error (l m r a c e : ℝ)
    (ha : (l-r)/2=a) (hr : |r-c| ≤ e) :
    |((l+r)/2-m)-(a+c-m)| ≤ e := by
  rw [show ((l+r)/2-m)-(a+c-m)=r-c by linarith only [ha]]
  exact hr

theorem spiral_left_plateau_mean_offset_error (l m r a c e : ℝ)
    (ha : (l-r)/2=a) (hl : |l-c| ≤ e) :
    |((l+r)/2-m)-(-a+c-m)| ≤ e := by
  rw [show ((l+r)/2-m)-(-a+c-m)=l-c by linarith only [ha]]
  exact hl

end SquarePeg


namespace SquarePeg

/-- The two anchored three-row minors, after removal of their
common positive factor, cannot both vanish unless all three
logarithmic slopes agree. -/
theorem anchored_phase_minor_rigidity (k b c d : ℝ)
    (hk : 0 < k)
    (h1 : 2*b*c-b*d-c*d+k*(b+c-2*d)=0)
    (h2 : 2*b*c-b*d-c*d-k*(b+c-2*d)=0) :
    b=c ∧ c=d := by
  have hp : k*(b+c-2*d)=0 := by linarith only [h1,h2]
  have hs := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hk)
  have hsq : (b-c)^2=0 := by
    have hm : (b+c)*(b+c-2*d)=0 := by rw [hs]; ring
    nlinarith only [h1,h2,hs,hm]
  have hbc : b=c := sub_eq_zero.mp ((pow_eq_zero hsq) : b-c=0)
  exact ⟨hbc,by linarith only [hs,hbc]⟩

/-- The two displayed minors are the determinants of the
corresponding anchored three-by-three column selections. -/
theorem anchored_phase_minor_formulas (k b c d : ℝ) :
    b*((-k)*d-c*(-k))-(-k)*((-k)*d-c*((-k+d)/2))+
      b*((-k)*(-k)-(-k)*((-k+d)/2)) =
       k*(2*b*c-b*d-c*d+k*(b+c-2*d))/2 ∧
    (-k)*((-k)*d-c*(-k))-(-k)*((-c)*d-c*((-k-d)/2))+
      b*((-c)*(-k)-(-k)*((-k-d)/2)) =
       k*(2*b*c-b*d-c*d-k*(b+c-2*d))/2 := by
  constructor <;> ring

/-- A kernel vector with no anchored-vertex displacement has
zero remaining scale and angle coordinates when two slopes differ. -/
theorem anchored_phase_kernel_displacement (k b c q t : ℝ)
    (hk : 0 < k) (hbc : b ≠ c)
    (h1 : -k*q+b*t=0) (h2 : -k*q+c*t=0) :
    q=0 ∧ t=0 := by
  have ht : (b-c)*t=0 := by linarith only [h1,h2]
  have ht0 := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hbc)
  have hq : k*q=0 := by rw [ht0] at h1; linarith only [h1]
  exact ⟨(mul_eq_zero.mp hq).resolve_left (ne_of_gt hk),ht0⟩

end SquarePeg


namespace SquarePeg

/-- Exact opposite-radius balance for a square anchored on the real axis. -/
theorem coil_macro_anchored_radius_balance (X u w : ℝ) :
    ((X+u)^2+w^2)+((X-w)^2+u^2)-
      ((X+u-w)^2+(u+w)^2)=X^2 := by ring

/-- The two adjacent squared-radius constraints have this Jacobian determinant. -/
theorem coil_macro_radius_jacobian (X u w : ℝ) :
    (2*(X+u))*(2*(w-X))-(2*w)*(2*u)=4*X*(w-X-u) := by ring

theorem coil_macro_radius_jacobian_nonzero :
    (4:ℝ)*1*((-1/8)-1-1/4) ≠ 0 := by norm_num

/-- All three non-connector reference vertices lie strictly inside the annulus. -/
theorem coil_macro_reference_radii :
    (1:ℝ)<(1+1/4)^2+(-1/8)^2 ∧
    ((1:ℝ)+1/4)^2+(-1/8)^2<4 ∧
    (1:ℝ)<(1+1/8)^2+(1/4)^2 ∧
    ((1:ℝ)+1/8)^2+(1/4)^2<4 ∧
    (1:ℝ)<(1+1/4+1/8)^2+(1/4-1/8)^2 ∧
    ((1:ℝ)+1/4+1/8)^2+(1/4-1/8)^2<4 := by norm_num

/-- Real and imaginary numerators of Q*S*conj(R), after scaling
each complex coordinate by eight. Both are positive. -/
theorem coil_macro_reference_angular_quadrant :
    ((10*9-(-1)*2)*11+(10*2+(-1)*9)*1:ℝ)=1023 ∧
    ((10*2+(-1)*9)*11-(10*9-(-1)*2)*1:ℝ)=29 := by norm_num

/-- Positive angular defect strictly smaller than pi places
the anchor in the interior of the radial connector. -/
theorem coil_macro_connector_interior (tau beta : ℝ)
    (ht : 0<tau) (hb : 0<beta) (hbp : beta<Real.pi) :
    1-Real.pi*tau < 1-tau*beta ∧ 1-tau*beta < 1 := by
  have h1 := mul_lt_mul_of_pos_left hbp ht
  have h2 := mul_pos ht hb
  constructor <;> nlinarith only [h1,h2]

/-- Two exact adjacent lattice constraints and an integer balance
produce the remaining track constraint. -/
theorem coil_macro_lattice_balance (Q S R base mesh : ℝ)
    (m n j : ℤ)
    (hq : Q=base+mesh*(m:ℝ)) (hs : S=base+mesh*(n:ℝ))
    (hbal : Q+S-R=base+mesh*(j:ℝ)) :
    R=base+mesh*((m+n-j:ℤ):ℝ) := by
  push_cast
  linarith only [hq,hs,hbal]

end SquarePeg


namespace SquarePeg

/-- The two long tracks of a paired affine coil have almost
canceling signed actions. Their difference is of order radius squared. -/
theorem opposed_sector_coil_area_difference (R N b : ℝ)
    (hb : 8 * Real.pi * N * b = 3 * R^2) :
    (2*Real.pi*N+Real.pi)*(5*R^2/4-b*Real.pi)/4 -
      (2*Real.pi*N)*(5*R^2/4)/4 =
        Real.pi*R^2/8-b*Real.pi^2/4 := by
  calc
    _ = Real.pi*R^2/8-b*Real.pi^2/4 -
          (Real.pi/16)*(8*Real.pi*N*b-3*R^2) := by ring
    _ = _ := by rw [hb]; ring

/-- An inverse-square turn count gives a nonvanishing inward
track action despite its vanishing spatial radius. -/
theorem opposed_sector_inward_action (R N : ℝ)
    (h : N*R^2=1) :
    (2*Real.pi*N)*(5*R^2/4)/4=5*Real.pi/8 := by
  calc
    _ = (5*Real.pi/8)*(N*R^2) := by ring
    _ = _ := by rw [h]; ring

/-- Positive and negative excursions remain incompatible under
small endpoint-translation or centering errors. -/
theorem opposed_sector_no_shared_excursion (u v c eps : ℝ)
    (hc : 0 < c) (he : eps < c/4)
    (hu : -eps ≤ u) (hv : v ≤ eps) :
    ¬ (u=c/4 ∧ v=c/4) ∧ ¬ (u=-(c/4) ∧ v=-(c/4)) := by
  constructor
  · intro h
    linarith only [h.2,hv,he]
  · intro h
    linarith only [h.1,hu,he]

/-- Center translation changes a signed-area primitive only
by an endpoint term. Here the displacement is vertical. -/
theorem opposed_sector_centering_budget (R dx err : ℝ)
    (hR : 0 ≤ R) (hdx : |dx| ≤ 4*R)
    (he : err=3*R*dx/2) :
    |err| ≤ 6*R^2 := by
  rw [he,abs_div,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),
    abs_of_nonneg hR,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have h := mul_le_mul_of_nonneg_left hdx hR
  nlinarith only [h]

end SquarePeg


namespace SquarePeg

/-- If the matched pair of crosscuts encloses the excursion,
the chord imbalance is bounded by its own crosscut energy
and the product of the two crosscut lengths. -/
theorem matched_crosscut_product_budget (D d q L K : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hD : |D| ≤ 2*d*q) (hd : 2*d ≤ L+K) (hqL : q ≤ L) :
    |D| ≤ L^2+L*K := by
  have h1 := mul_le_mul_of_nonneg_right hd hq
  have h2 := mul_le_mul_of_nonneg_left hqL (add_nonneg hL hK)
  nlinarith only [hD,h1,h2]

/-- Matched lengths cannot both be small relative to the
same excursion. -/
theorem matched_crosscut_opposite_lower (d L K eps : ℝ)
    (hd : 0 < d) (h : 2*d ≤ L+K) (hL : L ≤ eps*d) :
    2-eps ≤ K/d := by
  apply (le_div_iff₀ hd).2
  nlinarith only [h,hL]

/-- A nondegenerate paired welding weight controls the
unweighted opposite-side energy on that part of the scale set. -/
theorem matched_crosscut_weight_budget (B E k : ℝ)
    (hk : 0 < k) (h : k*B ≤ E) :
    B ≤ E/k := by
  apply (le_div_iff₀ hk).2
  simpa [mul_comm] using h

/-- Extract a lower bound on the contribution from degenerating
welding scales after the nondegenerate contribution vanishes. -/
theorem matched_crosscut_degenerate_contribution
    (A good bad c : ℝ)
    (hA : A=good+bad) (h : c ≤ |A|)
    (hg : |good| ≤ c/2) :
    c/2 ≤ |bad| := by
  rw [hA] at h
  have ht := abs_add good bad
  linarith only [h,hg,ht]

/-- In the nested semicircle foliation the two endpoint
speeds give the exact square of the geometric-mean weight. -/
theorem matched_crosscut_jacobian_identity (a b : ℝ) :
    ((a+b)/2)^2-((b-a)/2)^2=a*b := by ring

end SquarePeg


namespace SquarePeg

/-- A dyadic physical-radius budget bounds the energy-weighted
signed mass if every radius band has bounded logarithmic occupancy.
The constant 4/3 is the sum of squared dyadic radii. -/
theorem nested_crosscut_occupancy_bound
    (c E D M : ℝ) (hE : 0 < E) (hD : 0 < D)
    (h : Real.pi*c^2 ≤ 4*E*((4/3)*D^2*M)) :
    3*Real.pi*c^2/(16*E*D^2) ≤ M := by
  apply (div_le_iff₀ (show 0 < 16*E*D^2 by positivity)).2
  nlinarith only [h]

/-- Each angular dyadic block contributes at most log 2 to
the occupancy. A finite block count bounds its total mass. -/
theorem nested_crosscut_block_count
    (M cap N : ℝ) (hc : 0 < cap) (h : M ≤ N*cap) :
    M/cap ≤ N := by
  apply (div_le_iff₀ hc).2
  simpa [mul_comm] using h

/-- Two crosscuts meeting the same dyadic physical-radius
band have mutually comparable excursion sizes. -/
theorem nested_crosscut_comparable_radius
    (a b R : ℝ)
    (ha : R/2 < a) (ha' : a ≤ R)
    (hb : R/2 < b) (hb' : b ≤ R) :
    a < 2*b ∧ b < 2*a := by
  constructor <;> linarith only [ha,ha',hb,hb']

/-- If the far endpoint of a neck is near a common reference,
the whole neck is near it by the length bound. -/
theorem nested_crosscut_cluster_budget (dist endpoint len R eps : ℝ)
    (h : dist ≤ endpoint+len)
    (he : endpoint ≤ eps*R)
    (hl : len ≤ eps*R) :
    dist ≤ 2*eps*R := by
  linarith only [h,he,hl]

end SquarePeg


namespace SquarePeg

/-- The traceless Hessian of a scalar composition vanishes
if the outer scalar reparametrization cancels the same
normalized traceless Hessian in the original field.
The chain-rule expressions are given algebraically here. -/
theorem phase_rigidity_reparametrize
    (fx fy fxx fxy fyy h hp hpp : ℝ)
    (h₁ : fxx-fyy=h*(fx^2-fy^2))
    (h₂ : fxy=h*fx*fy)
    (h₃ : hpp= -hp*h) :
    (hpp*fx^2+hp*fxx)=(hpp*fy^2+hp*fyy) ∧
      hpp*fx*fy+hp*fxy=0 := by
  constructor
  · calc
      hpp*fx^2+hp*fxx =
          hpp*fy^2+hp*fyy +
          (hpp*(fx^2-fy^2)+hp*(fxx-fyy)) := by ring
      _ = hpp*fy^2+hp*fyy := by rw [h₁,h₃]; ring
  · rw [h₂,h₃]
    ring

/-- Two orientations detect the real and imaginary parts of a
quadratic alternating contrast. No complex analysis is needed
for this finite-dimensional implication. -/
theorem phase_rigidity_two_orientation_detection
    (a b : ℝ) (h₁ : a=0) (h₂ : -2*b=0) :
    a=0 ∧ b=0 := by
  exact ⟨h₁,by linarith only [h₂]⟩

/-- A constant derivative integrated around a closed level
must be zero, as long as that level has positive length.
The integral identity is supplied as a scalar hypothesis. -/
theorem phase_rigidity_closed_level_real
    (k L : ℝ) (hL : 0 < L) (h : k*L=0) :
    k=0 := by
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hL)

/-- A nonzero isotropic quadratic is a radial quadratic
about a fixed center, after completing the square. -/
theorem phase_rigidity_complete_square
    (A B C D x y : ℝ) (hA : A ≠ 0) :
    A*(x^2+y^2)+B*x+C*y+D =
      A*((x+B/(2*A))^2+(y+C/(2*A))^2) +
      D-(B^2+C^2)/(4*A) := by
  field_simp [hA] <;> ring

/-- An integer-lattice target remains strictly bracketed by
the output cube when the phase error and rounding error
consume less than the half-width. -/
theorem phase_rigidity_lattice_faces
    (q d err shift : ℝ) (hd : 0 < d)
    (he : |err| ≤ d/4) (hs : |shift| ≤ d/4) :
    (q-d+err)-(q+shift)<0 ∧
      0<(q+d+err)-(q+shift) := by
  obtain ⟨el,eu⟩ := abs_le.mp he
  obtain ⟨sl,su⟩ := abs_le.mp hs
  constructor <;> linarith only [hd,el,eu,sl,su]

end SquarePeg


namespace SquarePeg

/-- Weighted winding differences commute with finite sums.
The integers stand for indices on oriented regularized
contact loops; their geometric construction is paper-level. -/
theorem moving_contact_index_difference
    (a b : ℕ → ℤ) (n : ℕ) :
    (Finset.range n).sum (fun i => a i-b i) =
      (Finset.range n).sum a-(Finset.range n).sum b := by
  exact Finset.sum_sub_distrib

/-- If every regularized opposite loop avoids a connected
boundary, its indices at the two boundary points agree;
the scalar total difference then vanishes. -/
theorem moving_contact_index_cancel
    (a b : ℕ → ℤ) (n : ℕ)
    (h : ∀ i, i < n → a i=b i) :
    (Finset.range n).sum (fun i => a i-b i)=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (Finset.mem_range.mp hi), sub_self]

/-- A common reference winding times the time-degree
contribution factors out of the oriented loop sum. -/
theorem moving_contact_reference_factor
    (w : ℕ → ℤ) (m : ℤ) (n : ℕ) :
    (Finset.range n).sum (fun i => m*w i) =
      m*((Finset.range n).sum w) := by
  rw [Finset.mul_sum]

/-- Nonzero time degree and nonzero reference index
difference give a nonzero total obstruction. -/
theorem moving_contact_nonzero_obstruction
    (w : ℕ → ℤ) (m d : ℤ) (n : ℕ)
    (hm : m ≠ 0) (hd : d ≠ 0)
    (hs : (Finset.range n).sum w=d) :
    (Finset.range n).sum (fun i => m*w i) ≠ 0 := by
  rw [moving_contact_reference_factor, hs]
  exact mul_ne_zero hm hd

end SquarePeg
