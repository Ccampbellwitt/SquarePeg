import Mathlib
/-! Scalar identities used in rectangle diagonal insertion and retargeting.
Geometric degree and winding topology remain paper-level. -/
namespace SquarePeg.RectangleDiagonal
open scoped BigOperators
theorem all_level_count {a : ℤ} (ha : a ≠ 0) :
    (if 0 < a then a else -a-1) +
    (if 0 < a then a-1 else -a) = 2*|a|-1 := by
  by_cases h : 0 < a
  · simp [h, abs_of_pos h] <;> omega
  · have hn : a < 0 := by omega
    simp [h, abs_of_neg hn] <;> omega

theorem strict_inner_combo {p y l : ℝ}
    (hy : y < p) (hl : l < 1) :
    (1-l)*y+l*p < p := by
  have hm : 0 < (1-l)*(p-y) := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy)
  nlinarith

theorem reciprocal_product {P Y X Z : ℂ}
    (h : P+Y = X+Z) : (X-P)*(Z-P) = (X-Y)*(Z-Y) := by
  have hx : X-P = -(Z-Y) := by linear_combination -h
  have hz : Z-P = -(X-Y) := by linear_combination -h
  rw [hx,hz]
  ring

theorem local_jacobian (w h : ℝ) :
    (-1)*((-1)*h-(-1)*(h-w)) - (h+w) = -h := by ring

theorem graph_determinant_negative {e1 e3 x z : ℝ}
    (h1 : 0 < e1) (h3 : 0 < e3) (hx : 0 < x) (hz : z < 0) :
    e1*z-e3*x < 0 := by
  have hp : 0 < e3*x := mul_pos h3 hx
  have hn : e1*z < 0 := mul_neg_of_pos_of_neg h1 hz
  linarith

theorem retarget_graph {P X Z Y : ℂ} {L : ℝ}
    (h : X+Z=P+(P+(L : ℂ)*(Y-P))) :
    (X-P)+(Z-P)=(L : ℂ)*(Y-P) := by
  linear_combination h

theorem retarget_one_collapse {r t L : ℝ}
    (hr : 0 < r) (hL : 0 < L) (ht : t = L*r) :
    0 < t := by rw [ht]; exact mul_pos hL hr

/-- Equal adjacent legs give perpendicular diagonals. -/
theorem rhombus_diagonal_dot {x₁ x₂ z₁ z₂ : ℝ}
    (h : x₁^2+x₂^2=z₁^2+z₂^2) :
    (x₁+z₁)*(x₁-z₁)+(x₂+z₂)*(x₂-z₂)=0 := by
  nlinarith

/-- At the zero-angle limit, a beyond marker does not coalesce with the legs. -/
theorem beyond_zero_angle_separation {s l : ℝ} (hs : 0 < s) (hl : 1 ≤ l) :
    s < 2*l*s := by
  have h := mul_nonneg (sub_nonneg.mpr hl) hs.le
  nlinarith

/-- Two strictly inward exposing readings cannot be antipodal about P. -/
theorem no_antipodal_exposing {p x z : ℝ} (hx : x < p) (hz : z < p) :
    x+z ≠ 2*p := by
  intro h
  linarith

/-- Cross marks on equal legs have the same radius exactly at equal fractions. -/
theorem equal_fraction_of_positive_leg {s u v : ℝ} (hs : 0 < s) :
    s*u=s*v ↔ u=v := by
  constructor
  · intro h
    have h0 : s*(u-v)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with hz | hz
    · exact False.elim ((ne_of_gt hs) hz)
    · exact sub_eq_zero.mp hz
  · intro h
    rw [h]

theorem rhombus_diagonal_difference (vx vy ux uy : ℝ) :
    (vx+ux)^2+(vy+uy)^2-((vx-ux)^2+(vy-uy)^2)=4*(vx*ux+vy*uy) := by ring

theorem rhombus_diagonal_floor {vx vy ux uy : ℝ}
    (heq : ux^2+uy^2=vx^2+vy^2) (hdot : 0≤vx*ux+vy*uy) :
    2*(vx^2+vy^2)≤(vx+ux)^2+(vy+uy)^2 := by nlinarith

/-- Shape-defect identity for the explicit local parallelogram model. -/
theorem local_shape_defect_D (s t : ℝ) :
    (1+s+s^2)^2+(-s+s^2)^2-((t+t^2)^2+(1-t+t^2)^2)
      = (s+t)*(2+(s-t)*(4+2*(s^2+t^2))) := by ring

theorem local_shape_defect_T (s t : ℝ) :
    (1+s+s^2)*(t+t^2)+(-s+s^2)*(1-t+t^2)
      = t-s+(s+t)^2+2*s^2*t^2 := by ring

/-- Positive unequal antipodal legs place the fourth mark inside the longer leg. -/
theorem collinear_wall_interval {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    0 < s-t ∧ s-t < s := by constructor <;> linarith

/-- Interior interpolation keeps the predicted point strictly bracketed. -/
theorem outer_retarget_bracket {x t l : ℝ} (hxt : x < t) (hl : 0 < l) (hh : l < 1) :
    x < x+l*(t-x) ∧ x+l*(t-x) < t := by
  have h₁ := mul_pos hl (sub_pos.mpr hxt)
  have h₂ := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hxt)
  constructor <;> nlinarith

/-- Extension past the outer mark keeps both actual marks before prediction. -/
theorem outer_retarget_beyond {x t l : ℝ} (hxt : x < t) (hl : 1 < l) :
    t < x+l*(t-x) := by
  have h := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hxt)
  nlinarith

/-- Determinant of the two collinearity rows at a strict bracket. -/
theorem bracket_row_determinant (a b : ℝ) :
    (-b)*(a-1)-a*(1-b) = b-a := by ring

/-- The local residual row change is invertible in strict bracket order. -/
theorem bracket_row_det_pos {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    0 < (-b)*(a-1)-a*(1-b) := by
  rw [bracket_row_determinant]
  linarith

/-- Both diagonal subtriangles retain positive orientation at an interior mark. -/
theorem pocket_split_orientations {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    0 < u ∧ 0 < 1-u := by
  constructor <;> linarith

/-- The signed area of the complementary split triangle at general aspect. -/
theorem pocket_aspect_split_det (t u : ℝ) :
    (t-u)*u - u*(-u) = t*u := by ring

/-- An exact aspect box is bounded if the side has a positive floor. -/
theorem pocket_aspect_ceiling {d t D : ℝ} (hd : 0 < d) (h : t*d ≤ D) :
    t ≤ D/d := (le_div_iff₀ hd).2 h

/-- At the interior split the right-angle defect vanishes only at midpoint. -/
theorem pocket_midpoint_defect {u : ℝ} (hu : 0 < u) :
    (-u)*(1-u)+u*u = 0 ↔ u = 1/2 := by
  have h : (-u)*(1-u)+u*u = u*(2*u-1) := by ring
  rw [h]
  constructor
  · intro he
    rcases mul_eq_zero.mp he with hz | hz
    · linarith
    · linarith
  · intro he
    norm_num [he]

/-- Clockwise perpendicular from a positively directed nonzero hull mouth. -/
theorem reverse_mouth_det (x y t : ℝ) :
    x*(-t*x)-y*(t*y) = -t*(x^2+y^2) := by ring

theorem reverse_mouth_outside {x y t : ℝ} (ht : 0 < t)
    (hv : 0 < x^2+y^2) : x*(-t*x)-y*(t*y) < 0 := by
  rw [reverse_mouth_det]
  have h := mul_pos ht hv
  linarith

/-- Eliminate the common signed entry from the two complete fiber rows. -/
theorem signed_ladder_relation {N U B A Aprev : ℤ}
    (h₁ : B+A = -N) (h₂ : U = B+Aprev) :
    N+U = Aprev-A := by omega

/-- A finite signed label ladder telescopes without any sign assumption. -/
theorem signed_ladder_telescopes (N U A : ℕ → ℤ)
    (h : ∀ j, N j+U j = A (j+1)-A j) (k : ℕ) :
    (∑ j ∈ Finset.range k, (N j+U j)) = A k-A 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, h k]
    omega

/-- Two orthogonal inward radial inequalities and the far marker bound. -/
theorem terminal_record_far_marker_bound {a b d L r : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L)
    (hx : 2*a ≤ -L*d) (hy : 2*b ≤ -d)
    (hr : a^2+b^2=r^2) :
    (L*d)^2+d^2 ≤ 4*r^2 := by
  have hLd : 0 ≤ L*d := mul_nonneg (by linarith) hd.le
  have hx' := mul_nonneg (show 0 ≤ -2*a-L*d by linarith)
    (show 0 ≤ -2*a+L*d by linarith)
  have hy' := mul_nonneg (show 0 ≤ -2*b-d by linarith)
    (show 0 ≤ -2*b+d by linarith)
  have hx'' : (L*d)^2 ≤ 4*a^2 := by nlinarith only [hx']
  have hy'' : d^2 ≤ 4*b^2 := by nlinarith only [hy']
  nlinarith only [hx'', hy'', hr]

/-- At a record disk the lower radial marker bounds size by angular spread. -/
theorem terminal_record_angle_bound {a b d x y r : ℝ}
    (hd : 0 < d) (hunit : x^2+y^2=1)
    (hz : 2*b ≤ -d) (hu : 2*(a*x+b*y) ≤ -d)
    (hr : a^2+b^2=r^2) :
    d^2 ≤ 2*r^2*(1+y) := by
  have hs : a*x+b*(1+y) ≤ -d := by linarith
  have hm := mul_nonneg
    (show 0 ≤ -(a*x+b*(1+y))-d by linarith)
    (show 0 ≤ -(a*x+b*(1+y))+d by linarith)
  have hsq : d^2 ≤ (a*x+b*(1+y))^2 := by nlinarith only [hm]
  have he : x^2+(1+y)^2 = 2*(1+y) := by nlinarith only [hunit]
  calc
    d^2 ≤ (a*x+b*(1+y))^2 := hsq
    _ ≤ (a*x+b*(1+y))^2+(a*(1+y)-b*x)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (a^2+b^2)*(x^2+(1+y)^2) := by ring
    _ = 2*r^2*(1+y) := by rw [hr, he]; ring

/-- The two endpoint sides of an odd middle row have the same total parity. -/
theorem outside_strip_parity {ac bc ad bd : ℤ}
    (hc : (ac+bc)%2=1) (hd : (ad+bd)%2=1) :
    ((ac+ad)%2=0 ∧ (bc+bd)%2=0) ∨
    ((ac+ad)%2=1 ∧ (bc+bd)%2=1) := by omega

/-- A zero signed bare row forces odd mass on the complementary part. -/
theorem bare_odd_compensation {s c : ℤ} (hs : s%2=1)
    (hz : s+c=0) : c%2=1 := by omega

/-- A circle tangent at the excluded prediction has strictly larger P-radius away from it. -/
theorem tangent_marker_disk_strict {d s x y : ℝ}
    (hd : 0 < d) (hs : d < s)
    (h : (x-s)^2+y^2=(s-d)^2)
    (hne : 0 < (x-d)^2+y^2) : d^2 < x^2+y^2 := by
  have hp : 0 < 2*(s-d)*(x-d) := by nlinarith only [h,hne]
  have hx : 0 < x-d := by
    by_contra! hh
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(s-d) by linarith) hh
    linarith
  have hm := mul_pos (show 0 < s by linarith) hx
  nlinarith only [h,hm]

/-- Nonmatching exterior label forces a nonzero acute marker count. -/
theorem exterior_wide_marker_nonzero {a b p m z : ℤ}
    (hab : a+b=0) (hq : p+m+z=0)
    (hne : p≠0 ∨ m≠a ∨ z≠b) :
    a-m≠0 ∨ b-z≠0 := by omega

/-- In the interior the only vanishing-wide-count label is the right-hot state. -/
theorem interior_wide_marker_nonzero {a b p m z : ℤ}
    (hab : a+b=0) (hq : p+m+z=1)
    (hne : p≠1 ∨ m≠a ∨ z≠b) :
    a-m≠0 ∨ b-z≠0 := by omega

/-- The calibrated pair of virtual sweeps, expressed in turns. -/
theorem opposite_pocket_index {w q : ℤ}
    (h : (-(1:ℚ)/4+(w:ℚ))-(1/8+(q:ℚ))=5/8) :
    w=q+1 := by
  have h' : (w:ℚ) = (q:ℚ)+1 := by linarith
  exact_mod_cast h'


/-- Exact depth separation of every child template from the parent bends. -/
theorem nested_template_depth_separation :
    (13000:ℚ)*(1/100000000) < (1/1000)/3 ∧
    (40000:ℚ)*(1/100000000) < 1/1000 := by
  norm_num

/-- The child splice endpoints lie on the parent radial tip. -/
theorem nested_template_splice_depth :
    (7500:ℚ)*(1/100000000) < (1/1000)/3 ∧
    (11000:ℚ)*(1/100000000) < (1/1000)/3 := by
  norm_num

/-- Scalar lengths of the simultaneous right-at-Y bracket. -/
theorem vertical_bracket_aspects {d m n j : ℝ}
    (hm : 0 < m) (hmd : m < d) (hn : 0 < n) (hnj : n < j) :
    0 < d-m ∧ d-m < d ∧ d < d+n ∧ d+n < d+j := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The reflected favorable outer level exception swaps with the labels. -/
theorem reflected_favorable_exception {a b : ℤ} (hab : a+b = 0) :
    a ≠ -1 ↔ b ≠ 1 := by omega

/-- A second threshold toward zero strictly decreases the old magnitude. -/
theorem toward_zero_positive_threshold {n : ℤ} (hn : 0 < n) :
    |1-n| = |n|-1 := by
  rw [abs_of_nonpos (show 1-n ≤ 0 by omega), abs_of_pos hn]
  omega

theorem toward_zero_negative_threshold {n : ℤ} (hn : n < 0) :
    |n+1| = |n|-1 := by
  rw [abs_of_nonpos (show n+1 ≤ 0 by omega), abs_of_neg hn]
  omega


/-- A zero observer split fixes the virtual prefix label. -/
theorem thales_virtual_prefix {a b p : ℤ}
    (hab : a+b=0) (hap : a+p=0) : p=b := by omega

/-- Diameter-circle equation is the vanishing right-angle dot product. -/
theorem thales_circle_right {d x y : ℝ}
    (h : x^2+y^2=d*(x+y)) : x*(x-d)+y*(y-d)=0 := by
  nlinarith only [h]

/-- Antipodal completion remains on the same diameter circle. -/
theorem thales_opposite_circle {d x y : ℝ}
    (h : x^2+y^2=d*(x+y)) :
    (d-x)^2+(d-y)^2=d*((d-x)+(d-y)) := by
  nlinarith only [h]

/-- The two diameter legs have opposite comparisons on opposite sides of x+y=d. -/
theorem thales_leg_difference (d x y : ℝ) :
    x^2+y^2-((d-x)^2+(d-y)^2)=2*d*(x+y-d) := by ring

/-- Lower quarter avoids the original P-centered radius-d marker. -/
theorem thales_lower_radius {d x y : ℝ}
    (hd : 0<d) (h : x^2+y^2=d*(x+y)) (hs : x+y<d) :
    x^2+y^2<d^2 := by
  have hm := mul_pos hd (sub_pos.mpr hs)
  nlinarith only [h,hm]

/-- Under the retained narrow-base hypothesis both new integer magnitudes decrease. -/
theorem marked_toward_zero_l1 {B : ℤ} (hB : 1≤B) :
    |1-B|+|B-1|=2*B-2 ∧ |1-B|+|B|=2*B-1 := by
  have hn : 1-B≤0 := by omega
  have hp : 0≤B-1 := by omega
  have h0 : 0≤B := by omega
  simp [abs_of_nonpos hn, abs_of_nonneg hp, abs_of_nonneg h0] <;> omega


/-- Removing the clockwise pocket loop changes the lifted sweep by a full turn. -/
theorem compensated_contact_sweep {actual compensated pi : ℝ}
    (h : actual=compensated-2*pi) :
    actual = -pi ↔ compensated=pi := by
  constructor <;> intro h' <;> linarith

/-- Distance to the pocket boundary is never larger than either old marker gap. -/
theorem fixed_contact_min_eq_distance {δ left right : ℝ}
    (hl : δ≤left) (hr : δ≤right) :
    min δ (min left right)=δ := min_eq_left (le_min hl hr)

/-- The competing scalar rows stay in the selected positive quadrant. -/
theorem contact_row_rotation {u v f c : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hs : 0<u+v)
    (hpos : 0<f+c) (he : u*f=v*c) : 0≤f ∧ 0≤c := by
  have hf : (u+v)*f=v*(f+c) := by nlinarith only [he]
  have hc : (u+v)*c=u*(f+c) := by nlinarith only [he]
  have hf' : 0≤(u+v)*f := by
    rw [hf]
    exact mul_nonneg hv hpos.le
  have hc' : 0≤(u+v)*c := by
    rw [hc]
    exact mul_nonneg hu hpos.le
  constructor
  · by_contra! h
    have hm := mul_neg_of_pos_of_neg hs h
    linarith only [hf',hm]
  · by_contra! h
    have hm := mul_neg_of_pos_of_neg hs h
    linarith only [hc',hm]

/-- Two opposite signed support endpoint charges can cancel even when odd. -/
theorem contact_endpoint_cancellation {q : ℤ} (hq : q%2=1) :
    q+(-q)=0 ∧ (-q)%2=1 := by omega

/-- Equal full predicted face parities force a common odd actual D endpoint. -/
theorem common_contact_endpoint {ap am bp bm : ℤ}
    (ha : ap%2=am%2) (hb : bp%2=bm%2) (hs : (ap+bp)%2=1) :
    (ap%2=1 ∧ am%2=1 ∧ bp%2=0 ∧ bm%2=0) ∨
    (bp%2=1 ∧ bm%2=1 ∧ ap%2=0 ∧ am%2=0) := by omega

/-- The filled-pocket comparison converts the virtual label to a genuine one. -/
theorem contact_complement_winding {w g : ℤ} (h : w+g=1) :
    g=1-w := by omega

/-- Given odd C-side sum and unit A-fiber, the reversed row at A has B's parity. -/
theorem reversed_contact_A_charge {a b g : ℤ} (h : (a+b)%2=1)
    (hg : (a+g)%2=1) : g%2=b%2 := by omega

/-- The zero B-fiber implies equal parities of correct and reversed B rows. -/
theorem reversed_contact_B_charge {b g : ℤ} (h : (b+g)%2=0) :
    b%2=g%2 := by omega

/-- A shared D endpoint B forces either differing C endpoint or odd reversed charge. -/
theorem common_B_contact_recut {a b g : ℤ} (h : (a+b)%2=1)
    (hg : (a+g)%2=1) : a%2=1 ∨ g%2=1 := by omega

/-- The nonzero marker level protects both chronological orders except at k=1. -/
theorem nonunit_contact_marker {k : ℤ} (h0 : k≠0) (h1 : k≠1) :
    k≠0 ∧ 1-k≠0 := by omega

/-- At an opposite-ray limit, nonnegative support heights must both vanish. -/
theorem opposite_support_heights {a b t : ℝ}
    (ha : 0≤a) (hb : 0≤b) (ht : 0<t) (h : b+t*a=0) :
    a=0 ∧ b=0 := by
  have hna : a≤0 := by
    by_contra! hp
    have hmul := mul_pos ht hp
    linarith
  have ha0 : a=0 := le_antisymm hna ha
  have hb0 : b=0 := by simpa [ha0] using h
  exact ⟨ha0,hb0⟩

/-- Scalar consequence of two separately compact shape half-face balances. -/
theorem three_shape_face_parity {lo hi rh : ℤ}
    (hl : (lo+rh)%2=0) (hh : (hi+rh)%2=0) (ho : lo%2=1) :
    hi%2=1 ∧ rh%2=1 := by omega

/-- Removing a full unit parity fiber preserves the base charge. -/
theorem unit_fiber_contact_parity {base total error : ℤ}
    (h : total=base+2*error) (ht : total%2=1) : base%2=1 := by omega

/-! ## Opposite-ray (obtuse angle wall) parallelogram trichotomy

At the `θ → π` wall of the obtuse parallelogram release
(`docs/actual-support-obtuse-shape.md`, PR #320) the two legs from the
support vertex `P` become opposite rays: `v = -t • u` with `t > 0`, where
`u = R - P`, `v = Z - P` and the fourth vertex is `Y = P + u + v`.
The paper argument splits on `|u| ⋚ |v|`, i.e. on `t ⋚ 1`.  The scalar
height consequence is `opposite_support_heights` in PR #320; the theorems
below formalize the actual betweenness/collapse geometry of the three
cases, which is what the winding contradictions in the paper consume.
They do not formalize the winding labels or the degree argument. -/

/-- Opposite-ray legs: the fourth vertex displacement is `(1 - t) • u`. -/
theorem opposite_ray_sum {u v : ℂ} {t : ℝ} (hv : v = -(t : ℂ) * u) :
    u + v = ((1 - t : ℝ) : ℂ) * u := by
  rw [hv]; push_cast; ring

/-- Norm comparison at the opposite-ray wall is exactly `t ⋚ 1`. -/
theorem opposite_ray_norm {u v : ℂ} {t : ℝ} (ht : 0 < t)
    (hv : v = -(t : ℂ) * u) : ‖v‖ = t * ‖u‖ := by
  rw [hv, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht]

/-- Short opposite leg (`t < 1`, i.e. `|v| < |u|`): the fourth vertex
displacement lies strictly between the support vertex and `R`, i.e.
`Y` is in the interior of segment `P R` when `u ≠ 0`.  This is the
configuration the paper excludes via the genuine nonzero label `r`
(the arc `Z → P` and chord `Z P` both miss a support point `Y`). -/
theorem opposite_ray_sum_mem_segment {u v : ℂ} {t : ℝ}
    (ht : 0 < t) (h1 : t < 1) (hv : v = -(t : ℂ) * u) :
    u + v ∈ segment ℝ (0 : ℂ) u ∧ u + v = (1 - t) • u := by
  have hsum : u + v = (1 - t) • u := by
    rw [opposite_ray_sum hv]
    simp [Complex.real_smul]
  refine ⟨?_, hsum⟩
  rw [hsum]
  refine ⟨t, 1 - t, ht.le, by linarith, by ring, ?_⟩
  simp [smul_smul]

/-- Equal opposite legs (`t = 1`): the fourth vertex collapses onto the
support vertex, `Y = P`, while `R, Z` stay remote if `u ≠ 0`.  This is
the cyclic-collision case of the paper argument. -/
theorem opposite_ray_sum_eq_zero {u v : ℂ} (hv : v = -u) :
    u + v = 0 := by rw [hv]; exact add_neg_cancel u

/-- Long opposite leg (`t > 1`, i.e. `|v| > |u|`): the support vertex
lies strictly between the fourth vertex and `R`.  This is the
configuration the paper excludes via the genuine nonzero label `p`
(the arc `P → R` and chord `R P` both miss a support point `Y`). -/
theorem opposite_ray_origin_mem_segment {u v : ℂ} {t : ℝ}
    (h1 : 1 < t) (hv : v = -(t : ℂ) * u) :
    (0 : ℂ) ∈ segment ℝ (u + v) u := by
  have ht : (0:ℝ) < t := by linarith
  have hsum : u + v = (1 - t) • u := by
    rw [opposite_ray_sum hv]
    simp [Complex.real_smul]
  rw [hsum]
  refine ⟨1 / t, 1 - 1 / t, div_nonneg zero_le_one ht.le, ?_, ?_, ?_⟩
  · have : 1 / t ≤ 1 := by
      rw [div_le_one ht]; linarith
    linarith
  · ring
  · have hcoef : (1 / t) * (1 - t) + (1 - 1 / t) = 0 := by
      field_simp
    rw [smul_smul, ← add_smul, hcoef, zero_smul]

/-- Support half-plane at the wall: if a real linear functional is
nonnegative on both opposite-ray legs (both vertices in the supporting
half-plane through `P`), it vanishes on both legs and on the fourth
vertex displacement: all of `R, Z, Y` lie on the supporting line.
This holds even when `P` is a nonextreme point of a flat hull face. -/
theorem opposite_ray_support_vanishes {u v : ℂ} {t : ℝ}
    (ht : 0 < t) (hv : v = -(t : ℂ) * u)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (hu : 0 ≤ ℓ u) (hvv : 0 ≤ ℓ v) :
    ℓ u = 0 ∧ ℓ v = 0 ∧ ℓ (u + v) = 0 := by
  have hℓv : ℓ v = -t * ℓ u := by
    rw [hv]
    have : (-(t : ℂ) * u) = (-t) • u := by
      simp [Complex.real_smul]
    rw [this, map_smul]; simp
  have hu0 : ℓ u = 0 := by
    by_contra hne
    have hpos : 0 < ℓ u := lt_of_le_of_ne hu (Ne.symm hne)
    have : ℓ v < 0 := by rw [hℓv]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hpos
    linarith
  refine ⟨hu0, by rw [hℓv, hu0]; simp, by rw [map_add, hu0]; simp [hℓv, hu0]⟩

/-- Sharpness: the acute wall has no such trichotomy.  Same-ray legs
`v = t • u` with `t > 0` put the fourth vertex strictly beyond `R`:
`‖u + v‖ > ‖u‖` for `u ≠ 0`, so `Y` is never between `P` and `R` and
never collapses to `P`.  This matches the exact acute collinear-escape
regression in PR #320 (`docs/acute-angle-zero-escape.md`). -/
theorem same_ray_sum_norm_gt {u v : ℂ} {t : ℝ}
    (ht : 0 < t) (hu : u ≠ 0) (hv : v = (t : ℂ) * u) :
    ‖u‖ < ‖u + v‖ ∧ u + v ≠ 0 := by
  have hsum : u + v = ((1 + t : ℝ) : ℂ) * u := by
    rw [hv]; push_cast; ring
  have hnorm : ‖u + v‖ = (1 + t) * ‖u‖ := by
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < 1 + t)]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  constructor
  · rw [hnorm]; nlinarith
  · intro h
    rw [h] at hnorm
    simp only [norm_zero] at hnorm
    have : (0:ℝ) < (1 + t) * ‖u‖ := by positivity
    linarith

end SquarePeg.RectangleDiagonal
