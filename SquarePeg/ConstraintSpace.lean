import Mathlib

namespace SquarePeg

/-!
Algebraic and order-theoretic support for C4-B K50–K96 and C4-C.
These theorems do not assert the geometric extraction, Jordan topology,
degree, area formula, or the emptiness of the feasibility space.
-/

/-- Equal sum of squared radii for the two diagonals. -/
theorem c4c_radius_identity (x y u v : ℝ) :
    (x+u)^2+(y+v)^2 + ((x-u)^2+(y-v)^2) =
      (x-v)^2+(y+u)^2 + ((x+v)^2+(y-u)^2) := by ring

/-- Pointwise square action identity, for position and derivative
    coordinates of the midpoint and half diagonal. -/
theorem c4c_action_identity (x y u v X Y U V : ℝ) :
    ((x+u)*(Y+V)-(y+v)*(X+U)) +
    ((x-u)*(Y-V)-(y-v)*(X-U)) =
    ((x-v)*(Y+U)-(y+u)*(X-V)) +
    ((x+v)*(Y-U)-(y-u)*(X+V)) := by ring

/-- Equal and opposite diagonal-completion Jacobians in endpoint coordinates. -/
theorem c4c_diagonal_jacobians (u v x y : ℝ) :
    ((u+v)*(y+x)-(v-u)*(x-y))/4 = (u*x+v*y)/2 ∧
    ((u-v)*(y-x)-(v+u)*(x+y))/4 = -(u*x+v*y)/2 := by
  constructor <;> ring

/-- Equal side-completion Jacobians. -/
theorem c4c_side_jacobians (u v x y : ℝ) :
    v*(y+x)-(-u)*(x-y) = (u+v)*x+(v-u)*y := by ring

theorem c4c_covariance_lower (a b d : ℝ) (h : a+b=1) :
    1/2 ≤ a^2+b^2+2*d^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg d]

/-- K65: cancellation bound for two indicator values. -/
theorem c4c_indicator_difference (x y : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |x-y| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith

/-- K76: quantitative separation from an antipodal mismatch. -/
theorem c4c_antipodal_separation (mu d R e f : ℝ)
    (hd : 0 < d) (hR : 0 ≤ R)
    (h : mu ≤ e+f) (hf : f ≤ R/d*e) :
    mu*d/(d+R) ≤ e := by
  apply (div_le_iff₀ (by linarith : 0 < d+R)).2
  have h1 := mul_le_mul_of_nonneg_right h hd.le
  have h2 := mul_le_mul_of_nonneg_right hf hd.le
  have he : R/d*e*d = R*e := by field_simp [ne_of_gt hd] <;> ring
  rw [he] at h2
  nlinarith only [h1,h2]

/-- K79: radial gaps in a localized exact triple family. The
    bound 1/6 is a rational sufficient bound below 3-2 sqrt(2). -/
theorem c4c_local_radial_gaps (m R e k : ℝ)
    (hm : 0 < m) (hR : m ≤ R) (he : 0 ≤ e)
    (he' : 6*e < m) (hk : 7/5 ≤ k) :
    R+e < k*(R-e) ∧ m+e < k*(m-e) := by
  have hm' : 0 ≤ m-e := by linarith
  have hR' : 0 ≤ R-e := by linarith
  have h1 := mul_le_mul_of_nonneg_right hk hm'
  have h2 := mul_le_mul_of_nonneg_right hk hR'
  constructor <;> linarith

/-- K84/K88: an area separated from the next period pays a
    proportional distance to either endpoint of the period. -/
theorem c4c_layer_quantization (S c a : ℝ)
    (hS : 0 < S) (hc : 0 ≤ c) (ha : 0 ≤ a) (ha' : a ≤ S-c) :
    c*a ≤ S*min a (S-a) := by
  have hcS : c ≤ S := by linarith
  rcases le_total a (S-a) with h | h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right hcS ha
  · rw [min_eq_right h]
    have h1 := mul_le_mul_of_nonneg_left (show c ≤ S-a by linarith) hS.le
    have h2 := mul_le_mul_of_nonneg_left (show a ≤ S by linarith) hc
    nlinarith only [h1,h2]

/-- K87: discrete second difference of an affine weight is zero. -/
theorem c4c_affine_second_difference (m a b : ℝ) :
    (a*m+b)+(a*(m+2)+b)-2*(a*(m+1)+b)=0 := by ring

/-- K91: the signed layer rounding error less than one period
    forces the exact integer difference. -/
theorem c4c_integer_rounding (z : ℤ) (h : |z-1| < 1) : z=1 := by
  have h₁ := (abs_lt.mp h).1
  have h₂ := (abs_lt.mp h).2
  omega

/-- K93: the disk-envelope estimate from the square radial balance. -/
theorem c4c_envelope (A B C D R m : ℝ)
    (h : A+B=C+D) (hA : A ≤ R) (hB : B ≤ R) (hC : m ≤ C) :
    D ≤ 2*R-m := by linarith

/-- Finite metric profile example, with all error bounds squared. -/
theorem c4c_four_point_rational_certificate :
    let h : ℝ := ((72/100)^2-(69/100)^2)/2
    h^2+(25/1000)^2 < (4/100)^2 ∧
      (2*h)^2+(44/1000)^2 < (69/100)^2 ∧
      (475/1000)^2 ≤ (69/100)^2-1/4-h^2 ∧
      (72/100)^2-1/4 ≤ (519/1000)^2 := by
  norm_num

/-- The exact integer/rational checker margin 7a/4 is safe
    for any completion displacement e with 2e² ≤ a². -/
theorem c4c_checker_margin (a e : ℝ) (ha : 0 < a) (he : 0 ≤ e)
    (h : 2*e^2 ≤ a^2) : a+e < 7*a/4 := by
  by_contra hn
  have hb : 3*a/4 ≤ e := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ e+3*a/4 by linarith)
  nlinarith [mul_pos ha ha]

/-- Local graph bound from the two endpoint Lipschitz estimates.
    l and r are the nonnegative horizontal distances to the endpoints. -/
theorem c4c_graph_strip (y y0 v k u l r : ℝ)
    (hs : l+r=2*u) (h₁ : |y-(y0+v)| ≤ k*l)
    (h₂ : |y-(y0-v)| ≤ k*r) :
    |y-y0| ≤ k*u := by
  obtain ⟨h₁a,h₁b⟩ := abs_le.mp h₁
  obtain ⟨h₂a,h₂b⟩ := abs_le.mp h₂
  have hsum : k*l+k*r=2*(k*u) := by
    rw [← mul_add, hs]
    ring
  apply abs_le.mpr
  constructor <;> linarith

/-- The local graph strip puts the two perpendicular completions
    on opposite sides whenever k<1. -/
theorem c4c_graph_straddle (gC gD y0 k u : ℝ)
    (hu : 0 < u) (hk : k < 1)
    (hC : |gC-y0| ≤ k*u) (hD : |gD-y0| ≤ k*u) :
    gC < y0+u ∧ y0-u < gD := by
  have h := mul_lt_mul_of_pos_right hk hu
  obtain ⟨hCa,hCb⟩ := abs_le.mp hC
  obtain ⟨hDa,hDb⟩ := abs_le.mp hD
  constructor <;> linarith

/-- At slope one an upper completion contact requires a horizontal chord. -/
theorem c4c_borderline_tent (u v : ℝ)
    (h₁ : u-v ≤ u+v) (h₂ : u+v ≤ u-v) : v=0 := by linarith

/-- The two weak same-side barriers intersect only at simultaneous zero. -/
theorem c4c_two_barriers (a b : ℝ)
    (hp : 0 ≤ a ∧ 0 ≤ b) (hn : a ≤ 0 ∧ b ≤ 0) :
    a=0 ∧ b=0 := by
  exact ⟨le_antisymm hn.1 hp.1, le_antisymm hn.2 hp.2⟩

/-- A continuous real phase with swapped endpoint values has a zero.
    The existence of the global real phase on chord space is separate. -/
theorem c4c_exchange_zero (h : ℝ → ℝ)
    (hc : Continuous h) (hs : h 1 = -h 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 := by
  by_cases hp : h 0 ≤ 0
  · have hz : (0 : ℝ) ∈ Set.Icc (h 0) (h 1) := ⟨hp, by linarith⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn hz
    exact ⟨t, ht, he⟩
  · have hn : Continuous (fun t => -h t) := hc.neg
    have hz : (0 : ℝ) ∈ Set.Icc (-h 0) (-h 1) := by
      constructor <;> linarith
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ 1 by norm_num) hn.continuousOn hz
    change -h t = 0 at he
    exact ⟨t, ht, by linarith only [he]⟩

/-- If a continuous phase reaches zero and magnitude at least b, it
    attains every intervening magnitude on the intervening time interval. -/
theorem c4c_phase_levels (h : ℝ → ℝ) (s t b : ℝ)
    (hc : Continuous h) (hs : h s = 0) (hb : 0 ≤ b)
    (ht : b ≤ |h t|) :
    ∃ z ∈ Set.Icc (min s t) (max s t), |h z| = b := by
  have ha : Continuous (fun z => |h z|) := hc.abs
  rcases le_total s t with hst | hts
  · have hz : b ∈ Set.Icc (|h s|) (|h t|) := by
      rw [hs, abs_zero]
      exact ⟨hb, ht⟩
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc hst ha.continuousOn hz
    exact ⟨z, by simpa [min_eq_left hst, max_eq_right hst] using hz', he⟩
  · have hn : Continuous (fun z => -|h z|) := ha.neg
    have hz : -b ∈ Set.Icc (-|h t|) (-|h s|) := by
      rw [hs, abs_zero, neg_zero]
      exact ⟨neg_le_neg ht, neg_nonpos.mpr hb⟩
    obtain ⟨z, hz', he⟩ := intermediate_value_Icc hts hn.continuousOn hz
    refine ⟨z, ?_, ?_⟩
    · simpa [min_eq_right hts, max_eq_left hts] using hz'
    · change -|h z| = -b at he
      linarith only [he]


/-- For exact triples of opposite fourth signs at a common scale,
    the nonzero signed residual in each triple has magnitude at
    least mu. Their squared residual separation is at least 2mu²,
    even if the zero coordinates differ. -/
theorem c4c_opposite_triple_residual (a b c d mu : ℝ)
    (hm : 0 ≤ mu)
    (hp : (a ≥ mu ∧ b = 0) ∨ (a = 0 ∧ b ≥ mu))
    (hn : (c ≤ -mu ∧ d = 0) ∨ (c = 0 ∧ d ≤ -mu)) :
    2*mu^2 ≤ (a-c)^2+(b-d)^2 := by
  rcases hp with ⟨ha, rfl⟩ | ⟨rfl, hb⟩ <;>
    rcases hn with ⟨hc, rfl⟩ | ⟨rfl, hd⟩
  · have h := mul_nonneg (show 0 ≤ a-c-2*mu by linarith)
        (show 0 ≤ a-c+2*mu by linarith)
    nlinarith only [h, sq_nonneg mu]
  · have h1 := mul_nonneg (sub_nonneg.mpr ha)
        (show 0 ≤ a+mu by linarith)
    have h2 := mul_nonneg (show 0 ≤ -d-mu by linarith)
        (show 0 ≤ -d+mu by linarith)
    nlinarith only [h1,h2]
  · have h1 := mul_nonneg (sub_nonneg.mpr hb)
        (show 0 ≤ b+mu by linarith)
    have h2 := mul_nonneg (show 0 ≤ -c-mu by linarith)
        (show 0 ≤ -c+mu by linarith)
    nlinarith only [h1,h2]
  · have h := mul_nonneg (show 0 ≤ b-d-2*mu by linarith)
        (show 0 ≤ b-d+2*mu by linarith)
    nlinarith only [h, sq_nonneg mu]

/-- The residual separation transfers to the endpoint matching
    metric when the completion map has the squared-distance bound. -/
theorem c4c_opposite_triple_endpoint_gap (mu eA eB : ℝ)
    (hm : 0 ≤ mu) (hA : 0 ≤ eA) (hB : 0 ≤ eB)
    (h : 2*mu^2 ≤ eA^2+eB^2) :
    mu ≤ max eA eB := by
  by_contra hn
  have ha : eA < mu := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hn)
  have hb : eB < mu := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hn)
  have ha' := mul_pos (sub_pos.mpr ha) (show 0 < mu+eA by linarith)
  have hb' := mul_pos (sub_pos.mpr hb) (show 0 < mu+eB by linarith)
  nlinarith only [ha',hb',h]


/-- Connected sets with an absolute phase level H>0 cannot
    contain both signed phases. This uses Mathlib's connected-set
    intermediate value theorem, not a continuous path selection. -/
theorem c4c_connected_absolute_level_no_opposite
    {X : Type*} [TopologicalSpace X] (K : Set X) (f : X → ℝ)
    (hK : IsPreconnected K) (hf : ContinuousOn f K)
    (H : ℝ) (hH : 0 < H)
    (habs : ∀ x ∈ K, |f x| = H)
    (p q : X) (hp : p ∈ K) (hq : q ∈ K)
    (hm : f p = -H) (hplus : f q = H) : False := by
  have hz : (0 : ℝ) ∈ Set.Icc (f p) (f q) := by
    rw [hm, hplus]
    exact ⟨by linarith, hH.le⟩
  obtain ⟨x, hx, he⟩ := hK.intermediate_value hp hq hf hz
  have h := habs x hx
  rw [he, abs_zero] at h
  linarith

/-- Once a connected exact-length family is constructed and both
    extreme phase witnesses are in it, every intermediate signed
    phase is attained in the SAME family. -/
theorem c4c_connected_phase_range
    {X : Type*} [TopologicalSpace X] (K : Set X) (f : X → ℝ)
    (hK : IsPreconnected K) (hf : ContinuousOn f K)
    (H : ℝ) (p q : X) (hp : p ∈ K) (hq : q ∈ K)
    (hm : f p = -H) (hplus : f q = H) :
    Set.Icc (-H) H ⊆ f '' K := by
  rw [← hm, ← hplus]
  exact hK.intermediate_value hp hq hf


/-- The fixed-length square vertex displacement from either genuine endpoint.
    The variables are the two coordinates of the genuine diagonal vector. -/
theorem c4c_local_completion_displacement (u v : ℝ) :
    ((u-v)/2)^2+((u+v)/2)^2 = (u^2+v^2)/2 := by ring

/-- Scalar connector cost, after the index-kernel bound and closing-segment
    estimate have been independently justified. -/
theorem c4c_local_connector_cost (c R L chi : ℝ)
    (hR : 0 < R) (h : c/4 ≤ R*(L+chi)) (hchi : chi ≤ 3*R) :
    c/(4*R)-3*R ≤ L := by
  have hden : 0 < 4*R := by linarith
  have h1 : c/(4*R) ≤ L+chi := by
    apply (div_le_iff₀ hden).2
    nlinarith only [h]
  linarith


/-- Two triples with different genuine completion labels are separated
    in residual coordinates, regardless of the signs of their fourth
    residuals. The geometric cutoff and Lipschitz transfer are separate. -/
theorem c4c_different_contact_labels (a b mu : ℝ)
    (hm : 0 ≤ mu) (ha : mu ≤ |a|) (hb : mu ≤ |b|) :
    2*mu^2 ≤ a^2+b^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ |a|+mu by linarith [abs_nonneg a])
  have h2 := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ |b|+mu by linarith [abs_nonneg b])
  nlinarith only [h1,h2,sq_abs a,sq_abs b]

/-- The gap between selected C-hit indices forces an intermediate
    D membership change when the depth discrepancy is bounded. -/
theorem c4c_cap_depth_step (r m d0 d1 : ℤ)
    (h0 : |d0-r| ≤ m) (h1 : |d1-(r+2*m+2)| ≤ m) :
    d0 < r+m+1 ∧ r+m+1 < d1 := by
  obtain ⟨h0a,h0b⟩ := abs_le.mp h0
  obtain ⟨h1a,h1b⟩ := abs_le.mp h1
  constructor <;> omega


/-- The inverse of the anchored completion similarity doubles
    squared distances; the other sign follows by reflection. -/
theorem c4c_seam_inverse_radius (x y : ℝ) :
    (x-y)^2+(x+y)^2=2*(x^2+y^2) := by ring

/-- Perpendicular bisector identity in coordinates relative to q. -/
theorem c4c_seam_bisector (p₁ p₂ b₁ b₂ t : ℝ) :
    2*(( (p₁+b₁)/2+t*(p₂-b₂))*(b₁-p₁) +
       ((p₂+b₂)/2+t*(b₁-p₁))*(b₂-p₂)) =
      b₁^2+b₂^2-(p₁^2+p₂^2) := by ring

/-- A seam hit on a completion segment confines the genuine endpoint
    radius to within twice the seam radius of the fixed anchor radius. -/
theorem c4c_seam_radial_gap (x r d L : ℝ)
    (hx : 0 ≤ x) (hr : 0 < r) (hd : 0 ≤ d)
    (hL : L ≤ x+r) (h : |x^2-r^2| ≤ 2*d*L) :
    |x-r| ≤ 2*d := by
  have hp : 0 < x+r := by linarith
  have he : |x^2-r^2|=|x-r| * (x+r) := by
    rw [show x^2-r^2=(x-r)*(x+r) by ring, abs_mul, abs_of_pos hp]
  rw [he] at h
  have hb := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*d by linarith)
  by_contra hn
  have hs := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hp
  exact (not_lt_of_ge (h.trans hb)) hs


/-- Two visits in the same target disk violate an inverse-continuity
    lower bound if their total error is too small. -/
theorem c4c_two_route_separation (b d e₁ e₂ : ℝ)
    (h₁ : e₁ ≤ 2*d) (h₂ : e₂ ≤ 2*d)
    (hsep : b ≤ e₁+e₂) (h : 4*d < b) : False := by
  linarith

/-- A point within d of both perpendicular supporting lines
    is within squared distance 2d² of their common vertex. -/
theorem c4c_edge_corner_bound (x y d : ℝ)
    (hd : 0 ≤ d) (hx : |x| ≤ d) (hy : |y| ≤ d) :
    x^2+y^2 ≤ 2*d^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ d+|x| by linarith [abs_nonneg x])
  have h2 := mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ d+|y| by linarith [abs_nonneg y])
  nlinarith only [h1,h2,sq_abs x,sq_abs y]

/-- The small-square bypass via the fixed anchor has clearance. -/
theorem c4c_small_square_bypass (r s d : ℝ)
    (hr : 3*d < r) (hs : s ≤ 2*d) : d < r-s := by linarith

/-- A parameter budget of one excludes too many separated changes. -/
theorem c4c_parameter_budget (k : ℕ) (eta : ℝ)
    (h : (k : ℝ)*eta < 1) (hbad : 1 ≤ (k : ℝ)*eta) : False :=
  (not_le_of_gt h) hbad


/-- Integer label incompatibility, once a genuine Jordan crosscut
    has provided two labels with difference at most one turn. -/
theorem c4c_turn_label_gap (a b : ℤ)
    (hcross : |a-b| ≤ 1) (hgap : 2 ≤ |a-b|) : False := by omega

/-- The common choice of angular branch cancels from the label difference. -/
theorem c4c_turn_label_cancellation (a b x y T : ℝ)
    (ha : a=x+T) (hb : b=y+T) : a-b=x-y := by linarith


/-- Equal pushed midpoints give an explicit normal form for the
    two genuine endpoints of either colliding chord. -/
theorem c4c_pushed_midpoint_normal_form (m d x l : ℂ)
    (h : m-l*d=x) :
    m-d=x-(1-l)*d ∧ m+d=x+(1+l)*d := by
  rw [← h]
  constructor <;> ring

/-- Fourth-power coincidence restricts the direction to one of
    four roots. This is algebra only, not a collision existence theorem. -/
theorem c4c_fourth_root_collision (d e : ℂ)
    (h : e^4=d^4) :
    e=d ∨ e = -d ∨ e=Complex.I*d ∨ e = -(Complex.I*d) := by
  have hf : (e-d)*(e+d)*(e^2+d^2)=0 := by
    calc
      (e-d)*(e+d)*(e^2+d^2)=e^4-d^4 := by ring
      _=0 := by rw [h, sub_self]
  rcases mul_eq_zero.mp hf with h1 | h2
  · rcases mul_eq_zero.mp h1 with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · apply Or.inr; apply Or.inl
      calc
        e = (e+d)-d := by ring
        _ = -d := by rw [hb, zero_sub]
  · have hi : (e-Complex.I*d)*(e+Complex.I*d)=0 := by
      calc
        (e-Complex.I*d)*(e+Complex.I*d)=e^2-(Complex.I*d)^2 := by ring
        _=e^2+d^2 := by rw [mul_pow, Complex.I_sq]; ring
        _=0 := h2
    rcases mul_eq_zero.mp hi with ha | hb
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp ha)))
    · apply Or.inr; apply Or.inr; apply Or.inr
      calc
        e = (e+Complex.I*d)-Complex.I*d := by ring
        _ = -(Complex.I*d) := by rw [hb, zero_sub]

/-- The two parallel bases of the perpendicular-diagonal collision
    have squared length difference 8*l*r². -/
theorem c4c_trapezoid_base_gap (r l : ℝ) :
    2*((1+l)*r)^2-2*((1-l)*r)^2=8*l*r^2 := by ring

/-- A translated perpendicular diagonal approximates the missing
    completion with squared error 2*l² times half-length squared. -/
theorem c4c_trapezoid_completion_error (x y l : ℝ) :
    (l*(x+y))^2+(l*(y-x))^2=2*l^2*(x^2+y^2) := by ring

/-- Clearance enforces a positive normalized trapezoid asymmetry. -/
theorem c4c_trapezoid_asymmetry (r l mu : ℝ)
    (hr : 0 < r) (h : mu ≤ Real.sqrt 2 * r * l) :
    mu/(Real.sqrt 2*r) ≤ l := by
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hr)).2
  calc
    mu ≤ Real.sqrt 2*r*l := h
    _ = l*(Real.sqrt 2*r) := by ring


/-- A collision coefficient is determined by the chord pair. -/
theorem c4g_coefficient_unique (m m' d d' k : ℂ)
    (hd : d ≠ d') (h : m-k*d=m'-k*d') :
    k=(m-m')/(d-d') := by
  apply (eq_div_iff (sub_ne_zero.mpr hd)).2
  linear_combination -h

/-- First endpoint coincidence is precisely the coefficient one. -/
theorem c4g_first_anchor_coefficient (x d e k : ℂ) (hne : d ≠ e) :
    x-(1-k)*d=x-(1-k)*e ↔ k=1 := by
  constructor
  · intro h
    have hz : (1-k)*(d-e)=0 := by linear_combination -h
    rcases mul_eq_zero.mp hz with ha | hb
    · exact (sub_eq_zero.mp ha).symm
    · exact (hne (sub_eq_zero.mp hb)).elim
  · rintro rfl
    ring

/-- Second endpoint coincidence is precisely the coefficient minus one. -/
theorem c4g_second_anchor_coefficient (x d e k : ℂ) (hne : d ≠ e) :
    x+(1+k)*d=x+(1+k)*e ↔ k = -1 := by
  constructor
  · intro h
    have hz : (1+k)*(d-e)=0 := by linear_combination h
    rcases mul_eq_zero.mp hz with ha | hb
    · linear_combination ha
    · exact (hne (sub_eq_zero.mp hb)).elim
  · rintro rfl
    ring

/-- For oppositely directed chords the swapped endpoint discrepancies
    coincide, including for complex rather than real deformation. -/
theorem c4g_parallel_swap_error (x d k : ℂ) :
    (x-(1-k)*d)-(x+(1+k)*(-d))=2*k*d ∧
    (x+(1+k)*d)-(x-(1-k)*(-d))=2*k*d := by
  constructor <;> ring


/-- Endpoint differences for complex collar collisions. -/
theorem c4g_same_endpoint_factors (x d e k : ℂ) :
    (x-(1-k)*d)-(x-(1-k)*e)=(k-1)*(d-e) ∧
    (x+(1+k)*d)-(x+(1+k)*e)=(k+1)*(d-e) := by
  constructor <;> ring

/-- Cross-endpoint differences using the coincidence coefficient c. -/
theorem c4g_cross_endpoint_factors (x d e k c : ℂ)
    (h : c*(d-e)=d+e) :
    (x-(1-k)*d)-(x+(1+k)*e)=(k-c)*(d-e) ∧
    (x+(1+k)*d)-(x-(1-k)*e)=(k+c)*(d-e) := by
  constructor
  · linear_combination h
  · linear_combination -h

/-- The cross-endpoint coincidence coefficient is zero for parallel
    collision pairs and I for the positive perpendicular pair. -/
theorem c4g_cross_coefficients (d : ℂ) :
    (0 : ℂ)*(d-(-d))=d+(-d) ∧
    Complex.I*(d-Complex.I*d)=d+Complex.I*d := by
  constructor
  · ring
  · calc
      Complex.I*(d-Complex.I*d)=Complex.I*d-Complex.I^2*d := by ring
      _=d+Complex.I*d := by rw [Complex.I_sq]; ring


/-- Four root representatives have genuine endpoint offsets forming
    quarter rotations about the common pushed midpoint. -/
theorem c4g_four_root_endpoint_rotation (x d k : ℂ) :
    (x+(1+k)*(Complex.I*d))-x=Complex.I*((x+(1+k)*d)-x) ∧
    (x+(1+k)*(-d))-x=-((x+(1+k)*d)-x) ∧
    (x+(1+k)*(-(Complex.I*d)))-x=-(Complex.I*((x+(1+k)*d)-x)) := by
  constructor
  · ring
  constructor <;> ring

/-- At least one of the two endpoint multipliers has squared norm
    at least one. Coordinate version, independent of geometry. -/
theorem c4g_endpoint_radius_choice (a b : ℝ) :
    1 ≤ max ((1-a)^2+b^2) ((1+a)^2+b^2) := by
  by_cases h : 0 ≤ a
  · apply le_trans _ (le_max_right _ _)
    nlinarith [sq_nonneg a, sq_nonneg b]
  · apply le_trans _ (le_max_left _ _)
    nlinarith [sq_nonneg a, sq_nonneg b]

/-- For parallel collision witnesses, exchanging cross-pairs gives
    the reciprocal collision coefficient when the forward orders agree. -/
theorem c4g_reciprocal_collision (x d k : ℂ)
    (hk : k ≠ 0) :
    (x-d)-(1/k)*(-k*d)=(x+d)-(1/k)*(k*d) := by
  field_simp [hk] <;> ring

/-- The exact cross-pair midpoints and half-diagonals. -/
theorem c4g_parallel_cross_pairs (x d k : ℂ) :
    ((x+(k-1)*d)+(x-(k+1)*d))/2=x-d ∧
    ((x-(k+1)*d)-(x+(k-1)*d))/2=-k*d ∧
    ((x-(k-1)*d)+(x+(k+1)*d))/2=x+d ∧
    ((x+(k+1)*d)-(x-(k-1)*d))/2=k*d := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Scalar form of complementary-pair midpoint repulsion. -/
theorem c4g_complementary_pair_gap (mu sep : ℝ)
    (h : mu ≤ sep/2) : 2*mu ≤ sep := by linarith


/-- A perpendicular nonzero pair of directions in the same midpoint
    fiber supplies all four square vertices on the original set. -/
theorem c4g_midpoint_quarter_match (G : Set ℂ) (m v : ℂ)
    (hv : v ≠ 0)
    (h₁ : m+v ∈ G ∧ m-v ∈ G)
    (h₂ : m+Complex.I*v ∈ G ∧ m-Complex.I*v ∈ G) :
    ∃ d : ℂ, d ≠ 0 ∧ m+d ∈ G ∧ m-d ∈ G ∧
      m+Complex.I*d ∈ G ∧ m-Complex.I*d ∈ G :=
  ⟨v, hv, h₁.1, h₁.2, h₂.1, h₂.2⟩

/-- The antipodal diagonal pairs of a parallel collision
    belong to a common midpoint fiber. -/
theorem c4g_parallel_midpoint_fiber (x d k : ℂ) :
    ((x+(k-1)*d)+(x-(k-1)*d))/2=x ∧
    ((x+(k+1)*d)+(x-(k+1)*d))/2=x := by
  constructor <;> ring

/-- Integer boundary-degree obstruction, after the topology has
    independently justified the doubling of the Möbius core degree. -/
theorem c4g_boundary_degree_parity (n : ℤ) : 2*n ≠ 1 := by omega


/-- The finite parity support for the three-odd-piece alternative.
    Actual local homological degree and its additivity are separate. -/
theorem c4g_midpoint_three_odd (a b c : ℕ)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (ht : (a+b+c) % 2 = 1) :
    c % 2 = 1 := by omega

/-- An odd local midpoint branch over an exterior point forces
    an odd complementary branch when the total degree is even. -/
theorem c4g_midpoint_exterior_pair (a b : ℕ)
    (ha : a % 2 = 1) (ht : (a+b) % 2 = 0) :
    b % 2 = 1 := by omega


/-- Reflecting a genuine endpoint about a reference point rather than
    its actual chord midpoint changes the reflected point by twice
    the displacement of the midpoint. -/
theorem c4g_boundary_reflection_error (p m q b : ℂ)
    (h : q+b=2*m) : (2*p-q)-b=2*(p-m) := by
  linear_combination -h

/-- Squared-distance form of the reflection error. -/
theorem c4g_boundary_reflection_error_sq (x y : ℝ) :
    (2*x)^2+(2*y)^2=4*(x^2+y^2) := by ring

/-- Core phase defect over one oriented boundary gap, in turn units. -/
theorem c4g_boundary_phase_defect (a b la lb na nb : ℝ)
    (ha : 2*a-la=na) (hb : 2*b-lb=nb) :
    lb-la=2*(b-a)-(nb-na) := by linarith

/-- The positive fixed-curve reflection defect bounds the diameter
    of every nonzero-defect arc once geometric coverage is proved. -/
theorem c4g_boundary_defect_diameter (eta delta : ℝ)
    (h : eta ≤ 2*delta) : eta/2 ≤ delta := by linarith


/-- The integer boundary defect is bounded by the two possible
    endpoint-order offsets, once the geometric limit analysis is proved. -/
theorem c4g_defect_order_bound (a b k : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (hk : k = a-b) : -2 ≤ k ∧ k ≤ 2 := by omega

/-- A positive defect must exit at one of the two outward order values. -/
theorem c4g_positive_defect_outward (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (h : 0 < a-b) : a=2 ∨ b=0 := by omega

/-- A two-unit defect forces both endpoint-order extremes. -/
theorem c4g_double_defect_extremes (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (h : a-b=2) : a=2 ∧ b=0 := by omega

/-- The endpoint-order integer is the difference between the
    constant ordered core lift and the collapsed boundary lift. -/
theorem c4g_order_defect_identity (c na nb ha hb : ℝ)
    (h₁ : ha=c-na) (h₂ : hb=c-nb) : nb-na=ha-hb := by linarith


/-- Comparing two oriented cut-triangle degrees recovers the
    local integer degree of the endpoint-separating pieces.
    The geometric degree formulas and orientation change are separate. -/
theorem c4g_cut_degree_difference (i a b dq dq' de : ℤ)
    (h₁ : dq = i-2*a) (h₂ : dq' = i-2*b)
    (h₃ : dq'-dq = -2*de) :
    de=b-a := by omega

/-- Opposite strict reflected-domain signs give an odd local
    degree after the cut comparison. -/
theorem c4g_cut_opposite_sign_odd (a b de : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hne : a ≠ b) (h : de=b-a) :
    de % 2 = 1 := by omega

/-- With an odd total, two distinct odd cells require an odd
    complementary group. The clopen partition is geometric. -/
theorem c4g_cut_third_odd (a b c : ℤ)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (ht : (a+b+c) % 2 = 1) :
    c % 2 = 1 := by omega

/-- The exact reflection equivalence underlying the open midpoint hull. -/
theorem c4g_midpoint_reflection_equiv (U : Set ℂ) (p : ℂ) :
    (∃ x ∈ U, 2*p-x ∈ U) ↔
      (∃ x ∈ U, ∃ y ∈ U, (x+y)/2=p) := by
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x,hx,2*p-x,hy,?_⟩
    ring
  · rintro ⟨x,hx,y,hy,h⟩
    refine ⟨x,hx,?_⟩
    have he : 2*p-x=y := by linear_combination -2*h
    rw [he]
    exact hy



/-- Once persistence of the strict reflection type has independently
    excluded mixed endpoint-order types, the integer defect is even. -/
theorem c4g_reflection_type_even_defect (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (ht : a = 1 ↔ b = 1) : a-b = -2 ∨ a-b = 0 ∨ a-b = 2 := by
  omega

/-- If Type A is excluded at both ends of every remote interval,
    the surviving Type B endpoint integers give zero defect. -/
theorem c4g_type_b_zero_defect (a b k : ℤ)
    (ha : a = 1) (hb : b = 1) (hk : k = a-b) : k = 0 := by
  omega

/-- The inward displacement and the reflection of the original
    boundary point lie on the same inward affine segment. -/
theorem c4g_inward_reflection (p x e : ℂ) :
    2*(p+e*(x-p))-p = p+(2*e)*(x-p) := by ring


/-- Scalar contribution of one limiting component to the loss of
    odd-degree multiplicity, after the topological grouping is proved. -/
theorem c4g_odd_merge_count (n : ℕ) : n = n % 2 + 2*(n/2) := by omega

/-- The odd-group complement enlarges an even collection when the
    total mod-two degree is one. -/
theorem c4g_even_collection_odd_complement (n c : ℕ)
    (hn : n % 2 = 0) (ht : (n+c) % 2 = 1) : c % 2 = 1 := by omega

/-- Coordinate identity behind the radial three-direction countermodel.
    A complex cube and its quarter-rotated counterpart cannot both have
    real part zero for a nonzero vector. -/
theorem c4g_cubic_quarter_identity (x y : ℝ) :
    (x^3-3*x*y^2)^2 + (y^3-3*x^2*y)^2 = (x^2+y^2)^3 := by ring


/-- A single cluster accounting for a loss of two odd groups
    contains precisely two or three incoming labels. -/
theorem c4g_loss_two_cluster_size (n : ℕ)
    (h : 2 * (n / 2) = 2) : n = 2 ∨ n = 3 := by omega

/-- An additional alternating pair above an odd finite multiplicity
    forces at least two additional odd groups. -/
theorem c4g_odd_max_amplification (m n : ℕ)
    (hm : m % 2 = 1) (hn : n % 2 = 1)
    (h : m + 1 ≤ n) : m + 2 ≤ n := by omega

/-- Finite cyclic-word certificate: the block labels of the
    five-group example, with positions indexed modulo ten. -/
def c4g_resistant_word : List ℕ := [0,2,1,3,2,4,3,0,4,1]

def c4g_cyclic_positions (s k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j => (s+j)%10)

def c4g_cyclic_labels (s k : ℕ) : Finset ℕ :=
  (c4g_cyclic_positions s k).image (fun j => c4g_resistant_word[j]!)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Exact finite certificate, not a geometric realizability theorem. -/
theorem c4g_resistant_word_no_paired_blocks :
    ∀ (s t : Fin 10) (k : Fin 6), 2 ≤ k.val →
      Disjoint (c4g_cyclic_positions s.val k.val)
        (c4g_cyclic_positions t.val k.val) →
      (c4g_cyclic_labels s.val k.val).card = k.val →
      c4g_cyclic_labels s.val k.val ≠ c4g_cyclic_labels t.val k.val := by
  decide


/-- The quotient Euler bound after the sphere graph and its
    orientation-preserving involution have been justified. -/
theorem c4g_planar_fixed_face_bound (m f q : ℤ)
    (h : 2*q = 2*m+2+f) (hχ : m-2*m+q ≤ 2) :
    f ≤ 2 := by omega

/-- Four bigons and at most two fixed faces leave at least
    two nonfixed bigons. The graph-theoretic premises are separate. -/
theorem c4g_planar_nonfixed_bigons (b f n : ℕ)
    (hb : 4 ≤ b) (hf : f ≤ 2) (h : b ≤ f+n) : 2 ≤ n := by
  omega

/-- Pairing all elements of one parity class contradicts its
    odd cardinality. The noncrossing/parity argument is separate. -/
theorem c4g_odd_class_not_paired (m n : ℕ)
    (hm : m % 2 = 1) : m ≠ 2*n := by omega


/-- An integer cut difference with even parity vanishes. -/
theorem c4g_even_cut_difference_zero (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : (b-a) % 2 = 0) : b-a = 0 := by omega

/-- An annihilating pair of unit integer charges has opposite signs. -/
theorem c4g_signed_pair_cancellation (a b : ℤ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (h : a+b = 0) : a = -b := by omega

/-- A finite collection of unit charges of total +1 has one
    more positive than negative contribution. -/
theorem c4g_signed_count_positive (p n m : ℤ)
    (hm : p+n=m) (h : p-n=1) : 2*p=m+1 ∧ 2*n=m-1 := by omega


/-- Inner sheet permutation squares to the identity. -/
theorem c4g_inner_sheet_double (a b : Bool) :
    (a,b) = ((b,a).2,(b,a).1) := rfl

/-- The outer signed swap squares to simultaneous sign reversal. -/
def c4g_outer_sheet (p : Bool × Bool) : Bool × Bool :=
  (p.2, !p.1)

theorem c4g_outer_sheet_double (a b : Bool) :
    c4g_outer_sheet (c4g_outer_sheet (a,b)) = (!a,!b) := rfl

theorem c4g_outer_double_no_fixed (a b : Bool) :
    c4g_outer_sheet (c4g_outer_sheet (a,b)) ≠ (a,b) := by
  cases a <;> cases b <;> decide

theorem c4g_outer_fourth (a b : Bool) :
    c4g_outer_sheet (c4g_outer_sheet
      (c4g_outer_sheet (c4g_outer_sheet (a,b)))) = (a,b) := by
  cases a <;> cases b <;> decide

/-- Opposite genuine pairs are the two distinct square diagonals. -/
theorem c4g_quarter_fold_pair_identity (v : ℂ) :
    (Complex.I*v)^4 = v^4 := by
  have hi : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2)^2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [mul_pow, hi, one_mul]


/-- The relative sweep index is one precisely for opposite
    boundary signs. The bundle degree calculation is paper-level. -/
theorem c4g_sweep_sign_index (d s : ℤ)
    (hd : d = 1 ∨ d = -1) (hs : s = 1 ∨ s = -1) :
    (1-d*s)/2 = (if d = s then 0 else 1) := by
  rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- Scalar identity underlying the weighted Klein midpoint
    boundary estimate. -/
theorem c4g_weighted_midpoint_error (a b p w t : ℝ)
    (h : w+t ≠ 0) :
    (w*a+t*b)/(w+t)-p =
      (w*(a-p)+t*(b-p))/(w+t) := by
  field_simp [h] <;> ring

/-- In each quarter-rotation completion, either endpoint has
    coefficient of squared modulus one half. -/
theorem c4g_completion_coefficient_norm :
    (1/2 : ℝ)^2+(1/2 : ℝ)^2=1/2 := by norm_num


/-- The genuine third vertex of a square is separated from either
    original diagonal endpoint by half the squared diagonal length. -/
theorem c4g_triple_length_squared (u v : ℝ) :
    (u+v)^2+(u-v)^2 = ((2*u)^2+(2*v)^2)/2 := by ring

/-- A positive lower bound for the third-contact distance excludes
    collapse of the diagonal. The geometric identification is separate. -/
theorem c4g_triple_protected_length (b l : ℝ)
    (hb : 0 < b) (hl : 0 ≤ l) (h : 2*b^2 ≤ l^2) :
    0 < l := by
  by_contra hn
  have hz : l = 0 := by linarith
  rw [hz] at h
  nlinarith [sq_pos_of_pos hb]


/-- An in-arc parameter offset tends to zero when the ordered
    endpoint separation tends to zero (scalar estimate). -/
theorem c4g_in_arc_offset_bound (u t e : ℝ)
    (hu : 0 < u) (hut : u < t) (hte : t ≤ e) :
    |u| ≤ e := by
  rw [abs_of_pos hu]
  linarith

/-- The complementary-arc offset tends to one when the ordered
    endpoint separation tends to one (scalar estimate). -/
theorem c4g_out_arc_offset_bound (u t e : ℝ)
    (hu : u < 1) (htu : t < u) (hte : 1-t ≤ e) :
    |u-1| ≤ e := by
  rw [abs_of_neg (sub_neg.mpr hu)]
  linarith

/-- The positive geometric size of each genuine triple is
    independent of which of the two perpendicular completions is used. -/
theorem c4g_fixed_type_length_identity (x y : ℝ) :
    (x-y)^2+(x+y)^2 = (x+y)^2+(y-x)^2 := by ring


/-- Scalar winding identity after the three genuine arc increments
    and signed interior triangle angles have been independently established.
    Angles here are measured in units of pi. -/
theorem c4g_three_arc_winding_sum (a b c x y z e : ℝ)
    (hs : a+b+c=1) (ht : x+y+z=1) :
    ((a-e*x)/2)+((b-e*y)/2)+((c-e*z)/2)=(1-e)/2 := by
  nlinarith [congrArg (fun t : ℝ => e*t) ht]

/-- A reversed cyclic triangle has nonzero total winding index. -/
theorem c4g_reversed_triple_nonzero (a b c : ℤ)
    (h : a+b+c=1) : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by omega

/-- If all indices but the middle-vertex index vanish for each of
    two distinct local middle labels, all three indices vanish. -/
theorem c4g_distinct_middle_zero (a b c : ℤ)
    (h₁ : b=0 ∧ c=0) (h₂ : a=0 ∧ c=0) :
    a=0 ∧ b=0 ∧ c=0 := by omega


/-- If every index transfer has only the closing-chord contribution,
    the two orientation signs agree. The index calculation is separate. -/
theorem c4g_winding_transfer_sign (a b c x y z e d : ℤ)
    (hn : 2*(a+b+c)=1-e) (hw : 2*(x+y+z)=1+d)
    (ha : x=a) (hb : y=b) (hc : z=c+e) : d=e := by omega

/-- A nonzero zero-sum triple of integers cannot have both leg
    entries zero. -/
theorem c4g_zero_sum_leg_index (a b c : ℤ)
    (h : a+b+c=0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by omega

/-- Unit total winding and zero leg indices fix the last index. -/
theorem c4g_unit_winding_exception (a b c : ℤ)
    (h : a+b+c=1) (ha : a=0) (hb : b=0) : c=1 := by omega


/-- The affine completion formula commutes with a homothety.
    Use on each perpendicular completion, in vector coordinates. -/
theorem c4g_nested_completion_affine (h a b r : ℝ) :
    (h+r*(a-h))+(h+r*(b-h))-(h+r*(a+b-2*h)) = h := by ring

/-- Squared distance from a leg endpoint to a proper
    contact on the other diagonal, in units of the half-length. -/
theorem c4g_nested_short_chord_bound (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1+(1-2*r)^2 ≤ 2 := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]

/-- Uniformly protected contact ratios give strict descent in length. -/
theorem c4g_nested_length_descent (r l : ℝ)
    (hr : 0 < r) (hr' : r < 1) (hl : 0 < l) :
    0 < r*l ∧ r*l < l := by
  exact ⟨mul_pos hr hl, by simpa using mul_lt_mul_of_pos_right hr' hl⟩


/-- A leg passing through an interior point with both endpoint
    distances at least r forces squared distance at least 5r^2
    to the opposite genuine triangle vertex. -/
theorem c4g_leg_eccentricity_bound (x y r : ℝ)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y) :
    5*r^2 ≤ y^2+(x+y)^2 := by
  have hy' : r^2 ≤ y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+r by linarith)]
  have hxy : (2*r)^2 ≤ (x+y)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ x+y-2*r by linarith)
      (show 0 ≤ x+y+2*r by linarith)]
  nlinarith

/-- All crossing-side chords of the nested four-contact
    configuration contract by a factor of at least sqrt(2). -/
theorem c4g_crossing_side_strict_bound (a y : ℝ)
    (ha : 0 < a) (hlo : -a < y) (hhi : y < a) :
    2*(a^2+y^2) < (2*a)^2 := by
  nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < a+y by linarith)]

/-- The normalized opposite vertex distance bound is strictly
    stronger than five when the crossing point is strictly between
    the original perpendicular endpoints. -/
theorem c4g_crossing_eccentricity_ratio (z : ℝ)
    (hlo : -1 < z) (hhi : z < 1) :
    5*(1+z^2) < 9+z^2 := by
  nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1+z by linarith)]


/-- Scalar endpoint estimate for a moving phase crossing.
    A common integer branch forces the endpoint difference. -/
theorem c4g_moving_phase_endpoint_difference (a b e k : ℝ)
    (ha : a-e=k) (hb : b-(1-e)=k) :
    b-a=1-2*e := by linarith

/-- A relative lift near collapse cannot span a protected
    phase interval when both endpoint values are small. -/
theorem c4g_moving_phase_gap_contradiction (a b e : ℝ)
    (he : e < 1/4) (ha : |a| < 1/4) (hb : |b| < 1/4)
    (h : b-a=1-2*e) : False := by
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  linarith

/-- The square diagonal is sqrt(2) times the covering leg;
    this scalar form records its squared protected length. -/
theorem c4g_incidence_squared_length (x y r : ℝ)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y) :
    8*r^2 ≤ 2*(x+y)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ x+y-2*r by linarith)
    (show 0 ≤ x+y+2*r by linarith)]


/-- The normalized far-ray circumcircle configuration has perpendicular
    A and B radii. The opposite pair has the same orthogonality. -/
theorem c4g_far_ray_orthogonal (x y u : ℝ) :
    x * (-u*y - (-u*y)) = 0 ∧
    (-u*y)*(x+u*y) + (-u*y)*(-(x+u*y)) = 0 := by
  constructor <;> ring

/-- Linear distance bound at the exact circumcircle angular target. -/
theorem c4g_far_ray_distance_bound (x y r s : ℝ)
    (hs : 0 ≤ s) (hx : r ≤ x) (hy : r ≤ y) :
    (1+s)*r ≤ x+s*y ∧ (1+s)*r ≤ s*x+y := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left hy hs]
  · linarith [mul_le_mul_of_nonneg_left hx hs]

/-- The robust box-corridor separation inequality is equivalent
    to a strict bound on the allowed boundary error. -/
theorem c4g_box_corridor_separation (b e s : ℝ)
    (h : (1+2*s)*e < b) :
    s*(b+e) < (1+s)*(b-e) := by
  nlinarith


/-- Signed power of an angular incidence point (the origin) with
    respect to the circumcircle of the square on the directed edge. -/
theorem c4g_circumcircle_power (a b c d k : ℝ)
    (hk : k = 1 ∨ k = -1) :
    ((a+c-k*(d-b))/2)^2 + ((b+d+k*(c-a))/2)^2 -
      ((c-a)^2+(d-b)^2)/2 =
      a*c+b*d-k*(a*d-b*c) := by
  rcases hk with rfl | rfl <;> ring

/-- A genuine subedge through the interior target is protected
    at both ends and is shorter than the missing full edge. -/
theorem c4g_missing_edge_subedge_bound (s x y r g : ℝ)
    (hx : r ≤ x) (hy : r ≤ y) (hg : 0 < g)
    (hs : x+y+g ≤ s) :
    2*r ≤ x+y ∧ x+y < s ∧ 2*r+g ≤ s := by
  constructor
  · linarith
  constructor <;> linarith

/-- Conservation of four cyclic edge increments: if both missing
    edge increments vanish, the genuine leg increments cancel. -/
theorem c4g_exterior_edge_conservation {G : Type*} [AddCommGroup G]
    (a b c d : G) (h : a+b+c+d=0) (hc : c=0) (hd : d=0) :
    b = -a := by
  have h' : a+b=0 := by simpa [hc, hd] using h
  calc
    b = (a+b)+(-a) := by abel
    _ = -a := by rw [h', zero_add]


/-- Quantitative shortening on a quarter-circle: a and s are the
    subchord and full chord lengths, d is the remaining chord length
    divided by sqrt(2). The law-of-cosines premise is separate. -/
theorem c4g_quarter_arc_subedge_gap (a d s : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (h : s^2=a^2+2*d^2+2*a*d) :
    a+d ≤ s := by
  by_contra! hn
  have hp : 0 < (a+d-s)*(a+d+s) := by
    exact mul_pos (sub_pos.mpr hn) (by linarith)
  nlinarith [sq_nonneg d]


/-- In the circular diameter example, every horizontal point of a
    common lens with radius strictly less than the diameter lies
    strictly inside the circle. This obstructs automatic connectivity
    of the closed exterior lens. -/
theorem c4g_lens_midline_strict (a d x : ℝ)
    (hd : d < 2*a) (hl : |x+a| ≤ d) (hr : |x-a| ≤ d) :
    |x| < a := by
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩


/-- An interior crosscut with a protected midpoint witness and
    a missing-completion clearance is shorter than the original
    perpendicular segment by that clearance. -/
theorem c4g_charged_crosscut_length (a b u v l c g m : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : c ≤ u) (hv : c ≤ v)
    (hg : 0 < g) (hgap : g ≤ a+b)
    (hl : l = a+u+v+b) (hm : l ≤ m) :
    2*c ≤ u+v ∧ u+v ≤ m-g ∧ u+v < m := by
  constructor
  · linarith
  constructor <;> linarith

/-- The difference of the two short-triangle lift defects is
    exactly the exterior-lens branch jump. -/
theorem c4g_crosscut_defect_difference (a b c d e : ℝ) :
    (a+e-b)-(c+e-d)=(a-c)-(b-d) := by ring


/-- The sum of forward and reciprocal lens jumps is exactly the
    alternating sum of the four short-edge symmetry defects. -/
theorem c4g_reciprocal_crosscut_identity
    (au av bu bv ua ub va vb : ℝ) :
    ((av-bv)-(au-bu))+((ub-vb)-(ua-va)) =
      (av+va)-(au+ua)+(bu+ub)-(bv+vb) := by ring

/-- Zero alternating symmetry defect forces a nonzero reciprocal
    jump whenever the original jump is nonzero. -/
theorem c4g_reciprocal_jump_nonzero (n m s : ℝ)
    (hn : n ≠ 0) (h : n+m=s) (hs : s=0) :
    m ≠ 0 := by
  intro hm
  apply hn
  linarith

/-- In a collinear triple with repeated last anchor, the defect
    reduces to the two-way symmetry defect of the shorter chord. -/
theorem c4g_repeated_anchor_defect (a b c : ℝ)
    (hc : c=0) :
    a+b-c=a+b := by rw [hc, sub_zero]


/-- Changing a lift by a constant integer on an exchange-invariant
    connected component cannot remove an odd symmetry defect. -/
theorem c4g_odd_exchange_defect (s k n : ℤ)
    (h : s = 2*k+1) : s+2*n ≠ 0 := by omega

/-- The centered real lift is odd under endpoint exchange. -/
theorem c4g_exchange_centered_lift (a b s : ℝ)
    (h : a+b=s) : a-s/2 = -(b-s/2) := by linarith

/-- The odd-contact parity transfer on two interval factors
    has the same terminal parity as its two successive reductions. -/
theorem c4g_contact_parity_transfer (a b c : ℤ)
    (hab : a % 2 = b % 2) (hbc : b % 2 = c % 2)
    (hc : c % 2 = 1) : a % 2 = 1 := by omega


/-- Telescoping the interval sign changes through a merged exterior
    cluster leaves only its initial and terminal signs. -/
theorem c4g_exterior_cluster_telescoping (a b c : ℤ) :
    ((a+b)+(b+c)) % 2 = (a+c) % 2 := by omega

/-- In an equivariant clopen partition, exchanged pairs contribute
    even degree. Odd total degree requires an invariant odd part. -/
theorem c4g_invariant_odd_partition (fixed paired total : ℤ)
    (h : total=fixed+2*paired) (ho : total % 2=1) :
    fixed % 2=1 := by omega


/-- The two opposite side-phase increments cancel after exchanging
    both perpendicular pairs. -/
theorem c4g_exchange_completion_parity_identity
    (ab ba cd dc ac bd : ℤ) :
    (cd-ab-bd+ac)+(dc-ba-ac+bd) = (cd+dc)-(ab+ba) := by ring

/-- Equal parity of the completion and original symmetry defects
    when the difference is twice an integer. -/
theorem c4g_exchange_completion_odd (s t n : ℤ)
    (h : t-s=2*n) (ho : s % 2=1) : t % 2=1 := by omega

/-- One protected exterior completion suffices for a strict
    reduction after a small common exterior push-off. -/
theorem c4g_exchange_strict_clearance_descent
    (e m mu eps : ℝ)
    (h : e ≤ m-mu+3*eps) (he : eps < mu/8) (hp : 0 < mu) :
    e < m := by linarith


/-- The parity label of a common exterior point reverses
    under exchange of an odd original chord. -/
theorem c4g_critical_exchange_parity_flip (s n n' : ℤ)
    (hs : s % 2 = 1) (h : n' = s-n) :
    n' % 2 ≠ n % 2 := by omega

/-- Antisymmetric genuine side lifts make the two lens jumps
    exactly reciprocal. -/
theorem c4g_antisymmetric_reciprocal_jump
    (au av bu bv ua ub va vb : ℝ)
    (h₁ : ua = -au) (h₂ : va = -av)
    (h₃ : ub = -bu) (h₄ : vb = -bv) :
    (ub-vb)-(ua-va) = -((av-bv)-(au-bu)) := by
  rw [h₁, h₂, h₃, h₄]
  ring

/-- Reciprocal odd jumps preserve odd parity. -/
theorem c4g_reciprocal_odd_charge (n m : ℤ)
    (h : m = -n) (hn : n % 2 = 1) :
    m % 2 = 1 := by omega


/-- Complementary interior winding labels sum to one, so their
    difference is odd and the signed arc degrees are opposite. -/
theorem c4g_interior_winding_charge (nc nd ip im : ℤ)
    (h : nc+nd=1) (hi : nd-nc=1+ip) (ht : ip+im=0) :
    (nd-nc) % 2 = 1 ∧ ip = -2*nc ∧ im = 2*nc := by omega

/-- The two alternating mixed-order pair counts have odd parity
    whenever the integer winding label is odd. -/
theorem c4g_alternating_mixed_order_parity (n : ℤ)
    (hn : n % 2 = 1) :
    (n*(2*n+1)) % 2 = 1 ∧ (n*(2*n-1)) % 2 = 1 := by
  have hp : n*(2*n+1) = n+2*(n*n) := by ring
  have hm : n*(2*n-1) = -n+2*(n*n) := by ring
  rw [hp, hm]
  omega

/-- Interior completion clearance makes every perpendicular
    genuine return pair strictly subcritical. -/
theorem c4g_interior_return_strict (l e delta w : ℝ)
    (hp : 0 < delta) (hl : l ≤ e) (hw : w ≤ l-2*delta) :
    w < e := by linarith


/-- The actual half-diagonal return is uniformly shorter
    in squared side distance when the missing vertex has clearance. -/
theorem c4g_half_diagonal_squared_gap (a z mu : ℝ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hm : 0 ≤ mu)
    (h : z ≤ a-mu) :
    mu*a ≤ 2*a^2-(a^2+z^2) := by
  have h₁ : 0 ≤ (a-z-mu)*(a+z) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ mu*z := mul_nonneg hm hz
  nlinarith

/-- The signed degree -1 ensures a locally defined sum of
    branch labels is unchanged by changing the local argument. -/
theorem c4g_signed_contact_lift_change (a n q degree : ℝ)
    (hd : degree = -1) :
    (a+q)-(n-q*degree)=a-n := by rw [hd]; ring

/-- Both genuine legs retain nonzero relative class when the
    original diagonal has trivial relative class. -/
theorem c4g_opposite_leg_nonzero {G : Type*} [AddGroup G]
    (a b : G) (hab : a+b=0) (ha : a ≠ 0) :
    b ≠ 0 := by
  intro hb
  exact ha (by simpa [hb] using hab)


/-- Reversing the two anchors and both winding centers preserves
    the difference of their winding indices. -/
theorem c4g_double_swap_winding (c d : ℤ) :
    (-d)-(-c)=c-d := by ring

/-- The genuine subsegment around the protected witness cannot
    collapse, and saturation forces both discarded gaps to vanish. -/
theorem c4g_separating_return_saturation
    (a b x y r l e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : r ≤ x) (hy : r ≤ y)
    (hl : l = a+x+y+b) (he : l ≤ e) :
    2*r ≤ x+y ∧ x+y ≤ e ∧
      (x+y=e → a=0 ∧ b=0 ∧ l=e) := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro hs
  exact ⟨by linarith, by linarith, by linarith⟩


/-- Outward perpendicular returns add the two genuine endpoint
    extensions. One protected extension gives a uniform increase. -/
theorem c4g_outward_transfer_gap (l x y mu w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : mu ≤ x ∨ mu ≤ y)
    (hw : w = l+x+y) :
    l+mu ≤ w := by
  rcases hg with h | h <;> linarith

/-- A finite sequence of outward returns cannot exceed the
    diameter once its cumulative positive gap exceeds the budget. -/
theorem c4g_outward_budget (M mu D w n : ℝ)
    (hg : D < M+n*mu) (hl : M+n*mu ≤ w) (hd : w ≤ D) :
    False := by linarith


/-- Twice the centered quadratic form of the explicit outside-sector
    ellipse countermodel. The physical center is (3/5,2/5). -/
def c4g_ellipse_form (x y : ℝ) : ℝ :=
    2*x^2-x*y+2*y^2

/-- The entire retained ellipse arc x >= 0, not merely its six named
    contacts, excludes every noncollapsed Euclidean square.
    Here p,q are the square-center coordinates relative to the ellipse
    center, and a,b are one half diagonal; the other is its quarter turn. -/
theorem c4g_ellipse_excursion_no_square
    (p q a b : ℝ)
    (hn : 0 < a^2+b^2)
    (h1 : c4g_ellipse_form (p+a) (q+b) = 4/5)
    (h2 : c4g_ellipse_form (p-a) (q-b) = 4/5)
    (h3 : c4g_ellipse_form (p-b) (q+a) = 4/5)
    (h4 : c4g_ellipse_form (p+b) (q-a) = 4/5)
    (hxa : 0 ≤ p+3/5+a) (hxa' : 0 ≤ p+3/5-a)
    (hxb : 0 ≤ p+3/5+b) (hxb' : 0 ≤ p+3/5-b) : False := by
  unfold c4g_ellipse_form at h1 h2 h3 h4
  have hA : (4*p-q)*a+(4*q-p)*b=0 := by
    linear_combination (1/2 : ℝ)*h1-(1/2 : ℝ)*h2
  have hB : -(4*p-q)*b+(4*q-p)*a=0 := by
    linear_combination (1/2 : ℝ)*h3-(1/2 : ℝ)*h4
  have hC : (4*p-q)*(a^2+b^2)=0 := by
    linear_combination a*hA-b*hB
  have hD : (4*q-p)*(a^2+b^2)=0 := by
    linear_combination b*hA+a*hB
  have hC0 := (mul_eq_zero.mp hC).resolve_right (ne_of_gt hn)
  have hD0 := (mul_eq_zero.mp hD).resolve_right (ne_of_gt hn)
  have hp : p=0 := by linarith
  have hq : q=0 := by linarith
  subst p
  subst q
  have hab : a*b=0 := by
    linear_combination (1/2 : ℝ)*h3-(1/2 : ℝ)*h1
  have hs : a^2+b^2=2/5 := by
    linear_combination (1/4 : ℝ)*h1+(1/4 : ℝ)*h3
  rcases mul_eq_zero.mp hab with ha | hb
  · subst a
    have hbnd := mul_nonneg hxb' hxb
    nlinarith only [hbnd,hs]
  · subst b
    have habnd := mul_nonneg hxa' hxa
    nlinarith only [habnd,hs]


/-- The finite cocycle obstruction for the two opposed contracting rotations.
    The maps are assumed to preserve the argument-lift domain, with the
    indicated constant integer corrections in turns. Equal fourth iterates
    are incompatible with these increments. The Jordan-domain inclusion and
    the existence of a continuous argument are separate topological inputs. -/
theorem c4g_opposed_contractions_no_lift {T : Type*} (x : T)
    (F G : T → T) (a : T → ℝ) (m n : ℤ)
    (hf : ∀ y, a (F y) - a y = (1 : ℝ)/8 + (m : ℝ))
    (hg : ∀ y, a (G y) - a y = -(1 : ℝ)/8 + (n : ℝ))
    (he : F (F (F (F x))) = G (G (G (G x)))) : False := by
  have hp : a (F (F (F (F x)))) - a x =
      4 * ((1 : ℝ)/8 + (m : ℝ)) := by
    linarith [hf x, hf (F x), hf (F (F x)), hf (F (F (F x)))]
  have hm : a (G (G (G (G x)))) - a x =
      4 * (-(1 : ℝ)/8 + (n : ℝ)) := by
    linarith [hg x, hg (G x), hg (G (G x)), hg (G (G (G x)))]
  rw [he] at hp
  have hr : (4 : ℝ) * (n : ℝ) - 4 * (m : ℝ) = 1 := by
    linarith
  have hz : 4 * n - 4 * m = 1 := by exact_mod_cast hr
  omega

end SquarePeg
