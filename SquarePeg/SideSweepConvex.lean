import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Scalar support for the conditional side-sweep and forbidden-chord
strategy. No configuration-space degree or Jordan topology is formalized here. -/

theorem side_sweep_pair_exchange (a b h : ℝ) :
    (a-h)*(b-h) = (b-h)*(a-h) := by ring

theorem side_sweep_odd_corner (h : ℝ) :
    (2*h-h)*(0-h) = -h^2 := by ring

theorem side_sweep_even_corner (h : ℝ) :
    (0-h)*(0-h) = h^2 := by ring

theorem side_sweep_separator_corner :
    (1:ℝ)*(-1) = -1 ∧ (-1:ℝ)*(-1) = 1 := by
  constructor <;> norm_num

theorem side_sweep_separator_zero (a b : ℝ) (h : a*b=0) :
    a=0 ∨ b=0 := mul_eq_zero.mp h

theorem side_sweep_diameter_bound (R D r s l : ℝ)
    (hR : 0 ≤ R) (hl : 2*R ≤ l) (hr : 0 ≤ s)
    (hrs : s < r) (hD : 2*r ≤ D)
    (he : l^2=r^2+s^2) : 8*R^2 < D^2 := by
  have hrl : 0 ≤ r := by linarith
  have hll : 0 ≤ l := by linarith
  have hd : 0 ≤ 2*r := by linarith
  have hs2 := mul_pos (sub_pos.mpr hrs) (show 0 < r+s by linarith)
  have hl2 := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ l+2*R by linarith)
  have hd2 := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D+2*r by linarith)
  nlinarith only [hs2,hl2,hd2,he]

theorem side_sweep_weighted_identity (a b x y : ℝ) :
    b*((x-a)^2+y^2)+a*((x+b)^2+y^2)
      = (a+b)*(x^2+y^2+a*b) := by ring

theorem side_sweep_outer_radius (R a b L : ℝ)
    (hR : 0 ≤ R) (ha : R ≤ a) (hb : R ≤ b)
    (hL : (a+b)^2+a*b ≤ L) : 5*R^2 ≤ L := by
  have hs := mul_nonneg (show 0 ≤ a+b-2*R by linarith)
    (show 0 ≤ a+b+2*R by linarith)
  have hp := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ b by linarith)
  have hq := mul_nonneg hR (sub_nonneg.mpr hb)
  nlinarith only [hs,hp,hq,hL]

theorem side_sweep_acute_excluded (v2 dot D2 : ℝ)
    (hlarge : D2 ≤ 2*v2) (hd : 2*v2+2*dot ≤ D2) :
    dot ≤ 0 := by linarith

theorem side_sweep_obtuse_excluded (v2 dot D2 : ℝ)
    (hlarge : D2 ≤ 2*v2) (hd : 2*v2-2*dot ≤ D2) :
    0 ≤ dot := by linarith

theorem side_sweep_elliptic_bound (R2 abq qw ratio : ℝ)
    (ha : 1 ≤ abq) (hw : 4*ratio ≤ qw)
    (h : abq+qw ≤ R2) : 1+4*ratio ≤ R2 := by linarith

theorem side_sweep_stability_budget (mu eps a b c : ℝ)
    (h : mu ≤ a+b+c) (ha : a ≤ 2*eps)
    (hb : b ≤ 2*eps) (hc : c ≤ 2*eps) : mu ≤ 6*eps := by linarith

theorem side_sweep_stability_contradiction (mu eps : ℝ)
    (h : eps < mu/6) (hb : mu ≤ 6*eps) : False := by linarith

theorem side_sweep_projection_midpoint (a b c d : ℝ)
    (h : a+c=b+d) (ha : a < 0) (hb : 0 ≤ b) : d < c := by linarith

theorem side_sweep_projection_level (a b c d : ℝ)
    (h : a+c=b+d) (ht : b-a=0) : a=b ∧ c=d := by
  constructor <;> linarith

theorem side_sweep_width_budget (l a b ka kb : ℝ)
    (hl : 0 < l) (hka : 0 < ka) (hkb : 0 < kb)
    (ha : l ≤ ka*a) (hb : l ≤ kb*b)
    (hrecip : 1 ≤ 1/ka+1/kb) : l ≤ a+b := by
  have h1 : l/ka ≤ a := (div_le_iff₀ hka).2 (by nlinarith only [ha])
  have h2 : l/kb ≤ b := (div_le_iff₀ hkb).2 (by nlinarith only [hb])
  have hm := mul_le_mul_of_nonneg_left hrecip (le_of_lt hl)
  have hm' : l ≤ l/ka + l/kb := by
    simpa only [mul_one, mul_add, mul_one_div] using hm
  linarith only [h1,h2,hm']

theorem side_sweep_one_arm (l a b : ℝ)
    (hb : 0 < b) (h1 : l ≤ a) (h2 : a+b ≤ l) : False := by linarith

theorem side_sweep_radial_threshold (k R2 : ℝ)
    (hk : 0 ≤ k) (hk' : k ≤ 1/8)
    (h : R2 ≤ (1+k)^2/2) : R2 < 1 := by
  have hh := mul_nonneg (show 0 ≤ 1/8-k by linarith)
    (show 0 ≤ 1/8+k+2 by linarith)
  nlinarith only [hh,h]

theorem side_sweep_cone_budget (eta sigma : ℝ)
    (hs : 0 < sigma) (hs1 : sigma ≤ 1)
    (he : 0 ≤ eta) (hb : eta < sigma^2/40) :
    5*eta/sigma < 1/8 := by
  apply (div_lt_iff₀ hs).2
  have hm := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr hs1)
  nlinarith only [hm,hb]

theorem side_sweep_record_contradiction (b c : ℝ)
    (hb : 0 < b) (hrecord : b ≤ c) (hreturn : c < 3*b/4) : False := by linarith

theorem side_sweep_bounded_turning (r s M : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hM : 0 ≤ M)
    (h : r^2+s^2 ≤ (2*M*s)^2) :
    (r/s)^2 ≤ 4*M^2-1 := by
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0 < s^2)).2
  nlinarith only [h]

theorem side_sweep_ray_midpoint (a c x y : ℝ)
    (h : a=c+x) (h' : 0=y) (ha : 0 ≤ c) (hx : 0 ≤ x) :
    c ≤ a ∧ y=0 := by constructor <;> linarith

theorem side_sweep_cross_cone_dot (x y a b k : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k) (hk1 : k < 1)
    (ha : |a| ≤ k*x) (hb : |b| ≤ k*y) : 0 < x*y+a*b := by
  have hp := mul_pos hx hy
  have hax : 0 ≤ k*x := mul_nonneg hk (le_of_lt hx)
  have hmul := mul_le_mul ha hb (abs_nonneg b) hax
  rw [← abs_mul] at hmul
  have hlow := neg_abs_le (a*b)
  have hk2 := mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)
  have hstrict := mul_pos hk2 hp
  nlinarith only [hmul,hlow,hstrict]

theorem side_sweep_rhombus_area (r s w : ℝ)
    (hw : 0 < w) (hs : w/2 ≤ s) (hr : s < r) :
    w^2/2 < 2*r*s := by
  have hspos : 0 < s := by linarith
  have hp := mul_pos (sub_pos.mpr hr) hspos
  have hq := mul_nonneg (show 0 ≤ s-w/2 by linarith)
    (show 0 ≤ s+w/2 by linarith)
  nlinarith only [hp,hq]

end SquarePeg
