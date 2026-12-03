import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Algebraic and finite combinatorial support for the direct signed
square-completion method. The Jordan separation, angle lift, planar
continuum crossing and conformal analysis remain paper-level. -/

def completionNormSq (x y : ℝ) : ℝ := x^2+y^2

theorem completion_equal_diagonal_sq (x y : ℝ) :
    completionNormSq (-y) x = completionNormSq x y := by
  unfold completionNormSq
  ring

theorem completion_perpendicular (x y : ℝ) :
    x*(-y)+y*x=0 := by ring

theorem completion_midpoint_x (a b c d : ℝ) :
    (a+c-d+b)/2+(a+c+d-b)/2=a+c := by ring

theorem completion_similarity_scale (x y : ℝ) :
    completionNormSq ((x-y)/2) ((x+y)/2) =
      completionNormSq x y/2 := by
  unfold completionNormSq
  ring

theorem completion_similarity_opposite (x y : ℝ) :
    completionNormSq ((x+y)/2) ((y-x)/2) =
      completionNormSq x y/2 := by
  unfold completionNormSq
  ring

theorem completion_disk_test (x y R : ℝ)
    (h : x^2+y^2 ≤ 2*R*(x+|y|)) :
    x^2+y^2-2*R*x-2*R*|y| ≤ 0 := by linarith

theorem completion_disk_distance_plus (x y R : ℝ) :
    ((x-y)/2-R)^2+((x+y)/2)^2 =
      R^2+(x^2+y^2)/2-R*x+R*y := by ring

theorem completion_disk_distance_minus (x y R : ℝ) :
    ((x+y)/2-R)^2+((y-x)/2)^2 =
      R^2+(x^2+y^2)/2-R*x-R*y := by ring

theorem completion_winding_zero (n : ℤ) (h : n = -n) : n=0 := by omega

theorem completion_winding_odd (k : ℤ) : 1+4*k ≠ 0 := by omega

theorem completion_exchange_sign (a b : ℝ) (h : a=-b) (hn : a ≠ 0) :
    a*b < 0 := by
  have hb : b ≠ 0 := by
    intro hz
    apply hn
    rw [h,hz,neg_zero]
  have hs := sq_pos_of_ne_zero hb
  rw [h]
  nlinarith only [hs]

theorem completion_equal_distance_margin (u v m : ℝ)
    (he : u=v) (h : m^2 ≤ u^2+v^2) :
    m^2 ≤ 2*u^2 := by rw [← he] at h; linarith

theorem completion_winding_detector_swap (a b p : ℝ)
    (h : a+b=2*p) : b-p = -(a-p) := by linarith

theorem completion_two_copy_budget (A u v : ℝ)
    (hu : u=A/2) (hv : v=A/2) : u+v=A := by linarith

theorem completion_omitted_area (A covered exterior overlap : ℝ)
    (h : A=covered+exterior+overlap) :
    A-covered=exterior+overlap := by linarith

theorem completion_escape_iterates (A E : ℝ)
    (h : A/16 ≤ E+E/2+E/4+E/8) : A/30 ≤ E := by linarith

theorem completion_escape_sum (A e₁ e₂ : ℝ)
    (h₁ : A/30 ≤ e₁) (h₂ : A/30 ≤ e₂) :
    A/15 ≤ e₁+e₂ := by linarith

theorem completion_four_class_limit (A x y : ℝ)
    (hx : x=A/4) (hy : y=A/4) : x+y=A/2 := by linarith

theorem completion_defect_bound (A d : ℝ)
    (hA : 0 < A) (hd : 0 ≤ d) (hb : d ≤ A) :
    0 ≤ d/A ∧ d/A ≤ 1 := by
  constructor
  · exact div_nonneg hd (le_of_lt hA)
  · apply (div_le_iff₀ hA).2
    simpa using hb

theorem completion_parseval_two (S E : ℝ) (h : 2*S ≤ E) :
    8*S ≤ 4*E := by linarith

theorem completion_parseval_three (S E : ℝ) (h : 3*S ≤ E) :
    8*S ≤ 8*E/3 := by linarith

theorem completion_radius_cubic (a b : ℝ) (h : 3*b ≤ a) :
    b ≤ a/3 := by linarith

theorem completion_variation_pair (q r x : ℝ) :
    q*x-r*x=(q-r)*x := by ring

theorem completion_wedge_margin (a b k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hn : 0 < a+b) : 0 < a+b*k ∧ 0 < b+a*k := by
  have h1 := mul_nonneg hb (le_of_lt hk)
  have h2 := mul_nonneg ha (le_of_lt hk)
  rcases lt_or_eq_of_le ha with hpos | hz
  · have h3 := mul_pos hpos hk
    constructor <;> linarith
  · have hbpos : 0 < b := by linarith
    have h3 := mul_pos hbpos hk
    constructor <;> linarith

theorem completion_wedge_stability (margin err : ℝ)
    (h : err < margin) : 0 < margin-err := by linarith

theorem completion_record_exclusion (f : ℝ → ℝ) (u v : ℝ)
    (huv : u < v) (hrecord : ∀ t, u < t → f t < f u)
    (he : f u=f v) : False := by
  have h := hrecord v huv
  linarith

theorem completion_record_interval_exclusion (f : ℝ → ℝ) (u v T : ℝ)
    (huv : u < v) (hv : v ≤ T)
    (hrecord : ∀ t, u < t → t ≤ T → f t < f u)
    (he : f u=f v) : False := by
  have h := hrecord v huv hv
  linarith

theorem completion_level_diameter (L R diam : ℝ)
    (h : 2*R ≤ L) (hd : L ≤ diam) : 2*R ≤ diam := by linarith

theorem completion_cap_exclusion (w d cap : ℝ)
    (h : d ≤ w) (hc : w ≤ cap) (hs : cap < d) : False := by linarith

theorem completion_shell_width (lo hi δ : ℝ)
    (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hδ : 0 ≤ δ) :
    (1-δ)*hi-(1-δ)*lo=(1-δ)*(hi-lo) := by ring

end SquarePeg
