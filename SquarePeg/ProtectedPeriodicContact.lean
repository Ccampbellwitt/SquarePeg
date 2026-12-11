import SquarePeg.SignedBankExtraction
import SquarePeg.CompactCompletionDegree

namespace SquarePeg

/-! Exact scalar certificates for adaptive chord extraction, shear witnesses,
and guarded periodic four-contact forcing. The geometric/topological
extraction, integration, and external Floer theorem are not formalized. -/

/-- The three-chord bound contradicts a fixed positive winding mass. -/
theorem protectedChord_budget (c D H K mass : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hH : H ≤ D)
    (hK : K = c/(64*D^2)) (hs : 12*D^2 < c)
    (hm : c ≤ mass) (hb : mass ≤ 6*D*H+32*K*D^2) : False := by
  have hpos : 0 < 64*D^2 := by positivity
  have hk' : K*(64*D^2)=c := (eq_div_iff (ne_of_gt hpos)).mp hK
  have hdh := mul_le_mul_of_nonneg_left hH (le_of_lt hD)
  nlinarith only [hk',hdh,hs,hm,hb]

/-- Relative localization: a bounded number of cells preserves weighted count. -/
theorem protectedChord_local_count (N h D m M : ℝ)
    (hD : 0 < D) (hh : 0 < h) (hM : 0 ≤ M)
    (hm : m*h ≤ 2*D) (hc : N ≤ 3*m*M) :
    N*h ≤ 6*D*M := by
  have h1 := mul_le_mul_of_nonneg_right hc hh.le
  have h2 := mul_le_mul_of_nonneg_right hm hM
  nlinarith only [h1,h2]

/-- An iterated horizontal shear cannot fit two points beyond the available width. -/
theorem protectedShear_width (x h k lo hi : ℝ)
    (hx : lo ≤ x) (hy : x+k*h ≤ hi) :
    k*h ≤ hi-lo := by linarith

/-- At a maximizer of the penalized horizontal coordinate, height is protected. -/
theorem protectedShear_height (x x₀ W h y : ℝ)
    (hh : 0 < h) (hW : 0 < W) (hx : x-x₀ ≤ W)
    (hf : x₀ ≤ x-(2*W/h)*max (h-y) 0) : h/2 ≤ y := by
  have hfac : 0 < 2*W/h := by positivity
  have hm := mul_le_mul_of_nonneg_left (le_max_left (h-y) (0:ℝ)) hfac.le
  have h1 : (2*W/h)*(h-y) ≤ W := by linarith
  have h2 := (div_le_iff₀ hh).1 (show (2*W*(h-y))/h ≤ W by
    rw [mul_comm (2*W) (h-y), mul_div_assoc, mul_comm (h-y)]
    exact h1)
  by_contra hn
  have hp := mul_pos hW (show 0 < h-2*y by linarith)
  nlinarith only [h2,hp]

/-- The supporting function gains at least h/4 under the exterior shear. -/
theorem protectedShear_exterior (outer inner y h : ℝ)
    (hy : h/2 ≤ y) (hd : outer-inner ≤ h/4) :
    h/4 ≤ inner+y-outer := by linarith

/-- Inverse coordinates for independent lower contact corridors. -/
theorem protectedShear_inverse (a b ea eb x y : ℝ)
    (hx : a+ea-eb=x) (hy : ea+b-a=y) :
    a=x-ea+eb ∧ b=x+y-2*ea+eb := by constructor <;> linarith

/-- Same exact completion error as the previously verified shear certificate. -/
theorem protectedShear_fourth (a b ea eb x y e : ℝ)
    (hx : a+ea-eb=x) (hy : ea+b-a=y)
    (he : 0 ≤ e) (ha : |ea| ≤ e) (hb : |eb| ≤ e) :
    (b+ea-eb-(x+y))^2+(eb+b-a-y)^2 ≤ 5*e^2 := by
  have h₁ : b+ea-eb-(x+y) = -ea := by linarith
  have h₂ : eb+b-a-y = eb-ea := by linarith
  rw [h₁,h₂,neg_sq]
  exact completion_shear_error_squared ea eb e he ha hb

/-- Completion height stays above the artificial chord. -/
theorem protectedShear_no_chord (y ea eb s e : ℝ)
    (hy : s ≤ y) (ha : |ea| ≤ e) (hb : |eb| ≤ e)
    (hs : 2*e < s) :
    0 < y+eb-ea := by
  have h₁ := (abs_le.mp ha).2
  have h₂ := (abs_le.mp hb).1
  linarith

/-- The seam has positive length and balances the exact alternating area. -/
theorem protectedPeriodic_seam (delta dl dr : ℝ)
    (hd : delta < 0) (hl : 0 < dl) (hr : 0 < dr) :
    let S := -2*delta/(dl+dr)
    0 < S ∧ delta+S*(dl+dr)/2=0 := by
  dsimp
  have hp : 0 < dl+dr := add_pos hl hr
  constructor
  · exact div_pos (by linarith) hp
  · have hh : (-2*delta/(dl+dr))*(dl+dr) = -2*delta :=
      div_mul_cancel₀ _ (ne_of_gt hp)
    linarith only [hh]

/-- A positive alternating guard excludes cyclic square heights. -/
theorem protectedPeriodic_guard (y₁ y₂ y₃ y₄ l₁ u₂ l₃ u₄ : ℝ)
    (h₁ : l₁ ≤ y₁) (h₂ : y₂ ≤ u₂) (h₃ : l₃ ≤ y₃) (h₄ : y₄ ≤ u₄)
    (hg : 0 < l₁-u₂+l₃-u₄)
    (hs : y₁-y₂+y₃-y₄=0) : False := by linarith

/-- Square height and width each contain both signed component increments. -/
theorem protectedPeriodic_span (a b x y H : ℝ)
    (h₁ : 0 ≤ y ∧ y ≤ H) (h₂ : 0 ≤ y+b ∧ y+b ≤ H)
    (h₃ : 0 ≤ y+a+b ∧ y+a+b ≤ H) (h₄ : 0 ≤ y+a ∧ y+a ≤ H) :
    |a|+|b| ≤ H := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [h₁.1,h₃.2]
  · rw [abs_of_nonneg ha,abs_of_neg (lt_of_not_ge hb)]
    linarith [h₂.1,h₄.2]
  · rw [abs_of_neg (lt_of_not_ge ha),abs_of_nonneg hb]
    linarith [h₂.2,h₄.1]
  · rw [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge hb)]
    linarith [h₁.2,h₃.1]

/-- A vertical shift of the fourth curve removes area imbalance per unit length. -/
theorem protectedPeriodic_shift_balance (delta L t : ℝ)
    (hL : 0 < L) (ht : delta/L < t) :
    delta-L*t < 0 := by
  have h := (div_lt_iff₀ hL).1 ht
  nlinarith only [h]

/-- Strict guard and height padding survive the correcting vertical shift. -/
theorem protectedPeriodic_shift_padding (g G H t : ℝ)
    (hg : t < g) (hG : t < G-H) :
    0 < g-t ∧ H+t < G := by constructor <;> linarith

/-- A fourth-contact error less than fixed-scale clearance is impossible. -/
theorem protectedPeriodic_clearance (delta L mu : ℝ)
    (hL : 0 < L) (h : mu ≤ delta/L) :
    L*mu ≤ delta := by
  have hh := (le_div_iff₀ hL).1 h
  nlinarith only [hh]

end SquarePeg
