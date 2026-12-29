import SquarePeg.GraphInverseStep
import SquarePeg.ProtectedMidpoint

/-!
# From graph coordinates to an inscribed square

The chart measures depth downwards. Strict depth at X determines the
order of the graph parameters. A cone bound at Y rules out use of the
extension of the graph on the nonpositive half-line.
-/

noncomputable section
namespace SquarePeg.GraphContact
open Set Exchange GraphInverseStep

variable {g : ℝ → ℝ} {u r m R : ℝ} {γ : Circle → ℂ}

/-- The complex coordinate of the point at abscissa x and depth v. -/
def chart (p : ℝ × ℝ) : ℂ := ⟨p.1,-p.2⟩

/-- The two graph marks and the two predicted marks give an actual
nondegenerate square whenever the parameters differ. -/
theorem square_of_contacts (ne : u ≠ r)
    (hu : chart (u,g u) ∈ range γ) (hr : chart (r,g r) ∈ range γ)
    (hx : chart (X g u r) ∈ range γ) (hy : chart (Y g u r) ∈ range γ) :
    HasCenteredSquare (range γ) := by
  refine square_of_centered_diagonals hu hr hy hx ?_ ?_ ?_
  · intro eq
    have a := congrArg Complex.re eq
    have b := congrArg Complex.im eq
    simp only [chart,Y,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im] at a b
    exact ne (by linarith only [a,b])
  · apply Complex.ext <;>
      simp only [chart,X,Y,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im] <;> ring
  · apply Complex.ext <;> simp only [chart,X,Y,Complex.add_re,Complex.add_im] <;> ring

/-- The sign of the depth relative to the graph is determined by u−r.
No monotonicity of the graph is required. -/
theorem below_iff (hm : 0 ≤ m) (ml : m < 1)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|) :
    g (X g u r).1 < (X g u r).2 ↔ r < u := by
  have small : 0 < 1 - m^2 := by nlinarith
  have h := lip (X g u r).1 u
  rw [show (X g u r).1 - u = g r - g u by dsimp [X]; ring] at h
  have bound := h.trans (mul_le_mul_of_nonneg_left (lip r u) hm)
  change g (X g u r).1 < u - r + g u ↔ r < u
  constructor
  · intro strict
    by_contra! bad
    rw [abs_of_nonneg (sub_nonneg.mpr bad),abs_le] at bound
    linarith only [bound.1,strict,mul_nonneg small.le (sub_nonneg.mpr bad)]
  · intro lt
    rw [abs_of_neg (sub_neg.mpr lt),abs_le] at bound
    linarith only [bound.2,mul_pos small (sub_pos.mpr lt)]

/-- A cone bound at Y gives a positive lower bound on r relative to
the parameter difference. This estimate also excludes the flat extension. -/
theorem positive_parameters (hm : 0 ≤ m) (ml : m < 1)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (flat : ∀ x ≤ 0, g x = 0)
    (below : g (X g u r).1 < (X g u r).2)
    (cone : (Y g u r).2 ≤ m * (Y g u r).1) :
    0 < r ∧ r < u ∧ (1-m^2)*(u-r) ≤ 2*m*r := by
  have ru := (below_iff hm ml lip).mp below
  have step := lip r u
  rw [abs_of_neg (sub_neg.mpr ru),abs_le] at step
  change u - r + g r ≤ m * (r + g r - g u) at cone
  have main : (1-m^2)*(u-r) + g r ≤ m*r := by
    linarith only [cone,mul_le_mul_of_nonneg_left step.2 hm]
  have rp : 0 < r := by
    by_contra! bad
    rw [flat r bad] at main
    have small : 0 < 1-m^2 := by nlinarith
    linarith only [main,mul_pos small (sub_pos.mpr ru),mul_nonpos_of_nonneg_of_nonpos hm bad]
  have lower := lip r 0
  rw [flat 0 le_rfl,sub_zero,sub_zero,abs_of_pos rp,abs_le] at lower
  exact ⟨rp,ru,by linarith only [main,lower.1]⟩

/-- Only the part of the graph on (0,R) needs to be genuine. It suffices
to check the upper cutoff on u alone. -/
theorem square_of_local_graph (hm : 0 ≤ m) (ml : m < 1)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (flat : ∀ x ≤ 0, g x = 0)
    (graph : ∀ x : ℝ, 0 < x → x < R → chart (x,g x) ∈ range γ)
    (below : g (X g u r).1 < (X g u r).2)
    (cone : (Y g u r).2 ≤ m * (Y g u r).1) (small : u < R)
    (hx : chart (X g u r) ∈ range γ) (hy : chart (Y g u r) ∈ range γ) :
    HasCenteredSquare (range γ) := by
  obtain ⟨rp,ru,_⟩ := positive_parameters hm ml lip flat below cone
  exact square_of_contacts ru.ne' (graph u (rp.trans ru) small) (graph r rp (ru.trans small))
    hx hy

/-- Alternatively, check only the observed abscissa of X. -/
theorem square_of_small_contact (hm : 0 ≤ m) (ml : m < 1)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (flat : ∀ x ≤ 0, g x = 0)
    (graph : ∀ x : ℝ, 0 < x → x < R → chart (x,g x) ∈ range γ)
    (below : g (X g u r).1 < (X g u r).2)
    (cone : (Y g u r).2 ≤ m * (Y g u r).1) (small : (X g u r).1 < (1-m)*R)
    (hx : chart (X g u r) ∈ range γ) (hy : chart (Y g u r) ∈ range γ) :
    HasCenteredSquare (range γ) := by
  obtain ⟨rp,ru,_⟩ := positive_parameters hm ml lip flat below cone
  apply square_of_local_graph hm ml lip flat graph below cone _ hx hy
  have h := lip r u
  rw [abs_of_neg (sub_neg.mpr ru),abs_le] at h
  change u + g r - g u < (1-m)*R at small
  by_contra! bad
  linarith only [h.1,small,mul_nonneg hm rp.le,
    mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr ml.le)]

/-- When the input to the inverse construction is Y, its abscissa alone
also suffices. The coefficient on u is positive throughout the range
1 - 2m - m² > 0 used for inversion. -/
theorem inverse_size (hm : 0 ≤ m) (ml : m < 1)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (flat : ∀ x ≤ 0, g x = 0)
    (below : g (X g u r).1 < (X g u r).2)
    (cone : (Y g u r).2 ≤ m * (Y g u r).1) :
    (1-3*m^2)*u ≤ (1+2*m-m^2)*(Y g u r).1 := by
  obtain ⟨_,ru,gap⟩ := positive_parameters hm ml lip flat below cone
  have h := lip r u
  rw [abs_of_neg (sub_neg.mpr ru),abs_le] at h
  have np : 0 ≤ 1+2*m-m^2 := by nlinarith
  dsimp [Y]
  linarith only [mul_le_mul_of_nonneg_left h.1 np,
    mul_le_mul_of_nonneg_left gap (add_nonneg zero_le_one hm)]

theorem square_of_small_inverse (hm : 0 ≤ m) (small : 0 < 1-2*m-m^2)
    (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (flat : ∀ x ≤ 0, g x = 0)
    (graph : ∀ x : ℝ, 0 < x → x < R → chart (x,g x) ∈ range γ)
    (below : g (X g u r).1 < (X g u r).2)
    (cone : (Y g u r).2 ≤ m * (Y g u r).1)
    (cut : (1+2*m-m^2)*(Y g u r).1 < (1-3*m^2)*R)
    (hx : chart (X g u r) ∈ range γ) (hy : chart (Y g u r) ∈ range γ) :
    HasCenteredSquare (range γ) := by
  have ml : m < 1 := by linarith only [small,sq_nonneg m]
  have pos : 0 < 1-3*m^2 := by
    linarith only [small,mul_nonneg hm (sub_nonneg.mpr ml.le)]
  have cap := (inverse_size hm ml lip flat below cone).trans_lt cut
  apply square_of_local_graph hm ml lip flat graph below cone _ hx hy
  exact lt_of_not_ge fun bad => not_le.mpr cap (mul_le_mul_of_nonneg_left bad pos.le)

end SquarePeg.GraphContact
