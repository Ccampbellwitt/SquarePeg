import SquarePeg.ReturnSlope

/-! Local geometry for a selected acute corner and the exact triple argument.
The construction of the corner chart and the degree calculation are on paper. -/

noncomputable section
namespace SquarePeg.Quadrant
open Set

/-- In coordinates (-z,g), (-u,d), the inward predictions have heights
g-(u-z), d-(u-z). At a steep upper mark the first prediction is closer
to the end and strictly improves the tilted height. -/
theorem local_slope_improves {m z g u d : ℝ}
    (mp : 0 < m) (zp : 0 < z) (steep : m*z ≤ g)
    (low : (1 + m + m^2) * d ≤ m^2 * u) (insideQ : u-z < d) :
    z - (g-d) < z ∧ g - m*z < g - (u-z) - m * (z - (g-d)) := by
  have small : (1 + m) * d < m*g := by
    linarith only [low, mul_lt_mul_of_pos_left insideQ (pow_pos mp 2),
      mul_le_mul_of_nonneg_left steep mp.le]
  constructor
  · by_contra! bad
    have gd : g ≤ d := by linarith
    linarith [mul_le_mul_of_nonneg_left gd mp.le, mul_pos mp zp]
  linarith

/-- The exact triple family supplies a horizontal side once its two
genuine contacts on the same arm take turns at a highest point. -/
theorem horizontal_contact {α : Type*} [TopologicalSpace α]
    {K : Set α} (conn : IsPreconnected K) {X Y Z : α → ℂ}
    (cx : ContinuousOn X K) (cy : ContinuousOn Y K)
    {p q : α} (hp : p ∈ K) (hq : q ∈ K)
    (start : (X p).im ≤ (Y p).im) (finish : (Y q).im ≤ (X q).im)
    {σ : ℝ} (turn : ∀ i ∈ K, X i = Y i + (σ : ℂ) * Complex.I * (Z i - Y i))
    (sign : σ ≠ 0) (ne : ∀ i ∈ K, X i ≠ Y i) :
    ∃ i ∈ K, (X i).im = (Y i).im ∧ (X i).re ≠ (Y i).re ∧
      (Z i).re = (Y i).re ∧ (X i + Z i - Y i).im = (Z i).im := by
  obtain ⟨i,hi,e⟩ := conn.intermediate_value₂ hp hq
    (Complex.continuous_im.comp_continuousOn cx)
    (Complex.continuous_im.comp_continuousOn cy) start finish
  change (X i).im = (Y i).im at e
  have vert := congrArg Complex.im (turn i hi)
  simp [Complex.mul_im,Complex.mul_re,e] at vert
  refine ⟨i,hi,e,fun he => ne i hi (Complex.ext he e),?_,by simp [e]⟩
  exact sub_eq_zero.mp (vert.resolve_left sign)

end SquarePeg.Quadrant
