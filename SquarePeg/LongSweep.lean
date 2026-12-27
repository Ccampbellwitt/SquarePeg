import SquarePeg.PrincipalSweep

/-!
# A semicircle of shapes with the first side longest

The parameter runs from the lower vertical direction through the
negative real direction to the upper vertical direction. The left
half-plane keeps both edge lengths under control along the entire
crossing, even when the parallelogram is collinear.
-/

noncomputable section
namespace SquarePeg.LongSweep
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner
  CornerShape PrincipalRays
open scoped unitInterval

variable {γ : ℝ → ℂ} {q : Four} {t : I}

def ray (t : I) : ℂ :=
  -(Circle.exp (π * (1/2 - (t:ℝ))) : ℂ)

theorem continuous_ray : Continuous ray :=
  (continuous_subtype_val.comp (Circle.exp.continuous.comp
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)))).neg

theorem norm_ray (t : I) : ‖ray t‖ = 1 := by
  rw [ray,norm_neg,Circle.norm_coe]

theorem left (t : I) : (ray t).re ≤ 0 := by
  rw [ray,Complex.neg_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,neg_nonpos]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith only [mul_le_mul_of_nonneg_left t.2.2 pi_pos.le]
  · nlinarith only [mul_nonneg pi_pos.le t.2.1]

theorem start : ray 0 = -Complex.I := by
  rw [ray,show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
    show π * (1/2 : ℝ) = π/2 by ring,Circle.coe_exp,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

theorem finish : ray 1 = Complex.I := by
  have e : π * (1/2 - 1 : ℝ) = -(π/2) := by ring
  simp only [ray,show ((1 : I) : ℝ) = 1 from rfl,e,Circle.coe_exp,Complex.ofReal_neg,neg_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat, Complex.exp_neg,Complex.exp_pi_div_two_mul_I,
    Complex.inv_I,neg_neg]

theorem center : ray PrincipalSweep.mid = -1 := by
  simp [ray,PrincipalSweep.mid]

def Shape (D : ChartData γ) (q : Four) (t : I) : Prop :=
  corner D q = (‖corner D q‖ : ℂ) * ray t

/-- Strict order permits collinearity. There are no coincident
vertices and the real turns have no opposite-edge offsets. -/
def Allowed (D : ChartData γ) (q : Four) : Prop :=
  Ordered γ q ∧ Midpoint q ∧ selected D q ∧ ‖side (rot q)‖ ≤ ‖side q‖

theorem opposite (hm : Midpoint q) : side (rot (rot q)) = -side q := by
  simp only [side,rot]
  unfold Midpoint at hm
  linear_combination hm

theorem diff (hm : Midpoint q) :
    prodDiff q = ‖side (rot q)‖ ^ 2 - ‖side q‖ ^ 2 := by
  rw [prodDiff,opposite hm,opposite (midpoint_rot hm),norm_neg,norm_neg,← sq,← sq]

theorem allowed_of_shape {D : ChartData γ} (ho : Ordered γ q)
    (hm : Midpoint q) (hl : selected D q) (he : Shape D q t) : Allowed D q := by
  have e : prodDiff q = ‖corner D q‖ * (ray t).re := by
    simpa only [Complex.re_ofReal_mul] using congrArg Complex.re he
  have h := e.trans_le (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (left t))
  rw [diff hm,sub_nonpos] at h
  exact ⟨ho,hm,hl,le_of_sq_le_sq h (norm_nonneg _)⟩

theorem twice {D : ChartData γ} (h : Allowed D q) :
    Allowed D (rot (rot q)) ∧
    PhysicalLevel.side (rot (rot q)) = PhysicalLevel.side q ∧
    corner D (rot (rot q)) = corner D q := by
  obtain ⟨ho,hm,hl,le⟩ := h
  have ho' := ordered_rot D ho
  have hs : ‖side (rot (rot q))‖ = ‖side q‖ := by rw [opposite hm,norm_neg]
  refine ⟨⟨ordered_rot D ho',midpoint_rot (midpoint_rot hm),?_,?_⟩,hs,?_⟩
  · unfold selected at hl ⊢
    rw [labels_rot D ho', labels_rot D ho,hl]
    simp
  · rw [hs,opposite (midpoint_rot hm),norm_neg]
    exact le
  · rw [corner_rot D ho',corner_rot D ho,neg_neg]


/-- A lift of all four vertices to an arc of length less than η. -/
def Arc (γ : ℝ → ℂ) (η : ℝ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧ c-a < η ∧
    q = ((γ a,γ b),(γ d,γ c))

/-- All four vertices in one specified interval of the real parameter. -/
def Patch (γ : ℝ → ℂ) (x r : ℝ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, x-r < a ∧ c < x+r ∧ a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
    q = ((γ a,γ b),(γ d,γ c))

def level (m M : ℝ) (u : I) : ℝ := m + (M-m)*(u:ℝ)

def Demand (D : ChartData γ) (m M : ℝ) (q : Four) (t u : I) : Prop :=
  Shape D q t ∧ PhysicalLevel.side q = level m M u

end SquarePeg.LongSweep
end
