import SquarePeg.TurnLabels

/-!
# The mean of two opposite corner turns

The product of opposite side lengths and the sum of opposite turns
encode the modulus and phase of a ratio of two complex products.
Equality of the products themselves forces a diagonal to vanish.
This excludes every half-integer mean on the equal-product locus,
even for ordered quadruples without a common diagonal midpoint.
-/

noncomputable section
namespace SquarePeg.MeanCorner
open Set Real ChartBundle AlignedIncidence InvariantFour TurnLabels

variable {γ : ℝ → ℂ} {q : Four} {S : Set Four}

def meanLift (D : ChartData γ) (q : Four) : ℝ :=
  (turn D q + turn D (rot (rot q))) / 2

def prodDiff (q : Four) : ℝ :=
  ‖side (rot q)‖ * ‖side (rot (rot (rot q)))‖ - ‖side q‖ * ‖side (rot (rot q))‖

theorem continuous_meanLift (D : ChartData γ) :
    ContinuousOn (meanLift D) {q | Ordered γ q} := by
  have c : ContinuousOn (fun p => turn D (rot (rot p))) {q | Ordered γ q} :=
    (continuous_turn D).comp (continuous_rot.comp continuous_rot).continuousOn
      (fun _ h => ordered_rot D (ordered_rot D h))
  exact ((continuous_turn D).add c).div_const 2

theorem continuous_prodDiff : Continuous prodDiff := by
  unfold prodDiff side rot
  fun_prop

theorem meanLift_rot (D : ChartData γ) (hq : Ordered γ q) :
    meanLift D (rot q) = 1/2 - meanLift D q := by
  unfold meanLift
  linarith only [sum_turns D hq]

theorem prodDiff_rot (q : Four) : prodDiff (rot q) = -prodDiff q := by
  unfold prodDiff
  rw [rot_four]
  ring

/-- The two offsets control the difference between the mean and the
individual corner lift. -/
theorem meanLift_eq (D : ChartData γ) (q : Four) :
    meanLift D q = turn D q + ((labels D q).2 - (labels D q).1) / 2 := by
  simp only [meanLift, labels, offset]
  ring

theorem meanLift_eq_turn (D : ChartData γ) (hl : labels D q = (0,0)) :
    meanLift D q = turn D q := by
  rw [meanLift_eq, hl]
  simp

theorem exp_double_meanLift (D : ChartData γ) (hq : Ordered γ q) :
    Circle.exp (2 * π * (2 * meanLift D q)) =
      (bearing (side (rot q)) * bearing (side (rot (rot (rot q))))) /
      (bearing (side q) * bearing (side (rot (rot q)))) := by
  have e : 2 * meanLift D q = turn D q + turn D (rot (rot q)) := by
    unfold meanLift
    ring
  rw [e, mul_add, Circle.exp_add, exp_turn D hq,
    exp_turn D (ordered_rot D (ordered_rot D hq)), div_mul_div_comm]

private theorem polar (u v : ℂ) :
    u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) * ((bearing u * bearing v : Circle) : ℂ) := by
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I _
  conv_lhs => rw [← rad u, ← rad v]
  rw [Circle.coe_mul, Complex.ofReal_mul]
  ring

theorem product_identity (q : Four) :
    side (rot q) * side (rot (rot (rot q))) - side q * side (rot (rot q)) =
      (q.2.1 - q.1.1) * (q.1.2 - q.2.2) := by
  simp only [side, rot]
  ring

/-- Equal magnitudes of the two products exclude equal bearings, as
both diagonals of an ordered quadruple have positive length. -/
theorem exp_double_ne_one (D : ChartData γ) (hq : Ordered γ q) (hp : prodDiff q = 0) :
    Circle.exp (2 * π * (2 * meanLift D q)) ≠ 1 := by
  intro e
  rw [exp_double_meanLift D hq, div_eq_one] at e
  have he : side (rot q) * side (rot (rot (rot q))) = side q * side (rot (rot q)) := by
    rw [polar, polar (side q), e, sub_eq_zero.mp hp]
  have hd := product_identity q
  rw [he, sub_self] at hd
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  exact mul_ne_zero (sub_ne_zero.mpr (D.inj a d (by linarith) (by linarith)).symm)
    (sub_ne_zero.mpr (D.inj b c (by linarith) (by linarith))) hd.symm

theorem meanLift_ne_half_integer (D : ChartData γ) (hq : Ordered γ q)
    (hp : prodDiff q = 0) (k : ℤ) : meanLift D q ≠ (k : ℝ) / 2 := by
  intro e
  apply exp_double_ne_one D hq hp
  rw [e, show 2 * π * (2 * ((k : ℝ) / 2)) = (k : ℝ) * (2 * π) by ring,
    Circle.exp_int_mul_two_pi]

theorem meanLift_ne_endpoints (D : ChartData γ) (hq : Ordered γ q)
    (hp : prodDiff q = 0) : meanLift D q ≠ 0 ∧ meanLift D q ≠ 1/2 := by
  constructor
  · simpa using meanLift_ne_half_integer D hq hp 0
  · simpa using meanLift_ne_half_integer D hq hp 1

/-- An equal-product continuum joining a quadruple to its rotation
stays on the principal branch at the quadruple. The path need not
consist of parallelograms. -/
theorem meanLift_in_half (D : ChartData γ) (hs : IsPreconnected S)
    (ho : ∀ p ∈ S, Ordered γ p) (hp : ∀ p ∈ S, prodDiff p = 0)
    (hq : q ∈ S) (hr : rot q ∈ S) : meanLift D q ∈ Ioo (0:ℝ) (1/2) := by
  have ct : ContinuousOn (meanLift D) S := (continuous_meanLift D).mono (fun _ h => ho _ h)
  have e := meanLift_rot D (ho _ hq)
  constructor
  · by_contra! h
    obtain ⟨x,hx,hz⟩ := hs.intermediate_value hq hr ct
      (show (0:ℝ) ∈ Icc (meanLift D q) (meanLift D (rot q)) from
        ⟨h,by linarith only [h,e]⟩)
    exact (meanLift_ne_endpoints D (ho x hx) (hp x hx)).1 hz
  · by_contra! h
    obtain ⟨x,hx,hz⟩ := hs.intermediate_value hr hq ct
      (show (0:ℝ) ∈ Icc (meanLift D (rot q)) (meanLift D q) from
        ⟨by linarith only [h,e],by linarith only [h]⟩)
    exact (meanLift_ne_endpoints D (ho x hx) (hp x hx)).1 hz

private theorem opposite (hm : Midpoint q) : side (rot (rot q)) = -side q := by
  simp only [side,rot]
  unfold Midpoint at hm
  linear_combination hm

private theorem diagonals (hm : Midpoint q) :
    firstDiag q = side q + side (rot q) ∧ secondDiag q = side (rot q) - side q := by
  simp only [firstDiag, secondDiag, side, rot]
  unfold Midpoint at hm
  exact ⟨by ring, by linear_combination hm⟩

/-- On the midpoint locus the product test is the diagonal dot product. -/
theorem prodDiff_eq_dot (hm : Midpoint q) : prodDiff q = dot q := by
  rw [prodDiff, opposite hm, opposite (midpoint_rot hm), norm_neg, norm_neg,
    ← sq, ← sq, dot, (diagonals hm).1, (diagonals hm).2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem equal_sides (hm : Midpoint q) (hp : prodDiff q = 0) :
    ‖side (rot q)‖ = ‖side q‖ := by
  rw [prodDiff, opposite hm, opposite (midpoint_rot hm), norm_neg, norm_neg, ← sq, ← sq,
    sub_eq_zero] at hp
  exact le_antisymm (le_of_sq_le_sq hp.le (norm_nonneg _))
    (le_of_sq_le_sq hp.ge (norm_nonneg _))

/-- With the opposite-edge labels zero the four real turns alternate
between the mean and its complement to a half turn. -/
theorem exact_turns (D : ChartData γ) (hq : Ordered γ q) (hl : labels D q = (0,0)) :
    turn D q = meanLift D q ∧ turn D (rot q) = 1/2 - meanLift D q ∧
    turn D (rot (rot q)) = meanLift D q ∧
    turn D (rot (rot (rot q))) = 1/2 - meanLift D q := by
  have h₀ : offset D q = 0 := congrArg Prod.fst hl
  have h₁ : offset D (rot q) = 0 := congrArg Prod.snd hl
  unfold offset at h₀ h₁
  rw [meanLift_eq_turn D hl]
  refine ⟨rfl,?_,?_,?_⟩ <;> linarith only [h₀,h₁,sum_turns D hq]

theorem imbalance_eq_sideDot (hm : Midpoint q) : imbalance q = 4 * sideDot q := by
  rw [imbalance,(diagonals hm).1,(diagonals hm).2]
  simp only [sideDot,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

/-- A quarter mean forces equal diagonals even if the two integer
offsets are nonzero. A half-turn shift preserves perpendicularity. -/
theorem imbalance_zero_of_mean_quarter (D : ChartData γ) (hq : Ordered γ q)
    (hm : Midpoint q) (ha : meanLift D q = 1/4) : imbalance q = 0 := by
  obtain ⟨m,n,hl⟩ := labels_integer D hq hm
  rw [meanLift_eq, hl] at ha
  dsimp only at ha
  have e : 2 * π * turn D q = π/2 + ((m-n : ℤ) : ℝ) * π := by
    rw [Int.cast_sub]
    linear_combination (2 * π) * ha
  rw [imbalance_eq_sideDot hm,sideDot_eq D hq,e,cos_add_int_mul_pi,
    cos_pi_div_two,mul_zero,mul_zero,mul_zero]

theorem square_of_mean_quarter (D : ChartData γ) (hq : Ordered γ q)
    (hm : Midpoint q) (hp : prodDiff q = 0) (ha : meanLift D q = 1/4) :
    Exchange.HasCenteredSquare (range γ) := by
  have gen : Genuine (range γ) q := by
    obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
    change γ b + γ c - γ a - γ d = 0 at hm
    have eq : γ c + γ b = γ d + γ a := by linear_combination hm
    exact ⟨mem_range_self a,mem_range_self b,mem_range_self d,mem_range_self c,eq,
      D.inj a c ((hab.trans hbd).trans hdc) hca,D.inj b d hbd (by linarith only [hdc,hca,hab])⟩
  exact square_of_joint_zero gen ((prodDiff_eq_dot hm).symm.trans hp)
    (imbalance_zero_of_mean_quarter D hq hm ha)

theorem imbalance_eq (D : ChartData γ) (hq : Ordered γ q) (hm : Midpoint q)
    (hl : labels D q = (0,0)) :
    imbalance q = (4 * ‖side q‖ * ‖side (rot q)‖) * Real.cos (2 * π * meanLift D q) := by
  rw [imbalance_eq_sideDot hm,sideDot_eq D hq,meanLift_eq_turn D hl]
  ring

/-- On the principal branch the two sides of the quarter turn give
the two strict diagonal imbalances. -/
theorem imbalance_sign (D : ChartData γ) (hq : Ordered γ q) (hm : Midpoint q)
    (hl : labels D q = (0,0)) (ha : meanLift D q ∈ Ioo (0 : ℝ) (1/2)) :
    (0 < imbalance q ↔ meanLift D q < 1/4) ∧
    (imbalance q < 0 ↔ 1/4 < meanLift D q) := by
  have ha' : 2 * π * meanLift D q ∈ Icc 0 π :=
    ⟨mul_nonneg two_pi_pos.le ha.1.le,
      by linarith only [mul_le_mul_of_nonneg_left ha.2.le two_pi_pos.le]⟩
  have hm' : 2 * π * (1/4) ∈ Icc (0 : ℝ) π := by constructor <;> linarith [pi_pos]
  have e : Real.cos (2 * π * (1/4)) = 0 := by
    rw [show 2 * π * (1/4) = π/2 by ring, cos_pi_div_two]
  have hc : 0 < 4 * ‖side q‖ * ‖side (rot q)‖ :=
    mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (side_ne D hq)))
      (norm_pos_iff.mpr (side_ne D (ordered_rot D hq)))
  rw [imbalance_eq D hq hm hl, ← mul_zero (4 * ‖side q‖ * ‖side (rot q)‖), ← e]
  constructor
  · rw [mul_lt_mul_iff_of_pos_left hc, strictAntiOn_cos.lt_iff_lt hm' ha',
      mul_lt_mul_iff_of_pos_left two_pi_pos]
  · rw [mul_lt_mul_iff_of_pos_left hc, strictAntiOn_cos.lt_iff_lt ha' hm',
      mul_lt_mul_iff_of_pos_left two_pi_pos]

end SquarePeg.MeanCorner
end
