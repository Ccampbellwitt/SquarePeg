import SquarePeg.PairedDepthsDiagonalTest

/-!
# Equal-diagonal configurations at balanced absolute gaps

For opposite gaps the configuration is a long rectangle. For equal negative
gaps the diagonals are orthogonal with a strictly positive vertical midpoint
separation. Both assertions concern the same four actual graph points.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Diagonal

variable {f g : ℝ → ℝ} {s t h : ℝ}

/-- A positive factor relates the dot product to the difference of the gaps. -/
theorem equalTest_dot_factor (test : equalTest f g (s,t,h) = 0) :
    meanSpan f g s t h ^ 2 * dot (first f g s t h) (second f g s t h) =
      (retreatGap f g s t h - outerGap f g (s,t,h)) *
      ((h + meanSpan f g s t h) * (meanSpan f g s t h ^ 2 + (t-s)^2) / 2) := by
  rw [equalTest_dot test,meanSpan_eq]
  ring

theorem equalTest_dot_pos (test : equalTest f g (s,t,h) = 0)
    (m : 0 < meanSpan f g s t h) (lt : outerGap f g (s,t,h) < retreatGap f g s t h) :
    0 < dot (first f g s t h) (second f g s t h) := by
  have hp : 0 < h := by linarith only [m,meanSpan_eq f g s t h,lt]
  have pos : 0 < meanSpan f g s t h ^ 2 * dot (first f g s t h) (second f g s t h) := by
    rw [equalTest_dot_factor test]
    exact mul_pos (sub_pos.mpr lt) (by positivity)
  exact pos_of_mul_pos_right pos (sq_nonneg _)

theorem equalTest_dot_neg (test : equalTest f g (s,t,h) = 0)
    (hp : 0 < h) (lt : retreatGap f g s t h < outerGap f g (s,t,h)) :
    dot (first f g s t h) (second f g s t h) < 0 := by
  have m : 0 < meanSpan f g s t h := by linarith only [hp,meanSpan_eq f g s t h,lt]
  have neg : meanSpan f g s t h ^ 2 * dot (first f g s t h) (second f g s t h) < 0 := by
    rw [equalTest_dot_factor test]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr lt) (by positivity)
  exact neg_of_mul_neg_right neg (sq_nonneg _)

/-- At equal negative gaps the diagonals miss bisection by the exact deficit. -/
theorem equalTest_perpendicular (test : equalTest f g (s,t,h) = 0)
    (hp : 0 < h) (neg : outerGap f g (s,t,h) < 0)
    (bal : retreatGap f g s t h = outerGap f g (s,t,h)) :
    ‖first f g s t h‖^2 = ‖second f g s t h‖^2 ∧
    dot (first f g s t h) (second f g s t h) = 0 ∧
    midDiff f g s t h = coords 0 (-outerGap f g (s,t,h)) ∧
    0 < (midDiff f g s t h).im := by
  have mid : midDiff f g s t h = coords 0 (-outerGap f g (s,t,h)) := by
    rw [midDiff_eq,bal]
    congr 1
    ring
  have m : meanSpan f g s t h = h := by rw [meanSpan_eq,bal]; ring
  have d := equalTest_dot_factor test
  rw [bal,sub_self,zero_mul,m] at d
  refine ⟨equalTest_iff.mp test,(mul_eq_zero.mp d).resolve_left (pow_ne_zero _ hp.ne'),mid,?_⟩
  rw [mid,coords_im]
  exact neg_pos.mpr neg

namespace Diagonal

/-- Side vectors based at the upper inner point. -/
def alongSide (f : ℝ → ℝ) (s h : ℝ) : ℂ := upper f s - upper f (s-h)
def acrossSide (f g : ℝ → ℝ) (s t h : ℝ) : ℂ := lower g (t-h) - upper f (s-h)

/-- Parallel opposite sides on the midpoint locus. -/
theorem sides (mid : midDiff f g s t h = 0) :
    lower g t - lower g (t-h) = alongSide f s h ∧
    lower g t - upper f s = acrossSide f g s t h := by
  unfold midDiff at mid
  unfold alongSide acrossSide
  constructor <;> linear_combination 2 * mid

theorem dot_sides (mid : midDiff f g s t h = 0) :
    dot (first f g s t h) (second f g s t h) =
      ‖alongSide f s h‖^2 - ‖acrossSide f g s t h‖^2 ∧
    ‖first f g s t h‖^2 - ‖second f g s t h‖^2 =
      4 * dot (alongSide f s h) (acrossSide f g s t h) := by
  have e : first f g s t h = alongSide f s h + acrossSide f g s t h := by
    unfold first
    rw [← (sides mid).2,alongSide]
    ring
  have d : second f g s t h = alongSide f s h - acrossSide f g s t h := by
    unfold second alongSide acrossSide
    ring
  rw [e,d]
  simp only [dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  constructor <;> ring

end Diagonal

/-- For opposite gaps the midpoint defect vanishes, the diagonal dot product
is strictly positive and the two adjacent sides are perpendicular with
strictly ordered positive lengths. -/
theorem equalTest_rectangle (test : equalTest f g (s,t,h) = 0)
    (m : 0 < meanSpan f g s t h) (neg : outerGap f g (s,t,h) < 0)
    (bal : retreatGap f g s t h = -outerGap f g (s,t,h)) :
    ‖first f g s t h‖^2 = ‖second f g s t h‖^2 ∧
    midDiff f g s t h = 0 ∧
    0 < dot (first f g s t h) (second f g s t h) ∧
    dot (alongSide f s h) (acrossSide f g s t h) = 0 ∧
    0 < ‖acrossSide f g s t h‖ ∧ ‖acrossSide f g s t h‖ < ‖alongSide f s h‖ := by
  have mid : midDiff f g s t h = 0 := by simp [midDiff_eq,bal,coords]
  have pos := equalTest_dot_pos test m (by linarith only [bal,neg])
  have eq := equalTest_iff.mp test
  obtain ⟨a,b⟩ := dot_sides mid
  refine ⟨eq,mid,pos,by linarith only [eq,b],?_,?_⟩
  · have imag : (acrossSide f g s t h).im = -meanSpan f g s t h := by
      simp only [acrossSide,lower,upper,Complex.sub_im,coords_im,meanSpan]
      simp only [retreatGap,outerGap] at bal
      linarith only [bal]
    apply norm_pos_iff.mpr
    intro z
    rw [z,Complex.zero_im] at imag
    linarith only [imag,m]
  · by_contra! le
    have cmp := pow_le_pow_left₀ (norm_nonneg _) le 2
    linarith only [cmp,pos,a]

/-- A lower bound for the actual midpoint and dot defects on the equal-length
locus. The right side is positive away from simultaneous gap zeros. -/
theorem equalTest_defect_bound (test : equalTest f g (s,t,h) = 0)
    (hp : 0 < h) (m : 0 < meanSpan f g s t h) :
    h^2 * (|retreatGap f g s t h| + |outerGap f g (s,t,h)|)^2 ≤
      4 * (h^2 * ‖midDiff f g s t h‖^2 +
        dot (first f g s t h) (second f g s t h) ^ 2) := by
  let M := meanSpan f g s t h
  let d := dot (first f g s t h) (second f g s t h)
  have fac : M^2 * d = (h-M) * ((h+M)*(M^2 + (t-s)^2)) := by
    dsimp only [M,d]
    rw [equalTest_dot test]
    ring
  have cmp : h * M^2 ≤ (h+M) * (M^2 + (t-s)^2) :=
    mul_le_mul (le_add_of_nonneg_right m.le) (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _) (add_pos hp m).le
  have bnd : h^2 * (h-M)^2 ≤ d^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (M^2)^2 by unfold M; positivity)
    calc
      _ = (h-M)^2 * (h*M^2)^2 := by ring
      _ ≤ (h-M)^2 * ((h+M)*(M^2 + (t-s)^2))^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hp.le (sq_nonneg _)) cmp 2) (sq_nonneg _)
      _ = _ := by rw [← mul_pow,← fac,mul_pow]
  have aux (q p : ℝ) : (|q| + |p|)^2 ≤ 4 * ((q^2+p^2)/2) := by
    nlinarith only [sq_nonneg (|q|-|p|),sq_abs q,sq_abs p]
  have e := aux (retreatGap f g s t h) (outerGap f g (s,t,h))
  rw [← defects] at e
  dsimp only [d,M] at bnd
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg h),bnd]

/-- On a connected set joining both gap equations there is a point of equal
absolute gaps. No sign hypothesis on the retreat gap is needed. -/
theorem Diagonal.balanced {K : Set DepthTriple} (cf : Continuous f) (cg : Continuous g)
    (con : IsConnected K) (nonpos : ∀ p ∈ K, outerGap f g p ≤ 0)
    (nz : ∀ p ∈ K, outerGap f g p = 0 → retreatGap f g p.1 p.2.1 p.2.2 ≠ 0)
    (inner : ∃ p ∈ K, retreatGap f g p.1 p.2.1 p.2.2 = 0)
    (outer : ∃ p ∈ K, outerGap f g p = 0) :
    ∃ s t h, (s,t,h) ∈ K ∧ outerGap f g (s,t,h) < 0 ∧
      (retreatGap f g s t h = -outerGap f g (s,t,h) ∨
       retreatGap f g s t h = outerGap f g (s,t,h)) := by
  let q (p : DepthTriple) := retreatGap f g p.1 p.2.1 p.2.2
  let W (p : DepthTriple) := |q p| + outerGap f g p
  have cw : Continuous W := by unfold W q retreatGap outerGap; fun_prop
  obtain ⟨a,ha,ea⟩ := inner
  obtain ⟨b,hb,eb⟩ := outer
  have lo : W a ≤ 0 := by simpa [W,q,ea] using nonpos _ ha
  have hi : 0 ≤ W b := by simp [W,eb]
  obtain ⟨p,hp,e⟩ := con.2.intermediate_value ha hb cw.continuousOn ⟨lo,hi⟩
  change |q p| + outerGap f g p = 0 at e
  have n : outerGap f g p < 0 := by
    refine (nonpos _ hp).lt_of_ne fun z => nz p hp z ?_
    exact abs_eq_zero.mp (show |q p| = 0 by linarith)
  refine ⟨p.1,p.2.1,p.2.2,hp,n,?_⟩
  change q p = -outerGap f g p ∨ q p = outerGap f g p
  rcases le_total 0 (q p) with l|r
  · rw [abs_of_nonneg l] at e
    exact Or.inl (by linarith)
  · rw [abs_of_nonpos r] at e
    exact Or.inr (by linarith)

end SquarePeg.ArcReturn.PairedDepths
end
