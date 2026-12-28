import SquarePeg.PairedDepthsShiftPassage

/-!
# An equal-diagonal test on actual placements

In the local graph coordinates the four points in cyclic parameter order
are the upper inner, lower inner, lower outer and upper outer points.
The two diagonal vectors point from the inner to the outer points.
The test restricts to the labelled change times the depth at stationarity.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths

namespace Diagonal

/-- Mean of the two vertical spans. -/
def meanSpan (f g : ℝ → ℝ) (s t h : ℝ) : ℝ :=
  (f (s-h) + g (t-h) + (f s + g t)) / 2

/-- Signed rise between the centers of the two transverse sides. -/
def rise (f g : ℝ → ℝ) (s t h : ℝ) : ℝ :=
  (f s - f (s-h) - (g t - g (t-h))) / 2

def upper (f : ℝ → ℝ) (s : ℝ) : ℂ := coords s (f s)
def lower (g : ℝ → ℝ) (t : ℝ) : ℂ := coords t (-g t)

def first (f g : ℝ → ℝ) (s t h : ℝ) : ℂ :=
  lower g t - upper f (s-h)

def second (f g : ℝ → ℝ) (s t h : ℝ) : ℂ :=
  upper f s - lower g (t-h)

/-- Midpoint of the first diagonal minus that of the second. -/
def midDiff (f g : ℝ → ℝ) (s t h : ℝ) : ℂ :=
  (lower g t + upper f (s-h))/2 - (upper f s + lower g (t-h))/2

def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

end Diagonal

open Diagonal

/-- Minus one quarter of the squared length difference of the two diagonals. -/
def equalTest (f g : ℝ → ℝ) (p : DepthTriple) : ℝ :=
  meanSpan f g p.1 p.2.1 p.2.2 * rise f g p.1 p.2.1 p.2.2 - p.2.2 * (p.2.1-p.1)

variable {f g : ℝ → ℝ} {D s t h : ℝ}

theorem equalTest_cont (cf : Continuous f) (cg : Continuous g) :
    Continuous (equalTest f g) := by
  unfold equalTest meanSpan rise
  fun_prop

theorem equalTest_stationary (st : FixedShiftStationary f g D s t h) :
    equalTest f g (s,t,h) = h * leftChange f s t h := by
  have m : meanSpan f g s t h = h := by
    rw [meanSpan,st.inner,st.outer]
    ring
  have d : rise f g s t h = leftChange f s t h + (t-s) := by
    unfold rise leftChange
    linarith only [st.inner,st.outer]
  change meanSpan f g s t h * rise f g s t h - h * (t-s) = _
  rw [m,d]
  ring

namespace Diagonal

theorem first_eq (f g : ℝ → ℝ) (s t h : ℝ) :
    first f g s t h = coords (h+(t-s)) (rise f g s t h - meanSpan f g s t h) := by
  apply Complex.ext <;> simp [first,lower,upper,rise,meanSpan] <;> ring

theorem second_eq (f g : ℝ → ℝ) (s t h : ℝ) :
    second f g s t h = coords (h-(t-s)) (rise f g s t h + meanSpan f g s t h) := by
  apply Complex.ext <;> simp [second,lower,upper,rise,meanSpan] <;> ring

theorem midDiff_eq (f g : ℝ → ℝ) (s t h : ℝ) :
    midDiff f g s t h =
      coords 0 (-(retreatGap f g s t h + outerGap f g (s,t,h))/2) := by
  apply Complex.ext <;> simp [midDiff,lower,upper,retreatGap,outerGap] <;> ring

theorem meanSpan_eq (f g : ℝ → ℝ) (s t h : ℝ) :
    meanSpan f g s t h = h + (outerGap f g (s,t,h) - retreatGap f g s t h)/2 := by
  simp only [meanSpan,outerGap,retreatGap]
  ring

theorem meanSpan_pos (hf : InCone f) (hg : InCone g) (hp : 0 < h) (dep : h < min s t) :
    0 < meanSpan f g s t h := by
  obtain ⟨hs,ht⟩ := lt_min_iff.mp dep
  exact half_pos (add_pos (add_pos (hf.2 _ (sub_pos.mpr hs)).1 (hg.2 _ (sub_pos.mpr ht)).1)
    (add_pos (hf.2 _ (hp.trans hs)).1 (hg.2 _ (hp.trans ht)).1))

/-- The squared midpoint separation and squared span error account for
both scalar defects, even without imposing the test. -/
theorem defects (f g : ℝ → ℝ) (s t h : ℝ) :
    ‖midDiff f g s t h‖^2 + (h - meanSpan f g s t h)^2 =
      (retreatGap f g s t h ^ 2 + outerGap f g (s,t,h) ^ 2)/2 := by
  rw [midDiff_eq,meanSpan_eq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,coords_re,coords_im]
  ring

theorem dot_eq (f g : ℝ → ℝ) (s t h : ℝ) :
    dot (first f g s t h) (second f g s t h) =
      h^2 - meanSpan f g s t h ^ 2 + (rise f g s t h ^ 2 - (t-s)^2) := by
  rw [first_eq,second_eq,dot,coords_re,coords_re,coords_im,coords_im]
  ring

end Diagonal

theorem equalTest_norm (f g : ℝ → ℝ) (s t h : ℝ) :
    ‖first f g s t h‖^2 - ‖second f g s t h‖^2 = -4 * equalTest f g (s,t,h) := by
  simp only [first_eq,second_eq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,coords_re,
    coords_im,equalTest]
  ring

theorem equalTest_iff :
    equalTest f g (s,t,h) = 0 ↔ ‖first f g s t h‖^2 = ‖second f g s t h‖^2 := by
  have n := equalTest_norm f g s t h
  constructor <;> intro e <;> linarith only [n,e]

theorem equalTest_dot (test : equalTest f g (s,t,h) = 0) :
    meanSpan f g s t h ^ 2 * dot (first f g s t h) (second f g s t h) =
      (h^2 - meanSpan f g s t h ^ 2) * (meanSpan f g s t h ^ 2 + (t-s)^2) := by
  rw [dot_eq]
  change meanSpan f g s t h * rise f g s t h - h * (t-s) = 0 at test
  linear_combination (meanSpan f g s t h * rise f g s t h + h * (t-s)) * test

end SquarePeg.ArcReturn.PairedDepths
end
