import SquarePeg.PairedDepthsPrior
import SquarePeg.PairedDepthsSheetStationary
import SquarePeg.PairedDepthsSignArc

/-!
# The actual inner equation along a signed shift

The coordinates s,t are fixed references. At offset y the inner
marks are s-y and t-y. The outer marks are obtained by adding
the sum of the two inner heights, so both pairs have shift t-s.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g : ℝ → ℝ} {L s t y h : ℝ}

def A (f g : ℝ → ℝ) (s t y : ℝ) := innerLeft f g (s-y) (t-y)
def B (f g : ℝ → ℝ) (s t y : ℝ) := innerLeft g f (t-y) (s-y)

theorem continuous_A (cf : Continuous f) (cg : Continuous g) (s t : ℝ) :
    Continuous (A f g s t) := by unfold A innerLeft outerLeft; fun_prop

theorem continuous_B (cf : Continuous f) (cg : Continuous g) (s t : ℝ) :
    Continuous (B f g s t) := by unfold B innerLeft outerLeft; fun_prop

theorem sum (f g : ℝ → ℝ) (s t y : ℝ) :
    A f g s t y + B f g s t y = earlierResidual f g s t y := by
  unfold A B earlierResidual earlierHeight innerLeft outerLeft
  rw [add_comm (g (t-y)) (f (s-y))]
  ring

theorem values (f g : ℝ → ℝ) (s t y : ℝ) :
    let k := earlierHeight f g s t y
    A f g s t y = leftChange f (s-y+k) (t-y+k) k ∧
    B f g s t y = rightChange g (s-y+k) (t-y+k) k := by
  simp only [leftChange,rightChange,add_sub_cancel_right,A,B,innerLeft,outerLeft,earlierHeight]
  rw [add_comm (g (t-y)) (f (s-y))]
  constructor <;> ring

theorem at_inner (p : NonnegativeInner f g (s,t,h)) :
    A f g s t h = leftChange f s t h ∧ B f g s t h = rightChange g s t h := by
  have v := values f g s t h
  have e : earlierHeight f g s t h = h := p.inner
  simpa only [e,sub_add_cancel] using v

theorem at_sum (p : NonnegativeInner f g (s,t,h)) :
    A f g s t h + B f g s t h = outerGap f g (s,t,h) := by
  rw [(at_inner p).1,(at_inner p).2]
  exact change_sum p

theorem nonzero (l : CornerLift (innerVector f g) L) (size : max s t ≤ L)
    (lo : 0 ≤ y) (hi : y < min s t) :
    ¬ (A f g s t y = 0 ∧ B f g s t y = 0) := by
  obtain ⟨sl,tl⟩ := max_le_iff.mp size
  obtain ⟨ys,yt⟩ := lt_min_iff.mp hi
  have mem : (s-y,t-y) ∈ chart L :=
    ⟨⟨(sub_pos.mpr ys).le,(sub_le_self _ lo).trans sl⟩,
      ⟨(sub_pos.mpr yt).le,(sub_le_self _ lo).trans tl⟩,add_pos (sub_pos.mpr ys) (sub_pos.mpr yt)⟩
  intro n
  apply l.nonzero _ mem
  exact Complex.ext ((inner_re f g _ _).trans n.1) ((inner_im f g _ _).trans n.2)

theorem stationary (hf : InCone f) (hg : InCone g) (hi : y < min s t)
    (z : A f g s t y + B f g s t y = 0) :
    let k := earlierHeight f g s t y
    FixedShiftStationary f g (t-s) (s-y+k) (t-y+k) k :=
  earlierResidual_stationary hf hg hi ((sum _ _ _ _ _).symm.trans z)

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
