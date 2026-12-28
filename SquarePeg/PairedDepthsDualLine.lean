import SquarePeg.PairedDepthsNegativeExcursion

/-! # Returning to the true outer equation -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g : ℝ → ℝ} {s t a b u y T : ℝ}

def dual (f g : ℝ → ℝ) (s t u : ℝ) : DepthTriple :=
  (s-u,t-u,earlierHeight f g s t u)

def outerA (f g : ℝ → ℝ) (s t u : ℝ) :=
  leftChange f (s-u) (t-u) (earlierHeight f g s t u)

def outerB (f g : ℝ → ℝ) (s t u : ℝ) :=
  rightChange g (s-u) (t-u) (earlierHeight f g s t u)

theorem dual_sum (f g : ℝ → ℝ) (s t u : ℝ) :
    outerA f g s t u + outerB f g s t u =
      retreatGap f g s t (returning f g s t u) - u := by
  unfold outerA outerB leftChange rightChange retreatGap returning
  rw [← sub_sub,← sub_sub t]
  unfold earlierHeight
  ring

theorem at_stationary (r : returning f g s t (retreatGap f g s t y) = y) :
    dual f g s t (retreatGap f g s t y) = placement f g s t y ∧
    outerA f g s t (retreatGap f g s t y) = A f g s t y ∧
    outerB f g s t (retreatGap f g s t y) = B f g s t y := by
  have u : retreatGap f g s t y = y-earlierHeight f g s t y := by
    unfold earlierHeight retreatGap
    ring
  have h : earlierHeight f g s t (retreatGap f g s t y) = earlierHeight f g s t y := by
    unfold returning at r
    linarith only [u,r]
  simp only [dual,placement,outerA,outerB,h]
  simp only [u,
    show s-(y-earlierHeight f g s t y) = s-y+earlierHeight f g s t y by ring,
    show t-(y-earlierHeight f g s t y) = t-y+earlierHeight f g s t y by ring]
  exact ⟨trivial,(values _ _ _ _ _).1.symm,(values _ _ _ _ _).2.symm⟩

/-- Returning at every intermediate outer offset gives actual inner
marks. They need not be between the two endpoint pairs. -/
theorem Excursion.dual_marks (d : Excursion f g s t a b) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (size : max s t ≤ 2*T) (lo : 0 ≤ a)
    (hi : b < min s t) (hu : u ∈ uIcc (retreatGap f g s t a) (retreatGap f g s t b)) :
    let p := dual f g s t u
    0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < 6*T ∧
      p.2.1-p.1 = t-s ∧ outerGap f g p = 0 := by
  obtain ⟨y,hy,rfl,bd⟩ := d.covers cf cg hu
  have m := placement_marks hf hg (lo.trans hy.1) (hy.2.trans_lt hi)
  have small : retreatGap f g s t y = y-earlierHeight f g s t y := by
    unfold earlierHeight retreatGap
    ring
  have l : retreatGap f g s t y < min s t := by
    rw [small]
    exact (sub_lt_self _ m.1).trans (hy.2.trans_lt hi)
  have kp := add_pos (hf.2 _ (sub_pos.mpr (lt_min_iff.mp l).1)).1
    (hg.2 _ (sub_pos.mpr (lt_min_iff.mp l).2)).1
  have upper := bd.trans_lt (hy.2.trans_lt hi)
  unfold returning at upper
  simp only [dual,cutoff,outerGap,sub_self]
  refine ⟨kp,lt_min ?_ ?_,?_,by ring,by unfold earlierHeight; ring⟩
  · linarith only [(lt_min_iff.mp upper).1]
  · linarith only [(lt_min_iff.mp upper).2]
  rw [small,← sub_add,← sub_add t]
  exact m.2.2.1.trans_le (by linarith only [size])

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
