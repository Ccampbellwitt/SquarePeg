import SquarePeg.PairedDepthsLift
import SquarePeg.RootProjection

/-!
# Bent comparisons from a positive inner placement

The comparison proceeds from the horizontal axis to (r,x). The
first coordinate may increase in between. The bend absorbs the
positive excess of the change of g over the change of x.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

def complementHeight (f : ℝ → ℝ) (s : ℝ) := s-f s

def outerLeft (f g : ℝ → ℝ) (r x : ℝ) := r + (f r+g x)
def innerLeft (f g : ℝ → ℝ) (r x : ℝ) := f (outerLeft f g r x) - f r - (x-r)
def bend (g : ℝ → ℝ) (r x y : ℝ) := r + max 0 (g x - g y - (x-y)) / 2

variable {f g : ℝ → ℝ} {r x y L : ℝ}

theorem inner_re (f g : ℝ → ℝ) (r x : ℝ) : (innerVector f g r x).re = innerLeft f g r x := by
  simp [innerVector,changes,leftChange,innerLeft,outerLeft]

theorem inner_im (f g : ℝ → ℝ) (r x : ℝ) : (innerVector f g r x).im = innerLeft g f x r := by
  simp [innerVector,changes,rightChange,innerLeft,outerLeft,add_comm (g x) (f r)]
  ring

theorem bend_chart (hg : InCone g) (rp : 0 < r) (xp : 0 < x) (sz : r+x ≤ L)
    (hy : y ∈ Icc 0 x) : (bend g r x y,y) ∈ chart L := by
  have mx : max 0 (g x - g y - (x-y)) ≤ x :=
    max_le xp.le (by linarith only [(hg.2 x xp).2,nonnegative_height hg y,hy.2])
  have mn := le_max_left (0:ℝ) (g x - g y - (x-y))
  have p : 0 < bend g r x y := by unfold bend; linarith
  exact ⟨⟨p.le,by unfold bend; linarith⟩,
    ⟨hy.1,by linarith only [hy.2,sz,rp]⟩,add_pos_of_pos_of_nonneg p hy.1⟩

theorem inner_complement (f g : ℝ → ℝ) (r x : ℝ) :
    innerLeft f g r x = 2*r - complementHeight f (outerLeft f g r x) -
      complementHeight g x := by
  unfold innerLeft complementHeight outerLeft
  ring

theorem bend_order (good : 0 ≤ innerLeft f g r x) (bad : innerLeft f g (bend g r x y) y < 0) :
    complementHeight f (outerLeft f g r x) <
      complementHeight f (outerLeft f g (bend g r x y) y) := by
  rw [inner_complement] at good bad
  have d : complementHeight g y - complementHeight g x ≤ 2 * (bend g r x y - r) := by
    unfold complementHeight bend
    linarith only [le_max_right 0 (g x - g y - (x-y))]
  linarith only [d,good,bad]

/-- The three alternatives are disjoint open conditions on the
comparison roots. All excluded records are at the original input. -/
theorem bent_records (hf : InCone f) (hg : InCone g) (rp : 0 < r)
    (hy : y ∈ Ico 0 x) (good : 0 ≤ innerLeft f g r x)
    (bad : innerLeft f g (bend g r x y) y < 0) :
    let s := outerLeft f g r x
    let u := outerLeft f g (bend g r x y) y
    (u < s ∧ ¬ RecordAt (complementHeight f) s) ∨
    (s < u ∧ g y < g x ∧ ¬ RecordAt (complementHeight g) x) ∨
    (s < u ∧ g x < g y ∧ ¬ RecordAt g x) := by
  let s := outerLeft f g r x
  let u := outerLeft f g (bend g r x y) y
  have c : complementHeight f s < complementHeight f u := bend_order good bad
  have n : 0 ≤ u := by
    have i : 0 ≤ bend g r x y := by
      unfold bend
      exact add_nonneg rp.le (div_nonneg (le_max_left _ _) (by norm_num))
    exact add_nonneg i (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))
  have ne : s ≠ u := fun e => c.ne (congrArg _ e)
  rcases lt_or_gt_of_ne ne with h|h
  · right
    rcases lt_or_ge (g x) (g y) with e|e
    · exact Or.inr ⟨h,e,fun recG => e.not_le (recG _ ⟨hy.1,hy.2.le⟩)⟩
    have j : x-y < g x-g y := by
      apply lt_of_not_ge
      intro small
      have eq : bend g r x y = r := by
        unfold bend
        rw [max_eq_left (sub_nonpos.mpr small),zero_div,add_zero]
      unfold u s outerLeft at h
      rw [eq] at h
      linarith
    refine Or.inl ⟨h,by linarith [hy.2],?_⟩
    intro recG
    have k := recG _ ⟨hy.1,hy.2.le⟩
    unfold complementHeight at k
    linarith
  exact Or.inl ⟨h,fun recF => c.not_le (recF _ ⟨n,h.le⟩)⟩

end SquarePeg.ArcReturn.PairedDepths
end
