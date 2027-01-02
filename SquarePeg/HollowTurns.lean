import SquarePeg.SquareReplacement

/-!
# Arbitrarily many turns with a straight exit

These statements concern a single open arm. Its radius is strictly
increasing, and its angular advance before any positive excess level
is unbounded. All four points in the exclusion are genuine points.
-/

noncomputable section
namespace SquarePeg.Hollow
open Real Set

theorem twist_at (t : ℝ) (ht : 0 < t) :
    ∃ q : ℝ, 0 < q ∧ twist q = -t := by
  have hv : 0 < exp (100*t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  have he : 0 < exp (exp (100*t) - 1) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hv)
  refine ⟨1/(exp (exp (100*t)-1)-1),one_div_pos.mpr he,?_⟩
  unfold twist height
  rw [one_div_one_div,add_sub_cancel,log_exp,add_sub_cancel,log_exp]
  ring

theorem earlier (M b : ℝ) (hb : 0 < b) : ∃ a ∈ Ioo (0 : ℝ) b, M < twist b - twist a := by
  obtain ⟨a,ha,he⟩ := twist_at (|M|+|twist b|+1) (by positivity)
  have h : M < twist b - twist a := by
    linarith [le_abs_self M,neg_le_abs (twist b)]
  refine ⟨a,⟨ha,?_⟩,h⟩
  by_contra! hba
  linarith [(slower_twist hb hba).1,abs_nonneg M,neg_le_abs (twist b)]

theorem continuous_twist : ContinuousOn twist (Ioi 0) := by
  have h : ContinuousOn (fun q : ℝ => 1 + 1/q) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id
      (fun _ hx => (show (0 : ℝ) < _ from hx).ne'))
  have ch : ContinuousOn height (Ioi 0) :=
    continuousOn_const.add (h.log (by intro q hq; have : 0 < q := hq; positivity))
  exact (ch.log (fun _ hx => (height_pos hx).ne')).neg.div_const _

theorem point_injective (f : ℝ → ℝ) : InjOn (point f) (Ioi 0) := by
  intro x hx y hy h
  have he := congrArg level h
  rw [level_point f hx,level_point f hy] at he
  exact add_left_cancel he

theorem continuous_point {f : ℝ → ℝ} (h : ContinuousOn f (Ioi 0)) :
    ContinuousOn (point f) (Ioi 0) :=
  let c := (continuousOn_const.add continuousOn_id).sqrt (s := Ioi (0:ℝ)) (f := fun x => 1 + x)
  (c.mul (Real.continuous_cos.comp_continuousOn h)).prodMk
    (c.mul (Real.continuous_sin.comp_continuousOn h))

/-- Truncate only the angle. This simpler continuous version is
sufficient for a straight ray and arbitrarily many earlier turns. -/
def flat (b q : ℝ) : ℝ := min (twist q - twist b) 0

theorem slower_flat (b : ℝ) : Slower (flat b) := by
  apply slower_twist.compose (g := fun x => min (x - twist b) 0)
  intro x y h
  rcases le_total y (twist b) with hy|hy
  · rw [min_eq_left (by linarith : y - twist b ≤ 0),
      min_eq_left (by linarith : x - twist b ≤ 0)]
    constructor <;> linarith
  rw [min_eq_right (by linarith : 0 ≤ y - twist b)]
  rcases le_total x (twist b) with hx|hx
  · rw [min_eq_left (by linarith : x - twist b ≤ 0)]
    constructor <;> linarith
  rw [min_eq_right (by linarith : 0 ≤ x - twist b)]
  constructor <;> linarith

/-- The number of turns is independent of the size of the hollow band. -/
theorem straight_exit (b : ℝ) (hb : 0 < b) :
    ¬ HasSquare (point (flat b) '' Ioi 0) ∧
    ContinuousOn (point (flat b)) (Ioi 0) ∧ InjOn (point (flat b)) (Ioi 0) ∧
    (∀ q, b ≤ q → point (flat b) q = (√(1+q),0)) ∧
    (∀ M : ℝ, ∃ a ∈ Ioo (0 : ℝ) b, M < flat b b - flat b a) := by
  refine ⟨Slower.exclusion (slower_flat b),continuous_point
    (continuousOn_iff_continuous_restrict.mpr
      ((continuousOn_iff_continuous_restrict.mp (continuous_twist.sub continuousOn_const)).min
        continuous_const)),point_injective _,?_,?_⟩
  · intro q hq
    have hf : flat b q = 0 := min_eq_right (slower_twist hb hq).1
    simp [point,hf]
  · intro M
    obtain ⟨a,ha,he⟩ := earlier M b hb
    refine ⟨a,ha,?_⟩
    have hu : flat b a ≤ twist a - twist b := min_le_left _ _
    have h₀ : flat b b = 0 := by simp [flat]
    linarith

end SquarePeg.Hollow
