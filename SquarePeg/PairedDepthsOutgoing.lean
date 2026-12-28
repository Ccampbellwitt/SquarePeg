import SquarePeg.PairedDepthsChartLevels
import SquarePeg.PairedDepthsEarlierLow

/-!
# A failed shortening on every outgoing cut

Taking the zero angular share fixes the second outer mark. This is the
chart of the all-shifts estimates. The shift is strictly inside the
cut, so the earlier low-point test needs no hypothesis on a remote tail.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {L S T : ℝ}

/-- A failed shortening in the fixed-right chart. We keep the strict
bounds on the shift and the outer gap. -/
structure OutgoingFailure (f g F G : ℝ → ℝ) (T x D u : ℝ) : Prop where
  small : |D| < T
  arm : armShift f T x D = 0
  out : 0 < axisGap f g T x D
  inner : endGap f g T x D = 0
  retreat : u ∈ Ioc 0 (T-x)
  failed : potential F G T (T-u) D ≤ 0

theorem forced_outgoing (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) : ∃ x D u, OutgoingFailure f g F G T x D u := by
  have v := ShiftChart.prescribed_valid (θ := fun _ => 0) tp continuous_const
    (fun _ => ⟨le_rfl,zero_le_one⟩)
  obtain ⟨s,h,u,i,sm,up,uh,o,a,m⟩ := ShiftChart.zero_failed hf hg tp
    (ShiftChart.forced w hf hg cf cg e j v tl)
  have sub (b : ℝ) : T-b-(T-s) = s-b := by ring
  refine ⟨T-h,T-s,u,sm,?_,?_,?_,⟨up,by rwa [sub_sub_cancel]⟩,?_⟩
  · rw [armShift,sub_sub_cancel,sub]
    unfold leftChange at a
    linarith only [a]
  · rw [axisGap,sub_sub_cancel,sub_sub_cancel]
    linarith only [o]
  · rw [endGap,sub_sub_cancel,sub]
    have eq : f (s-h) + g (T-h) = h := i.inner
    linarith only [eq]
  rw [potential,sub_sub_cancel,sub,sub_sub_cancel]
  unfold jointMass at m
  linarith only [m]

theorem no_arm_test (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (lp : 0 < L) : ¬ ArmTest f := by
  intro test
  obtain ⟨T,hT,good⟩ := every_outgoing_shift hf hg cg e j test
    (show 0 < L/12 by positivity)
  obtain ⟨x,D,u,h⟩ := forced_outgoing w hf hg cf cg e j hT.1 (by linarith [hT.2])
  have pos : 0 < u*(T-x)/1000 :=
    div_pos (mul_pos h.retreat.1 (h.retreat.1.trans_le h.retreat.2)) (by norm_num)
  exact pos.not_le ((good x D h.arm h.out.le h.inner u h.retreat).trans h.failed)

/-- An arbitrarily small support of the right arm and an earlier low
point of the left arm, tied to the same failed placement. -/
theorem forced_low_point (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (lp : 0 < L) (sp : 0 < S) :
    ∃ T ∈ Ioc 0 (S/2), ∃ m x D u, 0 ≤ m ∧ m ≤ g T/T + 1/250 ∧
      (∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z) ∧
      OutgoingFailure f g F G T x D u ∧ T-D < S ∧
      (∃ y ∈ Ico (T-D-u) (T-D), 0 < y ∧
        f y + 23/100*(T-x) < f (T-D) ∧ f y ≤ 251/500*f (T-D)) := by
  obtain ⟨T,hT,m,mn,mv,support⟩ := support_with_slack (by norm_num : (0:ℝ) < 1/250)
    hg cg (lt_min (half_pos sp) (show 0 < L/12 by positivity))
  obtain ⟨a,b⟩ := le_min_iff.mp hT.2
  obtain ⟨x,D,u,h⟩ := forced_outgoing w hf hg cf cg e j hT.1 (by linarith)
  exact ⟨T,⟨hT.1,a⟩,m,x,D,u,mn,mv,support,h,by linarith only [a,(abs_lt.mp h.small).1],
    earlier_low_point hf hg hT.1 cf e j mn mv support h.arm h.out.le h.inner
      h.retreat.1 h.retreat.2 h.failed⟩

theorem no_height_test (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (lp : 0 < L) (sp : 0 < S) : ¬ HeightTest f S := by
  intro test
  obtain ⟨T,_,m,x,D,u,_,_,_,h,lt,y,hy,yp,z,r⟩ :=
    forced_low_point w hf hg cf cg e j lp sp
  rcases test y (T-D) yp hy.2 lt.le with slow|high
  · linarith only [slow,z,hy.1,h.retreat.2]
  exact high.not_le r

end SquarePeg.ArcReturn.PairedDepths
end
