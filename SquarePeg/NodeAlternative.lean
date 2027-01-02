import SquarePeg.NodeSurvival

/-!
# A finite-time alternative for every sufficiently large stack

Either a full angular test is reached by a given time, or a trajectory
has crossed some monitored interval by then. The comparison rules out
this alternative when the exterior ceiling is below two and the area
of a monitored interval dominates the weight as specified.

The geometric assertion that these are the only possibilities is an
input. In particular, this result does not produce the trajectories.
-/

noncomputable section
namespace SquarePeg.PegScale.Node
open Set Real Filter Topology
universe u v

structure Reached (I : Type v) (p M C H t : ℝ) where
  compare : Sweep.{u} I
  test : Angular compare
  same : test.period = p
  scale : test.Contracts C (exp (-t))
  path : ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 t) ∧ f 0 ≤ H + M ∧
    (∀ s ∈ Ioo 0 t, H < f s → ∃ d ≤ H - f s, HasDerivAt f d s) ∧
    compare.cost test.middle test.first ≤ (p/2)*f t ∧
    compare.cost test.last test.middle ≤ (p/2)*f t

variable {I : Type v} {p M C H a k : ℝ}

theorem late_obstruction (pp : 0 < p) (mp : 0 ≤ M) (cp : 0 ≤ C) (low : H < 2) :
    ∀ᶠ t : ℝ in atTop, ¬ Nonempty (Reached.{u} I p M C H t) := by
  have z := tendsto_exp_neg_atTop_nhds_zero
  have small : ∀ᶠ t in atTop, 2 * (exp (-t)*C) < p :=
    (tendsto_const_nhds.mul (z.mul tendsto_const_nhds)).eventually
      (gt_mem_nhds (show 2 * ((0:ℝ)*C) < p by simpa using pp))
  have g : Tendsto (fun t => 2 - 2*(exp (-t)*C)/p) atTop
      (𝓝 (2 - 2*(0*C)/p)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul (z.mul tendsto_const_nhds)).div_const _)
  have h : Tendsto (fun t => H + M * exp (-t)) atTop (𝓝 (H + M * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul z)
  have q := h.eventually_lt g (by simpa using low)
  filter_upwards [eventually_ge_atTop (0:ℝ),small,q] with t ht st qt
  rintro ⟨A⟩
  obtain ⟨f,cf,b,d,l,r⟩ := A.path
  rw [← A.same] at st qt
  exact not_le.mpr qt (A.test.escape ht mp cp st A.scale f cf b d (by rw [A.same]; exact l) (by rw [A.same]; exact r))

theorem finite_alternative (pp : 0 < p) (mp : 0 ≤ M) (cp : 0 ≤ C)
    (low : H < 2) (pa : 0 < a) (hk : 0 ≤ k) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ N : ℕ in atTop,
      ¬ (Nonempty (Reached.{u} I p M C H t) ∨
        ∃ b, √(2*a/N) ≤ b ∧ Crosses t b (2*a/N) k) := by
  filter_upwards [late_obstruction.{u} (I := I) pp mp cp low] with t late
  filter_upwards [many_no_crossing t pa hk] with N small
  rintro (h|⟨b,hb,j⟩)
  · exact late h
  · exact small b hb j

end SquarePeg.PegScale.Node
