import SquarePeg.ActionBarrier
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A finite obstruction to a complete contracting deformation

We compare the upper bound on a trajectory that realizes the
reverse cost bound with a lower bound from the action interval.
Only one late time is needed, and its maximizing input may depend
on the time.
-/
noncomputable section
namespace SquarePeg.PegScale
open Real Set Filter Topology
universe u v

variable {I : Type v} {F : Sweep.{u} I} {H M C t : ℝ}

theorem Angular.escape (A : Angular F) (t₀ : 0 ≤ t) (mp : 0 ≤ M) (cp : 0 ≤ C)
    (small : 2*(exp (-t)*C) < A.period)
    (scale : A.Contracts C (exp (-t))) (f : ℝ → ℝ)
    (cont : ContinuousOn f (Icc 0 t)) (start : f 0 ≤ H + M)
    (flow : ∀ s ∈ Ioo 0 t, H < f s → ∃ d ≤ H - f s, HasDerivAt f d s)
    (l : F.cost A.middle A.first ≤ (A.period/2)*f t)
    (r : F.cost A.last A.middle ≤ (A.period/2)*f t) :
    2 - 2*(exp (-t)*C) / A.period ≤ H + M * exp (-t) :=
  (A.radius_floor (exp_pos _).le cp scale small l r).trans
    (barrier_bound t₀ mp cont start flow)

structure LongFlow (I : Type v) (H M C : ℝ) where
  period : ℝ
  pos : 0 < period
  compare : ℝ → Sweep.{u} I
  test : ∀ t, Angular (compare t)
  same : ∀ t, (test t).period = period
  scale : ∀ t, 0 ≤ t → (test t).Contracts C (exp (-t))
  path : ∀ t, 0 ≤ t → ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 t) ∧ f 0 ≤ H + M ∧
    (∀ s ∈ Ioo 0 t, H < f s → ∃ d ≤ H - f s, HasDerivAt f d s) ∧
    (compare t).cost (test t).middle (test t).first ≤ (period/2)*f t ∧
    (compare t).cost (test t).last (test t).middle ≤ (period/2)*f t

theorem LongFlow.floor (L : LongFlow.{u} I H M C) (mp : 0 ≤ M) (cp : 0 ≤ C) :
    2 ≤ H := by
  have z := tendsto_exp_neg_atTop_nhds_zero
  have small : ∀ᶠ t in atTop, 2 * (exp (-t)*C) < L.period :=
    (tendsto_const_nhds.mul (z.mul tendsto_const_nhds)).eventually
      (gt_mem_nhds (show 2 * ((0:ℝ)*C) < L.period by simpa using L.pos))
  have d : ∀ᶠ t in atTop,
      2 - 2*(exp (-t)*C)/L.period ≤ H + M * exp (-t) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),small] with t ht h
    obtain ⟨f,cont,start,flow,l,r⟩ := L.path t ht
    rw [← L.same t] at h l r ⊢
    exact (L.test t).escape ht mp cp h (L.scale t ht) f cont start flow l r
  have g : Tendsto (fun t => 2 - 2*(exp (-t)*C)/L.period) atTop
      (𝓝 (2 - 2*(0*C)/L.period)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul (z.mul tendsto_const_nhds)).div_const _)
  have h : Tendsto (fun t => H + M * exp (-t)) atTop (𝓝 (H + M * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul z)
  simpa using le_of_tendsto_of_tendsto g h d

end SquarePeg.PegScale
