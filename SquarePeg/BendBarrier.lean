import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The disk comparison and radial obstruction. Winding invariance and
the choice of the compact triangle family are geometric inputs. -/
noncomputable section
namespace SquarePeg.BendBarrier

/-- Scalar products of a purported chord hit with the endpoints.
The center segment misses the chord for an acute angle even when
the endpoint distances exceed the disk radius. -/
theorem acute_misses_disk_segment {a b t vv ww vw cv cw : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (ht : 0 ≤ t) (le : t ≤ 1)
    (v : 0 < vv) (w : 0 < ww) (acute : 0 < vw)
    (dv : 2*cv ≤ vv) (dw : 2*cw ≤ ww)
    (hitv : a*vv+b*vw=t*cv) (hitw : a*vw+b*ww=t*cw) : False := by
  have mv := mul_le_mul_of_nonneg_left dv ht
  have mw := mul_le_mul_of_nonneg_left dw ht
  have av : 2*a ≤ t := by
    apply le_of_mul_le_mul_right _ v
    nlinarith [mul_nonneg hb acute.le]
  have bw : 2*b ≤ t := by
    apply le_of_mul_le_mul_right _ w
    nlinarith [mul_nonneg ha acute.le]
  have aa : 2*a = t := by linarith
  have bpos : 0 < b := by linarith
  nlinarith [congrArg (fun x : ℝ => x*vv) aa, mul_pos bpos acute]

/-- The nearest label stays strictly inside the swept band. -/
theorem tangent_band {ε u : ℝ} (small : ε ≤ 1/4096)
    (near : |u-3/4| ≤ 1/8+2*ε) : 1/2 < u ∧ u < 1-4*ε := by
  rw [abs_le] at near
  constructor <;> linarith

/-- A continuous integer winding cannot record a unit jump between
two tangent disks on the same connected family. -/
theorem no_winding_jump {T : Type*} [TopologicalSpace T] {K : Set T}
    {f : T → ℝ} {a b : T} {j : ℤ} (hc : IsPreconnected K)
    (cont : ContinuousOn f K) (whole : ∀ x ∈ K, ∃ i : ℤ, f x = (i : ℝ))
    (ha : a ∈ K) (hb : b ∈ K) (fa : f a = (j : ℝ))
    (fb : f b = (j : ℝ)+1) : False := by
  obtain ⟨z,hz,eq⟩ := hc.intermediate_value ha hb cont
    (show (j : ℝ) + 1/2 ∈ Set.Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
  obtain ⟨i,hi⟩ := whole z hz
  have lo : j < i := by
    exact_mod_cast (show (j : ℝ) < (i : ℝ) by linarith)
  have up : i < j+1 := by
    exact_mod_cast (show (i : ℝ) < (j : ℝ)+1 by linarith)
  omega

/-- Take a maximum on the initial arc to exclude a middle mark
that is earlier in arm order and strictly farther from the tip. -/
theorem no_radial_reversal {T : Type*} [TopologicalSpace T]
    {K : Set T} (comp : IsCompact K)
    {r : T → ℝ} (cont : ContinuousOn r K)
    (somePos : ∃ x ∈ K, 0 < r x)
    (step : ∀ x ∈ K, 0 < r x → ∃ y ∈ K, r x < r y) : False := by
  obtain ⟨z,hz,hpos⟩ := somePos
  obtain ⟨x,hx,hmax⟩ := comp.exists_isMaxOn ⟨z,hz⟩ cont
  have h : 0 < r x := hpos.trans_le (hmax hz)
  obtain ⟨y,hy,more⟩ := step x hx h
  exact (not_lt_of_ge (hmax hy)) more

end SquarePeg.BendBarrier
