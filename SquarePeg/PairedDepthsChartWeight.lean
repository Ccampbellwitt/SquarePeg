import SquarePeg.PairedDepthsChartBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Realizing a prescribed share on the central interval

On each outer interval of width T we interpolate to a constant weight.
The primitive starting at zero then meets the upper bounds on both marks.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Set Lattice

variable {θ : ℝ → ℝ} {T z : ℝ}

private def ramp (a : ℝ) := min 1 (max 0 a)

private theorem ramp_one {a : ℝ} (h : 1 ≤ a) : ramp a = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

private theorem ramp_zero {a : ℝ} (h : a ≤ 0) : ramp a = 0 := by
  simp [ramp,max_eq_left h]

def tapered (T : ℝ) (θ : ℝ → ℝ) (z : ℝ) :=
  θ z * ramp ((2*T-z)/T) + (1-θ z) * ramp ((-T-z)/T)

theorem tapered_eq (tp : 0 < T) (θ : ℝ → ℝ) (hz : |z| ≤ T) :
    tapered T θ z = θ z := by
  obtain ⟨l,r⟩ := abs_le.mp hz
  rw [tapered, ramp_one ((le_div_iff₀ tp).mpr (by linarith only [r])),
    ramp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith only [l]) tp.le)]
  ring

private theorem tapered_left (tp : 0 < T) (θ : ℝ → ℝ) (hz : z ≤ -(2*T)) :
    tapered T θ z = 1 := by
  rw [tapered, ramp_one ((le_div_iff₀ tp).mpr (by linarith)),
    ramp_one ((le_div_iff₀ tp).mpr (by linarith))]
  ring

private theorem tapered_right (tp : 0 < T) (θ : ℝ → ℝ) (hz : 2*T ≤ z) :
    tapered T θ z = 0 := by
  rw [tapered, ramp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) tp.le),
    ramp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) tp.le)]
  ring

theorem tapered_cont (T : ℝ) (cθ : Continuous θ) : Continuous (tapered T θ) := by
  unfold tapered ramp
  fun_prop

theorem tapered_range (T : ℝ) (rng : ∀ z, θ z ∈ Icc 0 1) (z : ℝ) :
    tapered T θ z ∈ Icc 0 1 := by
  have lo := (rng z).1
  have hi := sub_nonneg.mpr (rng z).2
  have lc (a : ℝ) : 0 ≤ ramp a := le_min zero_le_one (le_max_left _ _)
  have hc (a : ℝ) : ramp a ≤ 1 := min_le_left _ _
  unfold tapered
  refine ⟨add_nonneg (mul_nonneg lo (lc _)) (mul_nonneg hi (lc _)),?_⟩
  exact (add_le_add (mul_le_of_le_one_right lo (hc _))
    (mul_le_of_le_one_right hi (hc _))).trans (by linarith)

def prescribed (T : ℝ) (θ : ℝ → ℝ) : ShiftChart where
  u z := ∫ w in (0:ℝ)..z, tapered T θ w
  weight := tapered T θ

theorem prescribed_u (tp : 0 < T) (θ : ℝ → ℝ) (hz : |z| ≤ T) :
    (prescribed T θ).u z = ∫ w in (0:ℝ)..z, θ w := by
  apply intervalIntegral.integral_congr
  intro y hy
  have k := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-T) T from
    ⟨neg_nonpos.mpr tp.le,tp.le⟩) (show z ∈ Icc (-T) T from abs_le.mp hz)
  exact tapered_eq tp θ (abs_le.mpr (k hy))

theorem prescribed_zero (tp : 0 < T) (hz : |z| ≤ T) :
    (prescribed T (fun _ => 0)).u z = 0 := by
  rw [prescribed_u tp _ hz,intervalIntegral.integral_zero]

theorem primitive_cap {u w : ℝ → ℝ} (tp : 0 < T) (zero : u 0 = 0)
    (der : ∀ z, HasDerivAt u (w z) z) (rng : ∀ z, w z ∈ Icc 0 1)
    (lo : ∀ z, z ≤ -(2*T) → w z = 1) (hi : ∀ z, 2*T ≤ z → w z = 0)
    (z : ℝ) : u z ≤ 2*T ∧ u z-z ≤ 2*T := by
  obtain ⟨mu,mv⟩ := monotone_pair der rng
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun z => (der z).continuousAt
  have p : 0 < 2*T := by positivity
  have a : u (2*T) ≤ 2*T := by
    have h := mv p.le
    dsimp only at h
    linarith only [zero,h]
  have b := mu (neg_nonpos.mpr p.le)
  constructor
  · rcases le_or_gt z (2*T) with h|h
    · exact (mu h).trans a
    obtain ⟨c,r,d⟩ := exists_hasDerivAt_eq_slope u w h cu.continuousOn (fun x _ => der x)
    rw [hi c r.1.le,eq_div_iff (sub_pos.mpr h).ne'] at d
    linarith only [a,d]
  rcases le_or_gt (-(2*T)) z with h|h
  · have d := mv h
    dsimp only at d
    linarith only [b,zero,d]
  obtain ⟨c,r,d⟩ := exists_hasDerivAt_eq_slope u w h cu.continuousOn (fun x _ => der x)
  rw [lo c r.2.le,eq_div_iff (sub_pos.mpr h).ne'] at d
  linarith only [b,zero,d]

theorem prescribed_valid (tp : 0 < T) (cθ : Continuous θ)
    (rng : ∀ z, θ z ∈ Icc 0 1) : (prescribed T θ).Valid T := by
  have ct := tapered_cont T cθ
  have zero : (prescribed T θ).u 0 = 0 := intervalIntegral.integral_same
  have der (z : ℝ) : HasDerivAt (prescribed T θ).u (tapered T θ z) z :=
    intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 z)
      (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
  exact ⟨tp,zero,der,ct,tapered_range T rng,primitive_cap tp zero der (tapered_range T rng)
    (fun _ => tapered_left tp θ) (fun _ => tapered_right tp θ)⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
