import SquarePeg.SplitLobeChart
import SquarePeg.AnchoredChart

/-!
# Completing the split-lobe sector construction

The winding computation at P gives both lifts. The resulting sectors
use the original signed distance and put both marked predictions
strictly inside. This does not construct a family of parents.
-/

noncomputable section
namespace SquarePeg.SplitLobeAnchors
open Encounter ChartBundle PolygonChart SplitLobe SplitLobeChart
  AlignedIncidence LiftRedundancy RhoAlphaConstruction

theorem lifts : Nonempty (TwoLifts γ) :=
  AnchoredChart.twoLifts_of_winding_one continuous_γ γ_periodic
    (fun _ _ h h' => γ_inj h h') P_notMem_range winding_P

theorem chart : Nonempty (ChartData γ) :=
  chartData_splitLobe_iff_twoLifts.mpr lifts

theorem sectors :
    ∃ k : SidePasting.Sectors γ, SidePasting.Calibrated k ∧ k.ρ = windingRho γ ∧
      0 < k.ρ P ∧ 0 < k.ρ (P * Rsl) := by
  obtain ⟨L⟩ := lifts
  let D := chartData_of_twoLifts continuous_γ γ_periodic (fun _ _ h h' => γ_inj h h') L
  exact ⟨D.sectors,D.calibrated,rfl,windingRho_P_pos,windingRho_P_mul_Rsl_pos⟩

end SquarePeg.SplitLobeAnchors
end
