import SquarePeg.PairedDepthsTerrainActionBase
import SquarePeg.PairedDepthsChartDeriv

/-! # Coordinate derivatives of the smoothed action -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε : ℝ}

theorem terrain_cont (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (T ε : ℝ) : Continuous (terrainU F G T ε) :=
  ShiftChart.action_cont (P := smoothChart ε) e j T (smooth_chart_u ε)

theorem terrain_slopes (cf : Continuous f) (cg : Continuous g) (T : ℝ)
    (ep : 0 < ε) : Continuous (terrainD f g T ε) :=
  ShiftChart.slopes (P := smoothChart ε) cf cg T (smooth_chart_u ε) (smooth_chart_weight ep)

theorem terrain_deriv (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (T : ℝ) (ep : 0 < ε) (x : Vec) (i : Axis) :
    HasDerivAt (fun z => terrainU F G T ε (change x i z)) (terrainD f g T ε x i) (x i) :=
  ShiftChart.deriv (P := smoothChart ε) (T := T) e j (smooth_chart_deriv ep) x i

end SquarePeg.ArcReturn.PairedDepths
end
