import SquarePeg.PairedDepthsChartFaces
import SquarePeg.PairedDepthsTerrainActionDeriv

/-! # Critical points and boundary signs of the smoothed action -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε L : ℝ} {x : Vec}

theorem terrain_critical (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε < T)
    (tl : 6*T ≤ L) (hx : x ∈ domain) (zero : ∀ i, terrainD f g T ε x i = 0) :
    x 0 = 0 ∧ terrainU F G T ε x = 0 :=
  ShiftChart.critical (F := F) (G := G) w hf hg (smooth_chart_valid ep et) tl hx zero

theorem terrain_regular (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (tl : 6*T ≤ L) :
    RegularBox (terrainU F G T ε) (terrainD f g T ε) :=
  ShiftChart.regular w hf hg cf cg e j (smooth_chart_valid ep et) tl

end SquarePeg.ArcReturn.PairedDepths
end
