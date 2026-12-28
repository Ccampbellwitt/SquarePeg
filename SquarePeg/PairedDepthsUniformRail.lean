import SquarePeg.PairedDepthsTerrainAction

/-! # A rail and a positive action floor independent of the smoothing parameter -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

variable {f g F G : ℝ → ℝ} {T : ℝ}

theorem terrain_passage (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) :
    ∃ b d : ℝ, 0 < d ∧ ∀ ε ∈ Ioo 0 T, Passage (terrainU F G T ε) b d := by
  obtain ⟨b,d,dp,all⟩ := ShiftChart.passage hf hg cf cg e j tp
  exact ⟨b,d,dp,fun ε h => all (smoothChart ε) (smooth_chart_valid h.1 h.2)⟩

end SquarePeg.ArcReturn.PairedDepths
end
