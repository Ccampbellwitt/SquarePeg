import SquarePeg.PairedDepthsChartFailure
import SquarePeg.PairedDepthsChartRail
import SquarePeg.PairedDepthsTerrainActionFaces

/-! # Small positive rails and the failed shortening on a smooth top cut -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε : ℝ}

theorem terrain_rail (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) :
    ∀ η : ℝ, 0 < η → ∃ b ∈ Ioo 0 (min η 1), Rail (terrainU F G T ε) b :=
  ShiftChart.rail hf hg cf cg e j (smooth_chart_valid ep et)

theorem terrain_failed_inner (hf : InCone f) (hg : InCone g)
    (ep : 0 < ε) (et : ε < T) (h : Failed (terrainU F G T ε) (terrainD f g T ε)) :
    ∃ s t h u, NonnegativeInner f g (s,t,h) ∧ SmoothTop f g F G T ε s t h u := by
  obtain ⟨s,t,h,u,k,_,top,up,uh,o,d,m⟩ :=
    ShiftChart.failed (F := F) (G := G) hf hg (smooth_chart_valid ep et) h
  exact ⟨s,t,h,u,k,top,up,uh,o,k.inner,d,m⟩

theorem terrain_failed (hf : InCone f) (hg : InCone g)
    (ep : 0 < ε) (et : ε < T) (h : Failed (terrainU F G T ε) (terrainD f g T ε)) :
    ∃ s t h u, SmoothTop f g F G T ε s t h u := by
  obtain ⟨s,t,z,u,_,hit⟩ := terrain_failed_inner hf hg ep et h
  exact ⟨s,t,z,u,hit⟩

theorem terrain_top_failures (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (fail : ∀ ε ∈ Ioo 0 T, Failed (terrainU F G T ε) (terrainD f g T ε)) :
    TopFailures f g F G T := by
  intro δ dp
  obtain ⟨ε,ep,small⟩ := exists_between (lt_min tp dp)
  obtain ⟨et,ed⟩ := lt_min_iff.mp small
  exact ⟨ε,⟨ep,ed⟩,terrain_failed hf hg ep et (fail ε ⟨ep,et⟩)⟩

end SquarePeg.ArcReturn.PairedDepths
end
