import SquarePeg.PairedDepthsBoxFailure
import SquarePeg.PairedDepthsTerrainAction
import SquarePeg.PairedDepthsSelection

/-!
# Smooth failures and common-depth exits from the outer angular hypothesis

The inner angular hypothesis and the failed-cut hypothesis are now
conclusions. The nonvanishing outer lift across the southwest direction
is still an input on the given chart. There is no assertion here about
localizing an arbitrary Jordan curve to such a chart.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

variable {f g F G : ℝ → ℝ} {L T ε : ℝ}

theorem forced_failure (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (tl : 12*T ≤ L) :
    Failed (terrainU F G T ε) (terrainD f g T ε) := by
  have reg := terrain_regular w hf hg cf cg e j ep et (by linarith)
  obtain ⟨m,sel⟩ := selected_of_outer w hf hg cf cg (ep.trans et) tl reg
    (terrain_point_cont T ε) (terrain_tangent hf hg ep et)
  exact reg.failure sel (terrain_rail hf hg cf cg e j ep et)

/-- Every sufficiently small smoothing admits a failed shortening with
the two arms evaluated at the same inner placement. -/
theorem forced_smooth_top (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (tl : 12*T ≤ L) :
    ∃ s t h u, NonnegativeInner f g (s,t,h) ∧ SmoothTop f g F G T ε s t h u :=
  terrain_failed_inner hf hg ep et (forced_failure w hf hg cf cg e j ep et tl)

theorem forced_top_failures (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) : TopFailures f g F G T :=
  terrain_top_failures hf hg tp (fun _ h => forced_failure w hf hg cf cg e j h.1 h.2 tl)

theorem forced_shared_exits (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tl : 12*T ≤ L) : SharedExits f g F G T := by
  intro y hy
  have sz : 12*y ≤ L := by linarith [hy.2]
  exact exit_of_top_failures w hf hg cf cg e j ⟨hy.1,by linarith [hy.1]⟩
    (forced_top_failures w hf hg cf cg e j hy.1 sz)

theorem forced_paired_cuts (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tl : 12*T ≤ L) : PairedCuts f g F G T :=
  (forced_shared_exits w hf hg cf cg e j tl).cuts

theorem forced_three (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ y ∈ Ioo 0 T, ∃ p q r : DepthTriple,
      CommonLevel f g y p ∧ CommonLevel f g y q ∧ CommonLevel f g y r ∧
      p ≠ q ∧ ExitOn f g F G p ∧ ExitOn f g F G q ∧
      0 < outerGap f g p ∧ 0 < outerGap f g q ∧ outerGap f g r < 0 :=
  three_from_outer w hf hg cf cg e j tp (by linarith)
    (fun y hy => forced_top_failures w hf hg cf cg e j hy.1 (by linarith [hy.2]))

end SquarePeg.ArcReturn.PairedDepths
end
