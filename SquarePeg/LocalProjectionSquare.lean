import SquarePeg.ArcProjections
import SquarePeg.ShortRectangles

/-!
# A square on every Jordan curve with locally monotone projections

Projections can be weakly monotone and may change direction
from chart to chart. No differentiability or rectifiability
is assumed.
-/

noncomputable section
namespace SquarePeg.LocalProjectionSquare
open Set Real Exchange ChartBundle PolygonChart JordanChart
  InvariantFour ArcProjections ShortRectangles

variable {γ : ℝ → ℂ}

/-- A local projection fills the long sides of any sufficiently
short ordered rectangle found under square exclusion. -/
theorem from_chart (D : ChartData γ) (h : LocalProjection γ) :
    HasCenteredSquare (range γ) := by
  by_contra hn
  obtain ⟨η,hη,cover⟩ := short_arc D.periodic h
  obtain ⟨a,b,d,c,⟨u,v,w,z,hm,hl⟩,hs⟩ := short D hn hη
  obtain ⟨p,hp,hmono⟩ := cover a c hs
  obtain ⟨hlen,hperp⟩ := long_geometry hm hl
  exact hn (FlatRectangle.square D.cont u v w
    (D.inj a b u (by linarith)) (D.inj b d v (by linarith)) hm hlen hperp hp hmono)

/-- Either orientation of the original Jordan parametrization suffices. -/
theorem square (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h : LocalProjection γ) : HasCenteredSquare (range γ) := by
  rcases oriented_chart hc hp hi with hD|hD
  · obtain ⟨D⟩ := hD
    exact from_chart D h
  · obtain ⟨D⟩ := hD
    rw [← range_reverse γ]
    exact from_chart D (reversed h)

/-- Direct version for circle embeddings. -/
theorem square_circle {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (h : LocalProjection (fun t => Γ (Circle.exp (2 * π * t)))) :
    HasCenteredSquare (range Γ) := by
  let g : ℝ → ℂ := fun t => Γ (Circle.exp (2 * π * t))
  obtain ⟨D⟩ := chartData_unitCircle
  have cg : Continuous g :=
    hc.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have pg : Function.Periodic g 1 := by
    intro t
    simp [g,mul_add,Circle.exp_add,Circle.exp_two_pi]
  have ig : ∀ u v : ℝ, u < v → v < u + 1 → g u ≠ g v := by
    intro u v hu hv e
    exact D.inj u v hu hv (congrArg (fun z : Circle => (z : ℂ)) (hi e))
  obtain ⟨o,v,nz,⟨a,ha⟩,⟨b,hb⟩,⟨c,hd⟩,⟨d,he⟩⟩ := square cg pg ig h
  exact ⟨o,v,nz,⟨_,ha⟩,⟨_,hb⟩,⟨_,hd⟩,_,he⟩

end SquarePeg.LocalProjectionSquare
end
