import SquarePeg.RankThree
import SquarePeg.VertexStrip
import SquarePeg.ThreeSupports

/-! Two supporting right angles and one strip bound on the opposite arc.
The common vertex of the enclosing cone is the origin. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange
open scoped Classical

/-- The score product is negative exactly when b and c lie on different
open arcs between a and u, i.e. u lies on the b-to-c arc avoiding a. -/
def OppositeArc (a b c u : Circle) : Prop :=
  score b (a,u) * score c (a,u) < 0

/-- For an obtuse triangle with apex at zero and base at height -h,
take L to be the larger horizontal distance to the base endpoints.
The two base vertices have supporting right angles. The opposite arc
may fold arbitrarily within the strip. -/
theorem square_of_opposite_strip {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    {a b c : Circle} {h L : ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : CornerAt γ b) (hc : CornerAt γ c)
    (origin : γ a = 0) (hp : 0 < h) (lp : 0 < L)
    (strip : ∀ v : Circle, -h ≤ (γ v).im ∧ h * |(γ v).re| ≤ L * (-(γ v).im))
    (far : ∀ u : Circle, OppositeArc a b c u → h * L ≤ (-(γ u).im) * (h + L)) :
    HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨K,_,_,_,_,data,ranks⟩ := balanced_ranks d cg inj miss (wind miss) {a,b,c}
  obtain ⟨p,mem,rank,z,hz,hit⟩ := ranks 2 le_rfl (by simp [ab,ac,bc])
  have ins := (data p mem).1
  obtain ⟨_,supb⟩ := hb
  obtain ⟨_,supc⟩ := hc
  have nb := (RightAngleSupport.of_curve d supb).exclude d ins
  have nc := (RightAngleSupport.of_curve d supc).exclude d ins
  have sep := rank_three ins.1 bc nb nc rank
  have za : z = a := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rfl
    · exact (not_or.mpr nb hit).elim
    · exact (not_or.mpr nc hit).elim
  subst z
  have bound := vertex_strip d origin hp lp strip ins hit
  rcases hit with e | e
  · have opp : OppositeArc a b c p.2 := by
      rw [← e]
      exact sep
    rw [e,origin,Complex.zero_im,neg_zero,zero_sub] at bound
    exact not_le.mpr bound (far _ opp)
  · have opp : OppositeArc a b c p.1 := by
      unfold OppositeArc
      rw [← e,score_swap b p,score_swap c p,neg_mul_neg]
      exact sep
    rw [e,origin,Complex.zero_im,sub_zero] at bound
    exact not_le.mpr bound (far _ opp)

end SquarePeg.Quadrant
