import SquarePeg.SupportCut

/-! ## Local angle increments on a grid -/
noncomputable section
namespace SquarePeg.Grid
open Real SquarePeg.AlignedIncidence

def delta (a b : ℂ) := Complex.arg ((bearing b / bearing a : Circle) : ℂ)

private theorem delta_of_exp {a b : ℂ} {x y : ℝ}
    (ha : Circle.exp x = bearing a) (hb : Circle.exp y = bearing b)
    (h : |y - x| < π) : delta a b = y - x := by
  rw [delta, ← ha, ← hb, ← Circle.exp_sub]
  exact Circle.arg_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le

theorem delta_lift {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → ℂ} {l : X → ℝ} (hl : Continuous l)
    (he : ∀ t, Circle.exp (l t) = bearing (f t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : X, dist a b < ε → delta (f a) (f b) = l b - l a := by
  obtain ⟨ε,hε,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hl) π Real.pi_pos
  refine ⟨ε,hε,fun a b hab => delta_of_exp (he a) (he b) ?_⟩
  rw [← Real.dist_eq]
  exact H (by rwa [dist_comm] : dist b a < ε)

theorem delta_curl {z : ℂ} (hz : z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b c d : ℂ, dist a z < ε → dist b z < ε →
      dist c z < ε → dist d z < ε →
      (delta b d - delta a c) - (delta c d - delta a b) = 0 := by
  have cb : ContinuousOn bearing {x : ℂ | x ≠ 0} :=
    continuousOn_iff_continuous_restrict.mpr
      (continuous_bearing continuous_subtype_val (fun x => x.property))
  have ca := cb.continuousAt (isOpen_ne.mem_nhds hz)
  have cv : Continuous (fun u : Circle => (u : ℂ)) := continuous_subtype_val
  have h : ContinuousAt (delta z) z := by
    have hs : ((bearing z / bearing z : Circle) : ℂ) ∈ Complex.slitPlane := by
      simp
    exact (Complex.continuousAt_arg hs).comp (x := z) (f := fun x => ((bearing x / bearing z : Circle) : ℂ)) (cv.continuousAt.comp
      (ca.div' continuousAt_const))
  obtain ⟨ε,hε,H⟩ := Metric.continuousAt_iff.mp h (π / 2) (by positivity)
  have small (x : ℂ) (hx : dist x z < ε) : |delta z x| < π / 2 := by
    simpa [Real.dist_eq, delta] using H hx
  have lift (x : ℂ) : Circle.exp (delta z x + Complex.arg z) = bearing x := by
    rw [Circle.exp_add, delta, Circle.exp_arg]
    exact div_mul_cancel _ _
  have edge (x y : ℂ) (hx : dist x z < ε) (hy : dist y z < ε) :
      delta x y = (delta z y + Complex.arg z) - (delta z x + Complex.arg z) := by
    apply delta_of_exp (lift x) (lift y)
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp (small x hx), abs_lt.mp (small y hy)]
  refine ⟨ε,hε,fun a b c d ha hb hc hd => ?_⟩
  rw [edge b d hb hd, edge a c ha hc, edge c d hc hd, edge a b ha hb]
  ring

end SquarePeg.Grid
