import SquarePeg.PairedDepthsFolds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A differentiable value at a continuous minimizing selection.
We do not assume that the selection itself has a derivative. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Filter Topology

variable {F G f g : ℝ → ℝ}

theorem envelope_derivative (U V : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ)
    (der : ∀ z d, HasDerivAt (fun t => U t d) (V z d) z)
    (cv : ContinuousAt (fun p : ℝ × ℝ => V p.1 p.2) (x,m x))
    (cm : ContinuousAt m x) (opt : ∀ z d, U z (m z) ≤ U z d) :
    HasDerivAt (fun z => U z (m z)) (V x (m x)) x := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,rp,near⟩ := Metric.continuousAt_iff.mp cv ε he
  have me : ∀ᶠ y in 𝓝[≠] x, dist (m y) (m x) < r :=
    (Metric.tendsto_nhds.mp cm r rp).filter_mono nhdsWithin_le_nhds
  have ye : ∀ᶠ y in 𝓝[≠] x, dist y x < r :=
    (Metric.eventually_nhds_iff.mpr ⟨r,rp,fun _ h => h⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [me,ye,self_mem_nhdsWithin] with y my yy ne
  change y ≠ x at ne
  rw [slope_def_field,Real.dist_eq,abs_lt]
  have slopeBound (a b d : ℝ) (ab : a < b) (da : dist a x < r) (db : dist b x < r)
      (dd : dist d (m x) < r) :
      -ε < (U b d - U a d)/(b-a) - V x (m x) ∧
      (U b d - U a d)/(b-a) - V x (m x) < ε := by
    have ct : Continuous (fun t => U t d) :=
      continuous_iff_continuousAt.mpr fun t => (der t d).continuousAt
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope (fun t => U t d) (fun t => V t d)
      ab ct.continuousOn (fun t _ => der t d)
    have dz : dist z x < r := by
      rw [Real.dist_eq,abs_lt] at da db ⊢
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have p := near (x := (z,d)) (by rw [Prod.dist_eq]; exact max_lt dz dd)
    change dist (V z d) (V x (m x)) < ε at p
    rwa [Real.dist_eq,abs_lt,eq] at p
  have xx : dist x x < r := by simpa
  have mx : dist (m x) (m x) < r := by simpa
  rcases lt_or_gt_of_ne ne with yx|xy
  · rw [show (U y (m y)-U x (m x))/(y-x) = (U x (m x)-U y (m y))/(x-y)
          by rw [← neg_div_neg_eq,neg_sub,neg_sub]]
    exact ⟨(slopeBound y x (m x) yx yy xx mx).1.trans_le
        (by gcongr <;> first | exact opt y (m x) | linarith),
      lt_of_le_of_lt (by gcongr <;> first | exact opt x (m y) | linarith)
        (slopeBound y x (m y) yx yy xx my).2⟩
  exact ⟨(slopeBound x y (m y) xy xx yy my).1.trans_le
      (by gcongr <;> first | exact opt x (m y) | linarith),
    lt_of_le_of_lt (by gcongr <;> first | exact opt y (m x) | linarith)
      (slopeBound x y (m x) xy xx yy mx).2⟩

def potential (F G : ℝ → ℝ) (t x D : ℝ) :=
  G t - G x + (F (t-D)-F (x-D)) - ((t-x)^2-D^2)/2

theorem potential_t (dF : ∀ z, HasDerivAt F (f z) z) (dG : ∀ z, HasDerivAt G (g z) z)
    (t x D : ℝ) :
    HasDerivAt (fun z => potential F G z x D) (axisGap f g t x D) t := by
  have idd := hasDerivAt_id' t
  have m := ((dG t).sub_const (G x)).add
    (((dF (t-D)).comp t (idd.sub_const D)).sub_const (F (x-D)))
  convert m.sub ((((idd.sub_const x).pow 2).sub_const (D^2)).div_const 2) using 1
  unfold axisGap
  norm_num

theorem potential_x (dF : ∀ z, HasDerivAt F (f z) z) (dG : ∀ z, HasDerivAt G (g z) z)
    (t x D : ℝ) :
    HasDerivAt (fun z => potential F G t z D) (endGap f g t x D) x := by
  have idd := hasDerivAt_id' x
  have m := ((dG x).const_sub (G t)).add
    (((dF (x-D)).comp x (idd.sub_const D)).const_sub (F (t-D)))
  convert m.sub ((((idd.const_sub t).pow 2).sub_const (D^2)).div_const 2) using 1
  unfold endGap
  norm_num
  ring

theorem potential_D (dF : ∀ z, HasDerivAt F (f z) z) (G : ℝ → ℝ)
    (t x D : ℝ) :
    HasDerivAt (potential F G t x) (armShift f t x D) D := by
  have idd := hasDerivAt_id' D
  have m := (hasDerivAt_const D (G t-G x)).add
    (((dF (t-D)).comp D (idd.const_sub t)).sub ((dF (x-D)).comp D (idd.const_sub x)))
  convert m.sub (((idd.pow 2).const_sub ((t-x)^2)).div_const 2) using 1
  unfold armShift
  norm_num
  ring

end SquarePeg.ArcReturn.PairedDepths
