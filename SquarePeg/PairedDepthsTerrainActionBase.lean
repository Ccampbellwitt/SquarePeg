import SquarePeg.PairedDepthsChartBase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The smooth outer cut in cube coordinates -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

def terrainT (T ε : ℝ) (x : Vec) := T*x 0 - smoothOffset (terrainShift T x) ε
def terrainS (T ε : ℝ) (x : Vec) := terrainT T ε x - terrainShift T x
def terrainPoint (T ε : ℝ) (x : Vec) : DepthTriple :=
  (terrainS T ε x,terrainT T ε x,terrainH T x)

def terrainU (F G : ℝ → ℝ) (T ε : ℝ) (x : Vec) :=
  jointMass F G (terrainS T ε x) (terrainT T ε x) (terrainH T x) +
    (terrainShift T x ^ 2 - terrainH T x ^ 2)/2

def terrainD (f g : ℝ → ℝ) (T ε : ℝ) (x : Vec) : Vec :=
  let s := terrainS T ε x
  let t := terrainT T ε x
  let h := terrainH T x
  fun i => if i = 0 then T * (leftChange f s t h + rightChange g s t h)
    else if i = 1 then 2*T*(f (s-h)+g (t-h)-h)
    else 12*T*tangentGap f g s t h (smoothWeight (terrainShift T x) ε)

theorem terrain_point_cont (T ε : ℝ) : Continuous (terrainPoint T ε) := by
  unfold terrainPoint terrainS terrainT terrainH terrainShift smoothOffset
  fun_prop

variable {f g F G : ℝ → ℝ} {T ε s t h y : ℝ} {x : Vec}

theorem terrain_diff (T ε : ℝ) (x : Vec) :
    terrainT T ε x - terrainS T ε x = terrainShift T x := by
  unfold terrainS
  ring

theorem terrain_top (T ε : ℝ) (x : Vec) :
    terrainT T ε x = T*x 0 - smoothOffset (terrainT T ε x - terrainS T ε x) ε := by
  rw [terrain_diff]
  rfl

theorem terrain_between (ep : 0 < ε) (top : t = y - smoothOffset (t-s) ε) :
    min s t ≤ y ∧ y ≤ max s t := by
  refine ⟨?_,(smooth_cut ep top).1⟩
  have a : ε ≤ Real.sqrt ((t-s)^2 + ε^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (t-s)]
  unfold smoothOffset at top
  linarith only [top,a,min_le_left s t,min_le_right s t]

theorem terrain_bounds (ep : 0 < ε) (et : ε < T) (hx : x ∈ domain) :
    max (terrainS T ε x) (terrainT T ε x) ≤ T+ε/2 ∧
    0 ≤ terrainH T x ∧ terrainH T x ≤ 2*T := by
  have tp := ep.trans et
  unfold terrainH
  refine ⟨?_,mul_nonneg (by positivity) (hx 1).1,?_⟩
  · have h := mul_le_of_le_one_right tp.le (hx 0).2
    linarith only [h,(smooth_cut ep (terrain_top T ε x)).2]
  · exact mul_le_of_le_one_right (by positivity) (hx 1).2

/-- The smooth approximation to the maximum is one of the admissible cuts. -/
def smoothChart (ε : ℝ) : ShiftChart where
  u z := -smoothOffset z ε
  weight z := smoothWeight z ε

theorem smooth_chart_u (ε : ℝ) : Continuous (smoothChart ε).u := by
  change Continuous (fun z => -smoothOffset z ε)
  unfold smoothOffset
  fun_prop

theorem smooth_chart_weight (ep : 0 < ε) : Continuous (smoothChart ε).weight := by
  change Continuous (fun z => smoothWeight z ε)
  unfold smoothWeight
  fun_prop (disch := intro d; positivity)

private theorem offset_deriv (ep : 0 < ε) (d : ℝ) :
    HasDerivAt (fun z => smoothOffset z ε) (-smoothWeight d ε) d := by
  have h := (((hasDerivAt_id' d).pow 2).add_const (ε^2)).sqrt
    (show d^2 + ε^2 ≠ 0 by positivity)
  have p := (((h.sub (hasDerivAt_id' d)).sub_const ε).div_const 2)
  convert p using 1
  unfold smoothWeight
  have nz := (smooth_radius d ep).1.ne'
  norm_num
  field_simp
  ring

theorem smooth_chart_deriv (ep : 0 < ε) (z : ℝ) :
    HasDerivAt (smoothChart ε).u ((smoothChart ε).weight z) z := by
  simpa only [neg_neg] using (offset_deriv ep z).neg

theorem smooth_chart_valid (ep : 0 < ε) (et : ε < T) : (smoothChart ε).Valid T := by
  refine ⟨ep.trans et,?_,smooth_chart_deriv ep,smooth_chart_weight ep,
    fun z => (weight_control z ep).1,?_⟩
  · simp [smoothChart,smoothOffset,Real.sqrt_sq ep.le]
  intro z
  have h := (smooth_radius z ep).2.1
  simp only [smoothChart,smoothOffset]
  constructor <;> linarith only [ep,et,h,le_abs_self z,neg_le_abs z]

theorem terrain_inner (tp : 0 < T) (tz : Tangent (terrainD f g T ε) x) :
    f (terrainS T ε x-terrainH T x)+g (terrainT T ε x-terrainH T x) = terrainH T x ∧
    tangentGap f g (terrainS T ε x) (terrainT T ε x) (terrainH T x)
      (smoothWeight (terrainShift T x) ε) = 0 :=
  ShiftChart.inner (P := smoothChart ε) (x := x) tp tz

theorem terrain_outer (tp : 0 < T) (tz : Tangent (terrainD f g T ε) x)
    (pos : 0 < terrainD f g T ε x 0) :
    terrainH T x < f (terrainS T ε x) + g (terrainT T ε x) :=
  ShiftChart.outer (P := smoothChart ε) (x := x) tp tz pos

theorem terrain_tangent (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε < T)
    (hx : x ∈ domain) (tz : Tangent (terrainD f g T ε) x)
    (pos : 0 < terrainD f g T ε x 0) :
    0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧
    NonnegativeInner f g (terrainPoint T ε x) ∧ T*x 0 ≤ cutoff (terrainPoint T ε x) ∧
    cutoff (terrainPoint T ε x) ≤ 2*(T*x 0) :=
  ShiftChart.tangent hf hg (smooth_chart_valid ep et) hx tz pos

end SquarePeg.ArcReturn.PairedDepths
end
