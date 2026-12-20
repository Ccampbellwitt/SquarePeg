import SquarePeg.JumpMark
import SquarePeg.MirrorVector

/-!
# Relative winding of a prediction path at an actual mark

The correction uses the two endpoint readings of the interior chart.
There is no need for the path to avoid a segment joining the marks.
-/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} (a : Sectors γ) (W : I → ℂ) (d z : ℝ)

def score (y : ℝ) : ℝ :=
  around W (γ y) / (2*π) + a.ψ (γ y) (W 0) - a.ψ (γ y) (W 1)

def inside (x : I) := a.ψ (γ z) (W x) - a.ψ (γ d) (W x) + (z-d)
def outside (x : I) := a.k.χ (W x) (γ z) - a.k.χ (W x) (γ d)
def residual (x : I) := -a.ρ (W x)

variable {a W d z}

theorem inside_exp (h : Calibrated a) {x : I} (m : residual a W x ≤ 0)
    (p : W x ≠ γ d) (q : W x ≠ γ z) :
    Circle.exp (2*π*inside a W d z x) = bearing (W x-γ z) / bearing (W x-γ d) := by
  have e : 0 ≤ a.ρ (W x) := neg_nonpos.mp m
  rw [inside,mul_add,mul_sub,mul_sub,Circle.exp_add,Circle.exp_sub,Circle.exp_sub,
    a.lift _ (mem_range_self z) _ e q.symm,a.lift _ (mem_range_self d) _ e p.symm,
    h.param,h.param,div_div_div_comm,div_mul_cancel]

theorem outside_exp {x : I} (m : 0 ≤ residual a W x)
    (p : W x ≠ γ d) (q : W x ≠ γ z) :
    Circle.exp (2*π*outside a W d z x) = bearing (W x-γ z) / bearing (W x-γ d) := by
  have e := a.outside _ (neg_nonneg.mp m)
  rw [outside,mul_sub,Circle.exp_sub,a.chart e (mem_range_self z) q,
    a.chart e (mem_range_self d) p,div_div_div_cancel_right,
    ← neg_sub (W x) (γ z),← neg_sub (W x) (γ d)]
  apply Circle.ext
  simp only [Circle.coe_div,Sectors.flip (sub_ne_zero.mpr q),
    Sectors.flip (sub_ne_zero.mpr p),neg_div_neg_eq]

theorem readings (c : Continuous W) (p : ∀ x, W x ≠ γ d) (q : ∀ x, W x ≠ γ z) :
    ContinuousOn (inside a W d z) {x | residual a W x ≤ 0} ∧
    ContinuousOn (outside a W d z) {x | 0 ≤ residual a W x} := by
  constructor
  · exact ((a.cont.comp (continuous_const.prodMk c).continuousOn
      (fun x m => ⟨mem_range_self z,neg_nonpos.mp m,(q x).symm⟩)).sub
      (a.cont.comp (continuous_const.prodMk c).continuousOn
        (fun x m => ⟨mem_range_self d,neg_nonpos.mp m,(p x).symm⟩))).add continuousOn_const
  exact (a.k.cont.comp (c.prodMk continuous_const).continuousOn
    (fun x m => ⟨a.outside _ (neg_nonneg.mp m),mem_range_self z,q x⟩)).sub
    (a.k.cont.comp (c.prodMk continuous_const).continuousOn
      (fun x m => ⟨a.outside _ (neg_nonneg.mp m),mem_range_self d,p x⟩))

end SquarePeg.Transport
