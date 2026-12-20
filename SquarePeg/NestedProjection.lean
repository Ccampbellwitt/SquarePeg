import SquarePeg.NestedRecover
import SquarePeg.NestedProfile

/-! Disjoint acute projections in one calibrated real chart. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange

variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def project (j : Test) (a : Sectors γ) (d e : ℝ) (K : Set Plane) (x : K) : ℂ :=
  ⟨e * (base j x.val - d),reading j a x.val⟩

theorem project_cont (h : Calibrated a) (j : Test) (d e : ℝ) (m : K ⊆ live j γ) :
    Continuous (project j a d e K) :=
  continuous_complex_pair.comp
    ((continuous_const.mul (((base_cont j).comp continuous_subtype_val).sub
      continuous_const)).prodMk ((continuous_read j h).comp_continuous
        continuous_subtype_val (fun x => m x.property)))

theorem equal_base {x : K} {y : L} (ne : e ≠ 0)
    (r : (project j a d e K x).re = (project o a d e L y).re) :
    base j x.val = base o y.val :=
  sub_left_inj.mp (mul_left_cancel₀ ne r)

theorem project_inj (h : Calibrated a) (w : wing j) (ne : e ≠ 0)
    (m : K ⊆ live j γ) : Function.Injective (project j a d e K) := by
  intro x y t
  exact Subtype.ext (recover h w (m x.property) (m y.property)
    (equal_base ne (congrArg Complex.re t)) (congrArg Complex.im t))

theorem avoid (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (ne : e ≠ 0) (i : K ⊆ live Test.F γ) (v : L ⊆ live Test.E γ) (x : K) (y : L) :
    project Test.F a d e K x ≠ project Test.E a d e L y := by
  intro t
  exact (distinct h miss (i x.property) (v y.property) (congrArg Complex.im t)).2
    (equal_base ne (congrArg Complex.re t))

end SquarePeg.Nested
