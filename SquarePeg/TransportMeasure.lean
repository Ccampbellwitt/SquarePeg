import SquarePeg.TransportDirection
import SquarePeg.TransportScore

/-! The two chart formulas for the direction from an actual point to a rotated wing. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

variable {x y : I → ℝ} {w : ℂ}

def innerTurn (a : Sectors γ) (w : ℂ) (x y : I → ℝ) (t : I) :=
  a.ψ (γ (y t)) (w * γ (x t)) + y t

def outerTurn (a : Sectors γ) (d : ℝ) (w : ℂ) (x y : I → ℝ) (t : I) :=
  a.k.χ (w * γ (x t)) (γ (y t)) - a.k.χ (w * γ (x t)) (γ d) + a.k.χ (γ d) (γ (x t))

theorem measure_in (h : Calibrated a) (cx : Continuous x) (cy : Continuous y)
    (ne : ∀ t, w * γ (x t) ≠ γ (y t)) (pos : ∀ t, 0 ≤ a.ρ (w * γ (x t))) :
    Measures (fun t => w * γ (x t) - γ (y t)) (innerTurn a w x y) := by
  have c : Continuous fun t => w * γ (x t) := continuous_const.mul (h.cont.comp cx)
  refine ⟨(a.cont.comp_continuous ((h.cont.comp cy).prodMk c)
    (fun t => ⟨mem_range_self _,pos t,(ne t).symm⟩)).add cy,1,fun t => ?_⟩
  rw [innerTurn,mul_add,Circle.exp_add,a.lift _ (mem_range_self _) _ (pos t) (ne t).symm,
    h.param,div_mul_cancel,div_one]

theorem measure_out (h : Calibrated a) (cx : Continuous x) (cy : Continuous y)
    (ne : ∀ t, w * γ (x t) ≠ γ (y t)) (neg : ∀ t, a.ρ (w * γ (x t)) ≤ 0)
    (o : γ d = 0) (p : ∀ t, γ (x t) ≠ 0) (hw : w ≠ 0) :
    Measures (fun t => w * γ (x t) - γ (y t)) (outerTurn a d w x y) := by
  have c : Continuous fun t => w * γ (x t) := continuous_const.mul (h.cont.comp cx)
  have j (t) := a.outside _ (neg t)
  have l (t) : w * γ (x t) ≠ γ d := o.symm ▸ mul_ne_zero hw (p t)
  have k (t) : γ d ≠ γ (x t) := o.symm ▸ (p t).symm
  have e := a.on_curve (mem_range_self d)
  refine ⟨((a.k.cont.comp_continuous (c.prodMk (h.cont.comp cy))
    (fun t => ⟨j t,mem_range_self _,ne t⟩)).sub
    (a.k.cont.comp_continuous (c.prodMk continuous_const)
      (fun t => ⟨j t,mem_range_self d,l t⟩))).add
    (a.k.cont.comp_continuous (continuous_const.prodMk (h.cont.comp cx))
      (fun t => ⟨e,mem_range_self _,k t⟩)),bearing w * a.k.α (γ d),fun t => ?_⟩
  have eq := outside_exp (a := a) (W := fun t => w * γ (x t)) (z := y t) (d := d)
    (x := t) (neg_nonneg.mpr (neg t)) (l t) (ne t)
  unfold outside at eq
  rw [outerTurn,mul_add,Circle.exp_add,eq,a.chart e (mem_range_self _) (k t),
    o,sub_zero,sub_zero,bearing_mul hw (p t),← div_div,mul_div_assoc',div_mul_cancel,div_div]


end SquarePeg.Transport
