import SquarePeg.NestedFamilies

/-! A signed acute projection uniquely recovers the original child in its own strip. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

variable {j o : Test} {K L : Set Plane} {p q : Plane}

def wing (j : Test) := j = Test.F ∨ j = Test.E

def factor (j : Test) : ℂ := 1 - j.sign * Complex.I

theorem factor_ne (j : Test) : factor j ≠ 0 := by
  intro e
  simpa [factor,Complex.mul_re] using congrArg Complex.re e

theorem formula (h : Calibrated a) (w : wing j) (p : Plane) :
    prediction j γ p = γ (base j p) + factor j * (γ (leg j p) - γ (base j p)) := by
  rw [base_actual j h,leg_actual (γ := γ) j p]
  rcases w with rfl|rfl <;>
    norm_num [prediction,Test.atPair,Test.Z,Test.X,Test.Y,factor,Test.sign] <;> ring

theorem period_inj (h : Calibrated a) {x y : ℝ}
    (u : x ∈ Ioo d (d+1)) (v : y ∈ Ioo d (d+1)) (z : γ x = γ y) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  · exact (h.ne (sub_pos.mpr l) (by linarith [u.1,v.2]) z).elim
  · exact l
  exact (h.ne (sub_pos.mpr l) (by linarith [v.1,u.2]) z.symm).elim

theorem recover (h : Calibrated a) (w : wing j) (b : p ∈ live j γ) (c : q ∈ live j γ)
    (r : base j p = base j q) (s : reading j a p = reading j a q) : p = q := by
  have l := (read _ h b).2.1.trans ((congrArg γ s).trans (read _ h c).2.1.symm)
  rw [formula h w,formula h w,r] at l
  have g := sub_left_inj.mp (mul_left_cancel₀ (factor_ne j) (add_left_cancel l))
  have k := leg_mem j b.1
  rw [r] at k
  have f := period_inj h k (leg_mem j c.1) g
  by_cases a : j.sign = 1 <;>
    simp only [base,leg,a,if_true,if_false,sub_left_inj] at r f <;> exact Prod.ext (by assumption) (by assumption)

end SquarePeg.Nested
