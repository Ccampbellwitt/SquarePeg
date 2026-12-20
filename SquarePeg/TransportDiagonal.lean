import SquarePeg.TransportBase

/-! A common second endpoint would give the exact square, in either chart. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ}

open Exchange

theorem partner {X T D : ℂ}
    (n : X + Complex.I*(X-D) = T + Complex.I*(D-T)) :
    D + Complex.I*(X-D) = T := by
  apply mul_left_cancel₀ (show (1:ℂ) - Complex.I ≠ 0 by
    intro h
    simpa using congrArg Complex.re h)
  linear_combination n - (X-D)*Complex.I_mul_I

theorem full (h : Calibrated a) {p q : Plane}
    (x : p ∈ live Test.F γ) (y : q ∈ live Test.E γ)
    (r : reading Test.F a p = reading Test.E a q)
    (b : γ (base Test.F p) = γ (base Test.E q)) : HasCenteredSquare (range γ) := by
  have e := (read _ h x).2.1.trans ((congrArg γ r).trans (read _ h y).2.1.symm)
  rw [base_actual _ h,base_actual _ h] at b
  change γ p.1 = γ q.2 at b
  change γ p.2 + Complex.I * (γ p.2 - γ p.1) =
    γ q.1 + Complex.I * (γ q.2 - γ q.1) at e
  rw [← b] at e
  exact Test.F.square (mem_range_self _) (mem_range_self _) (h.ne x.1.1 x.1.2)
    x.2 ⟨q.1,(partner e).symm⟩

theorem distinct (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    {p q : Plane} (x : p ∈ live Test.F γ) (y : q ∈ live Test.E γ)
    (r : reading Test.F a p = reading Test.E a q) :
    γ (base Test.F p) ≠ γ (base Test.E q) ∧ base Test.F p ≠ base Test.E q := by
  have v := fun b => miss (full h x y r b)
  exact ⟨v,fun b => v (congrArg γ b)⟩

end SquarePeg.Transport
