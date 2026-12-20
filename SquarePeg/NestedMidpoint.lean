import SquarePeg.NestedSigned

/-! Opposite orientation fixes the actual midpoint as soon as the two readings agree. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def Opposing (j o : Test) :=
  (j = Test.F ∧ o = Test.E) ∨ (j = Test.E ∧ o = Test.F)

theorem Opposing.product (g : Opposing j o) :
    wing j ∧ wing o ∧ factor o * factor j = 2 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨.inl rfl,.inr rfl,?_⟩
    norm_num [factor,Test.sign]
    linear_combination -Complex.I_mul_I
  refine ⟨.inr rfl,.inl rfl,?_⟩
  norm_num [factor,Test.sign]
  linear_combination -Complex.I_mul_I

theorem middle (h : Calibrated a) (g : Opposing j o)
    (i : p ∈ live j γ) (t : q ∈ live o γ)
    (b : base j p = base o q) (x : reading j a p = leg o q) :
    2 * γ (leg j p) = γ (base j p) + γ (reading o a q) := by
  obtain ⟨u,v,f⟩ := g.product
  rw [← (read _ h t).2.1,formula h v,← b,← x,← (read _ h i).2.1,formula h u]
  linear_combination -(γ (leg j p) - γ (base j p)) * f

end SquarePeg.Nested
