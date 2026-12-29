import SquarePeg.RayTriangle

/-! Algebra for separating the two cyclic orders before selecting the
sign of the missing corner. The degree computation is on paper. -/

noncomputable section
namespace SquarePeg.LegOrder

def third (X Y : ℂ) := Y - Complex.I * (X-Y)
def probe (X Y Z : ℂ) := (Z - third X Y) / (X-Y)

theorem ends {X Y : ℂ} (ne : X ≠ Y) :
    probe X Y X = 1 + Complex.I ∧ probe X Y Y = Complex.I := by
  unfold probe third
  constructor <;> rw [div_eq_iff (sub_ne_zero.mpr ne)] <;> ring

theorem root {X Y Z : ℂ} (ne : X ≠ Y) :
    probe X Y Z = 0 ↔ X = Y + Complex.I * (Z-Y) := by
  rw [probe,div_eq_zero_iff]
  simp only [sub_ne_zero.mpr ne,or_false,sub_eq_zero]
  constructor
  · intro e
    rw [e,third,sub_right_comm,sub_self,zero_sub,mul_neg,← mul_assoc,
      Complex.I_mul_I]
    ring
  intro e
  rw [e,third,add_sub_cancel_left,← mul_assoc,Complex.I_mul_I]
  ring

/-- Signed integer degrees on each cylinder cancel when the sign
is forgotten. If the total inside degree is odd then some one
order has odd degree for each sign. -/
theorem both_signs {i o j p : ℤ}
    (first : i + o = 0) (second : j + p = 0) (winding : (i+j)%2 = 1) :
    (i%2 = 1 ∧ o%2 = 1) ∨ (j%2 = 1 ∧ p%2 = 1) := by omega

theorem one_end {α : Type*} {A B S : Set α}
    (hits : ∀ a ∈ A, ∀ b ∈ B, a ∈ S ∨ b ∈ S) : A ⊆ S ∨ B ⊆ S := by
  by_cases h : A ⊆ S
  · exact .inl h
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp h
  exact .inr (fun y hy => (hits x hx y hy).resolve_left nx)

end SquarePeg.LegOrder
