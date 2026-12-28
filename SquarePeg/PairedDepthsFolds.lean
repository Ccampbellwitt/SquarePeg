import SquarePeg.PairedDepthsAction

/-! The negative sign obstruction survives multiple stationary shifts.
Also record the exact lower-gap estimate for the area counterexample. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g : ℝ → ℝ} {s₁ s₂ t x₁ x₂ : ℝ}

theorem ordered_contacts (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    (ord : s₁ < s₂)
    (a : armShift f t x₁ (t-s₁) = 0)
    (b : armShift f t x₂ (t-s₂) = 0)
    (c : axisGap f g t x₁ (t-s₁) = 0)
    (d : axisGap f g t x₂ (t-s₂) = 0)
    (south : endGap f g t x₁ (t-s₁) < 0)
    (north : 0 < endGap f g t x₂ (t-s₂)) :
    x₁ < x₂ ∧ g x₂ + (s₂-s₁) < g x₁ := by
  rw [vertical_at_zero a c] at south
  rw [vertical_at_zero b d] at north
  refine ⟨?_,by linarith⟩
  by_contra! e
  rcases e.eq_or_lt with eq|lt
  · subst x₂; linarith
  linarith [shift_order lip lt b a d c]

theorem earlier_south {S s : ℝ} {φ : ℝ → ℝ}
    (sp : 0 ≤ s) (ss : s ≤ S)
    (ct : ContinuousOn φ (Icc 0 S)) (pos : 0 < φ 0) (n : φ s = -6) :
    ∃ u ∈ Ico 0 s, φ u = -2 := by
  have i : Icc 0 s ⊆ Icc 0 S := fun _ h => ⟨h.1,h.2.trans ss⟩
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc' sp (ct.mono i)
    (show (-2:ℝ) ∈ Icc _ _ from ⟨by linarith,by linarith⟩)
  refine ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 ?_⟩,e⟩
  intro j
  subst u
  linarith

def lowerV (t : ℝ) :=
  max (24 + 45/100*(253/2-t)) (24+204/100*(t-253/2))

theorem uniform_gap {s r t x u y v w : ℝ}
    (bound : t ≤ 152) (top : u ≤ 299) (bottom : 196 ≤ y)
    (sel : v ≤ lowerV t)
    (step : s-r = u+v) (dep : x = t-(s-r)) (ht : w = v+u-y) :
    283/125 ≤ lowerV x - w := by
  have h : 24 + 45/100*(253/2-x) ≤ lowerV x := le_max_left _ _
  unfold lowerV at sel
  rcases le_max_iff.mp sel with j|j
  · have l : 24 + 45/100*(253/2-t) ≥ 24 + 45/100*(253/2-152) := by linarith
    linarith
  linarith

theorem signed_excess_example :
    (1:ℤ) + (-1) + 1 = 1 ∧ (1:ℤ)+1 = 2 ∧
    (1:ℝ) - 49/100 - 1/2 - (49/100)*(1/2) = -47/200 ∧
    (1:ℝ)/2 * (204/100) > 1 ∧ (1:ℝ)/2 + 49/100 < 1 := by norm_num

end SquarePeg.ArcReturn.PairedDepths
