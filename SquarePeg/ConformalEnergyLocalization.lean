import SquarePeg.ConformalSignedArea

/-! Finite-scale supporting lemmas for conformal energy localization.
The conformal change of variables, submean inequality, integration and
spectral selection steps are not formalized here. -/

open scoped BigOperators

namespace SquarePeg

/-- The determinant is bounded by half the sum of the squared norms. -/
theorem chord_det_energy_bound (x y u v : ℝ) :
    |x*v-y*u| ≤ (x^2+y^2+u^2+v^2)/2 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (x+v), sq_nonneg (y-u)]
  · nlinarith only [sq_nonneg (x-v), sq_nonneg (y+u)]

/-- Summable local errors inherit a finite collar energy budget.
The bounded-overlap estimate supplying the last hypothesis is analytic. -/
theorem finite_chord_error_budget {ι : Type*} (s : Finset ι)
    (err E : ι → ℝ) (C total : ℝ)
    (hC : 0 ≤ C) (he : ∀ i ∈ s, |err i| ≤ C * E i)
    (ht : (∑ i ∈ s, E i) ≤ total) :
    (∑ i ∈ s, |err i|) ≤ C * total := by
  calc
    (∑ i ∈ s, |err i|) ≤ ∑ i ∈ s, C * E i :=
      Finset.sum_le_sum he
    _ = C * (∑ i ∈ s, E i) := by rw [Finset.mul_sum]
    _ ≤ C * total := mul_le_mul_of_nonneg_left ht hC

/-- Scalar Young inequality for the weighted factors. -/
theorem area_young (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith only [sq_nonneg (a-b)]

/-- A retained action with small residual error forces at least one
of the four radial endpoint terms to be large. This is conditional
on a decomposition of the action, not a square-selection theorem. -/
theorem four_endpoint_action_localization (a b d e R c : ℝ)
    (hc : c ≤ |a+b+d+e+R|) (hR : |R| ≤ c/2) :
    c/8 ≤ |a| ∨ c/8 ≤ |b| ∨ c/8 ≤ |d| ∨ c/8 ≤ |e| := by
  by_cases ha : c/8 ≤ |a|
  · exact Or.inl ha
  by_cases hb : c/8 ≤ |b|
  · exact Or.inr (Or.inl hb)
  by_cases hd : c/8 ≤ |d|
  · exact Or.inr (Or.inr (Or.inl hd))
  by_cases he : c/8 ≤ |e|
  · exact Or.inr (Or.inr (Or.inr he))
  have h1 := abs_add a b
  have h2 := abs_add (a+b) d
  have h3 := abs_add (a+b+d) e
  have h4 := abs_add (a+b+d+e) R
  exfalso
  linarith only [hc, hR, h1, h2, h3, h4,
    lt_of_not_ge ha, lt_of_not_ge hb, lt_of_not_ge hd, lt_of_not_ge he]

/-- A small bad-set measure bound cannot by itself rule out a selected
point in that set: even a singleton can be hit by every selection. -/
theorem singleton_selection_concentration {α : Type*} (p : α) :
    ∃ f : ℕ → α, ∀ n, f n ∈ ({p} : Set α) := by
  refine ⟨fun _ => p, ?_⟩
  intro n
  simp

end SquarePeg
