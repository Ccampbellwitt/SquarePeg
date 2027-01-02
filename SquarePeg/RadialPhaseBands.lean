import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting the two signs in a radial comparison

For a connected set of allowed angular differences h, a strict upper
bound on sin h selects one translate of an interval of length slightly
more than π. Each witness retains its own error. Two opposite sign
tests on separate connected sets give simultaneous upper and lower
integer bounds, which cannot leave a positive gap between them.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

private theorem sine_linear {x ε : ℝ} (hx : x ≤ π/2)
    (hε : 0 ≤ ε) (h : sin x ≤ ε) : x ≤ 2 * ε := by
  rcases le_or_gt x 0 with hv | hv
  · linarith
  have hg := (mul_le_sin hv.le hx).trans h
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hg
  nlinarith [mul_le_mul_of_nonneg_left pi_lt_four.le hε]

/-- The lift need only have a connected range, even when the error
depends on the witness and is discontinuous. -/
theorem sine_band {α : Type*} {S : Set α} {f ε : α → ℝ}
    (hc : IsConnected (f '' S)) (he : ∀ x ∈ S, ε x ∈ Ico (0 : ℝ) 1)
    (hs : ∀ x ∈ S, sin (f x) ≤ ε x) :
    ∃ k : ℤ, ∀ x ∈ S,
      ((2*k-1 : ℤ) : ℝ) * π - 2 * ε x ≤ f x ∧
      f x ≤ ((2*k : ℤ) : ℝ) * π + 2 * ε x := by
  obtain ⟨y,hy⟩ := hc.nonempty
  obtain ⟨k,hk,-⟩ := existsUnique_sub_zsmul_mem_Ioc
    (by positivity : 0 < 2 * π) y (-3 * π / 2)
  rw [zsmul_eq_mul] at hk
  let b := (k : ℝ) * (2 * π)
  have hyl : b - 3 * π / 2 < y := by dsimp [b]; linarith [hk.1]
  have hyu : y ≤ b + π / 2 := by dsimp [b]; linarith [hk.2]
  have hno (u : ℝ) (hu : u ∈ f '' S) : sin u < 1 := by
    obtain ⟨w,hw,rfl⟩ := hu
    exact (hs w hw).trans_lt (he w hw).2
  have hb (t : ℝ) : sin (b + t) = sin t := by
    rw [add_comm]; exact sin_add_int_mul_two_pi t k
  refine ⟨k, ?_⟩
  intro x hx
  have hfx := mem_image_of_mem f hx
  have hlo : b - 3 * π / 2 < f x := by
    by_contra! h
    have hm : b - 3 * π / 2 ∈ f '' S := by
      simpa using hc.isPreconnected.intermediate_value hfx hy
        continuous_id.continuousOn (show b - 3 * π / 2 ∈ Icc (f x) y from ⟨h,hyl.le⟩)
    have hh := hno _ hm
    rw [show b - 3 * π / 2 = b + (π/2 - 2*π) by ring, hb, sin_sub_two_pi,
      sin_pi_div_two] at hh
    exact lt_irrefl _ hh
  have hhi : f x < b + π / 2 := by
    by_contra! h
    have hm : b + π / 2 ∈ f '' S := by
      simpa using hc.isPreconnected.intermediate_value hy hfx
        continuous_id.continuousOn (show b + π / 2 ∈ Icc y (f x) from ⟨hyu,h⟩)
    have hh := hno _ hm
    rw [hb,sin_pi_div_two] at hh
    exact lt_irrefl _ hh
  have ht : sin (f x - b) ≤ ε x := by
    rw [show b = (k : ℝ) * (2 * π) from rfl, sin_sub_int_mul_two_pi]
    exact hs x hx
  have hl : sin (-π - (f x - b)) ≤ ε x := by
    rw [show -π - (f x - b) = π - (f x - b) - 2 * π by ring,
      sin_sub_two_pi, sin_pi_sub]
    exact ht
  have h₁ := sine_linear (by linarith : -π - (f x - b) ≤ π/2) (he x hx).1 hl
  have h₂ := sine_linear (by linarith : f x - b ≤ π/2) (he x hx).1 ht
  dsimp [b] at h₁ h₂
  push_cast
  constructor <;> linarith

end SquarePeg.RadialPhase

namespace SquarePeg.RadialPhase
open Real Set

/-- The reflected sine bound chooses a translate of the other half period. -/
theorem reflected_sine_band {α : Type*} {S : Set α} {f ε : α → ℝ}
    (hc : IsConnected (f '' S)) (he : ∀ x ∈ S, ε x ∈ Ico (0 : ℝ) 1)
    (hs : ∀ x ∈ S, -sin (f x) ≤ ε x) :
    ∃ j : ℤ, ∀ x ∈ S,
      ((2*j : ℤ) : ℝ) * π - 2 * ε x ≤ f x ∧
      f x ≤ ((2*j+1 : ℤ) : ℝ) * π + 2 * ε x := by
  have hr := hc.image (fun u : ℝ => -u) continuous_neg.continuousOn
  rw [Set.image_image] at hr
  obtain ⟨k, hk⟩ := sine_band hr he (by
    intro x hx
    simpa using hs x hx)
  refine ⟨-k, ?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := hk x hx
  push_cast at *
  constructor <;> linarith

/-- Each variable can describe an entire solution of a system. -/
theorem opposite_sine_bands {α : Type*} {S T : Set α} {f ε : α → ℝ}
    (hc : IsConnected (f '' S)) (hd : IsConnected (f '' T))
    (he : ∀ x ∈ S ∪ T, ε x ∈ Ico (0 : ℝ) 1)
    (hs : ∀ x ∈ S, sin (f x) ≤ ε x)
    (ht : ∀ x ∈ T, -sin (f x) ≤ ε x) :
    ∃ L U : ℤ, U ≤ L ∧
      ((∀ x ∈ S, (L : ℝ) * π - 2 * ε x ≤ f x) ∨
       (∀ x ∈ T, (L : ℝ) * π - 2 * ε x ≤ f x)) ∧
      ((∀ x ∈ S, f x ≤ (U : ℝ) * π + 2 * ε x) ∨
       (∀ x ∈ T, f x ≤ (U : ℝ) * π + 2 * ε x)) := by
  obtain ⟨k, hk⟩ := sine_band hc (fun x hx => he x (.inl hx)) hs
  obtain ⟨j, hj⟩ := reflected_sine_band hd (fun x hx => he x (.inr hx)) ht
  by_cases h : k ≤ j
  · exact ⟨2*j,2*k,by omega,Or.inr (fun x hx => (hj x hx).1),
      Or.inl (fun x hx => (hk x hx).2)⟩
  · exact ⟨2*k-1,2*j+1,by omega,Or.inl (fun x hx => (hk x hx).1),
      Or.inr (fun x hx => (hj x hx).2)⟩

end SquarePeg.RadialPhase
