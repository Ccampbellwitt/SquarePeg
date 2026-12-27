import SquarePeg.SaddleAxial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Sign of the axial derivative for strict secants -/

noncomputable section
namespace SquarePeg.Saddle
open Set MeasureTheory intervalIntegral

variable {u v : ℝ → ℝ} {T z p q : ℝ}

private theorem pair_estimate (hc : Continuous u) (hu : Strict u)
    {a b x : ℝ} (hab : a ≤ b) (hx : x = a ∨ x = b) :
    |(∫ t in a..b, u t) - u x * (b-a)| ≤ (b-a)^2 / 2 := by
  let g := fun t => u t + u (a+b-t)
  have hg : Continuous g := by unfold g; fun_prop
  have eq : (∫ t in a..b, g t) = (∫ t in a..b, u t) + (∫ t in a..b, u t) := by
    have hr : Continuous (fun t : ℝ => u (a+b-t)) := by fun_prop
    unfold g
    rw [intervalIntegral.integral_add (hc.intervalIntegrable a b)
      (hr.intervalIntegrable a b), intervalIntegral.integral_comp_sub_left u (a+b),
      add_sub_cancel_right, add_sub_cancel_left]
  have aux : ∀ t ∈ Icc a b, 2*u x - (b-a) ≤ g t ∧ g t ≤ 2*u x + (b-a) := by
    intro t ht
    have ht' : |t-x| + |a+b-t-x| = b-a := by
      obtain ⟨hl, hu'⟩ := ht
      rcases hx with hx | hx
      · subst a
        rw [abs_of_nonneg (by linarith : 0 ≤ t-x),abs_of_nonneg (by linarith : 0 ≤ x+b-t-x)]
        ring
      · subst b
        rw [abs_of_nonpos (by linarith : t-x ≤ 0),abs_of_nonpos (by linarith : a+x-t-x ≤ 0)]
        ring
    have h₁ := abs_le.mp (hu.le t x)
    have h₂ := abs_le.mp (hu.le (a+b-t) x)
    unfold g
    constructor <;> linarith
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have h₁ := intervalIntegral.integral_mono_on hab
    ((continuous_const (y := 2 * u x - (b-a))).intervalIntegrable a b) hi (fun t ht => (aux t ht).1)
  have h₂ := intervalIntegral.integral_mono_on hab hi
    ((continuous_const (y := 2 * u x + (b-a))).intervalIntegrable a b) (fun t ht => (aux t ht).2)
  rw [eq, intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

private theorem primitive_integral (hc : Continuous u) (hu : Strict u) :
    Primitive u (fun x => ∫ t in (0:ℝ)..x, u t) := by
  intro x y
  have h0 : IntervalIntegrable u volume 0 x := hc.intervalIntegrable 0 x
  have hxy := integral_add_adjacent_intervals h0 (hc.intervalIntegrable x y)
  have he : (∫ t in (0:ℝ)..y, u t) - (∫ t in (0:ℝ)..x, u t) = ∫ t in x..y, u t :=
    by linarith only [hxy]
  rw [he]
  rcases le_total x y with h|h
  · exact pair_estimate hc hu h (.inl rfl)
  · have he' := pair_estimate hc hu h (.inr rfl)
    rw [intervalIntegral.integral_symm, abs_le]
    rw [abs_le] at he'
    constructor <;> linarith

theorem J_pos (h : Data u v) (hs : NoSquare u v T) (hz : 0 < z) (ht : z < T)
    (hc : Critical u v z p q) : 0 < J u v z p q := by
  obtain ⟨rfl,rfl⟩ := unique h hc
  exact axial_pos_of_primitive h (primitive_integral h.cu h.su)
    (primitive_integral h.cv h.sv) hs hz ht

end SquarePeg.Saddle
end
