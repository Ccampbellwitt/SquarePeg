import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Exchanging the acute vertices of a right-isosceles triangle

Use either orientation by taking J = I or J = -I.
-/

noncomputable section
namespace SquarePeg.CornerExchange

def K (J P V : ℂ) : ℂ := P + (1 + J) * (V - P)
def M (J P V : ℂ) : ℂ := P + J * (V - P)
def inverseCorner (J P W : ℂ) : ℂ := P + ((1 - J) / 2) * (W - P)

/-- The identity holds off the contact set as well. Multiplication by
a quarter turn carries the entire local difference map to the other one. -/
theorem exchange_difference {J : ℂ} (hJ : J ^ 2 = -1) (P V W : ℂ) :
    K (-J) W V - P = J * (W - K J P V) := by
  unfold K
  linear_combination (V - P) * hJ

theorem exchange {J P V W : ℂ} (hJ : J ^ 2 = -1) (hw : W = K J P V) :
    K (-J) W V = P ∧ M (-J) W V = M J P V ∧
    M J P V = P + ((1 + J) / 2) * (W - P) ∧
    K (-J) P (M J P V) = W ∧ ‖M J P V - P‖ = ‖V - P‖ := by
  subst W
  unfold K M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (V - P) * hJ
  · linear_combination (V - P) * hJ
  · linear_combination ((P - V) / 2) * hJ
  · linear_combination (P - V) * hJ
  · have h : ‖J‖ ^ 2 = 1 := by rw [← norm_pow, hJ, norm_neg, norm_one]
    have hj : ‖J‖ = 1 := by nlinarith [norm_nonneg J]
    rw [add_sub_cancel_left, norm_mul, hj, one_mul]

theorem inverse_iff {J P V W : ℂ} (hJ : J ^ 2 = -1) :
    W = K J P V ↔ V = inverseCorner J P W := by
  unfold K inverseCorner
  constructor
  · intro h
    subst W
    linear_combination ((V - P) / 2) * hJ
  · intro h
    subst V
    linear_combination ((W - P) / 2) * hJ

/-- On a connected strip of second endpoints, avoiding the missing
corner's zero set preserves its signed side in the inverse chart. -/
theorem inverse_sign {J P : ℂ} (hJ : J ^ 2 = -1)
    {S : Set ℂ} (hs : IsPreconnected S) {ρ : ℂ → ℝ} (hc : Continuous ρ)
    (avoid : ∀ W ∈ S, ρ (inverseCorner (-J) P W) ≠ 0)
    {W₁ W₂ V₁ V₂ : ℂ} (h₁ : W₁ ∈ S) (h₂ : W₂ ∈ S)
    (e₁ : W₁ = K J P V₁) (e₂ : W₂ = K J P V₂) :
    0 < ρ (M J P V₁) * ρ (M J P V₂) := by
  rw [(exchange hJ e₁).2.2.1, (exchange hJ e₂).2.2.1]
  let f := fun W => ρ (inverseCorner (-J) P W)
  have hf : Continuous f := by unfold f inverseCorner; fun_prop
  have pos (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) (hp : 0 < f x) : 0 < f y := by
    by_contra! hn
    obtain ⟨z, hz, he⟩ := hs.intermediate_value hy hx hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f y) (f x) from ⟨hn, hp.le⟩)
    exact avoid z hz he
  have h : 0 < f W₁ * f W₂ := by
    rcases lt_or_gt_of_ne (show f W₁ ≠ 0 from avoid W₁ h₁) with h | h
    · exact mul_pos_of_neg_of_neg h (lt_of_not_ge fun hn =>
        h.asymm (pos _ _ h₂ h₁ (lt_of_le_of_ne hn (avoid W₂ h₂).symm)))
    · exact mul_pos h (pos _ _ h₁ h₂ h)
  simpa [f, inverseCorner, sub_neg_eq_add] using h

end SquarePeg.CornerExchange
