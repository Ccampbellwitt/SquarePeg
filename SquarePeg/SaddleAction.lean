import SquarePeg.SaddlePoint

/-! # Quadratic estimates for the saddle value

A secant bound on each height gives exact quadratic remainders for its primitive.
After adding the four estimates, the pure horizontal or vertical error cancels.
No differentiability of the critical-point coordinates is needed. -/

noncomputable section
namespace SquarePeg.Saddle
open Set

variable {u v F G : ℝ → ℝ} {z p q : ℝ}

/-- Taylor estimate used for a primitive of a 1-Lipschitz profile. -/
def Primitive (u F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, |F y - F x - u x * (y - x)| ≤ (y - x)^2 / 2

def action (F G : ℝ → ℝ) (z p q : ℝ) : ℝ :=
  F (a z p q) - F (b z p q) + G (c z p q) - G (d z p q) - (p^2 - q^2) / 2

private theorem linear_term (hc : Critical u v z p q) (w r s : ℝ) :
    u (a z p q) * (a w r s - a z p q) - u (b z p q) * (b w r s - b z p q)
      + v (c z p q) * (c w r s - c z p q) - v (d z p q) * (d w r s - d z p q) =
    J u v z p q * (w-z) + p * (r-p) - q * (s-q) := by
  obtain ⟨hp,hq⟩ := hc
  have e₁ := congrArg (fun x => x * (r-p)) hp
  have e₂ := congrArg (fun x => x * (s-q)) hq
  dsimp only [J, a, b, c, d] at e₁ e₂ ⊢
  linarith only [e₁,e₂]

private theorem errors (z p q w r s : ℝ) :
    (a w r s - a z p q)^2 / 2 + (b w r s - b z p q)^2 / 2
    + (c w r s - c z p q)^2 / 2 + (d w r s - d z p q)^2 / 2 =
    2 * (w-z)^2 + (r-p)^2 / 2 + (s-q)^2 / 2 := by
  unfold a b c d
  ring

theorem action_estimate (hf : Primitive u F) (hg : Primitive v G)
    (hc : Critical u v z p q) (w r s : ℝ) :
    J u v z p q * (w-z) - 2 * (w-z)^2 - (r-p)^2 ≤
      action F G w r s - action F G z p q ∧
    action F G w r s - action F G z p q ≤
      J u v z p q * (w-z) + 2 * (w-z)^2 + (s-q)^2 := by
  have ha := abs_le.mp (hf (a z p q) (a w r s))
  have hb := abs_le.mp (hf (b z p q) (b w r s))
  have hc' := abs_le.mp (hg (c z p q) (c w r s))
  have hd := abs_le.mp (hg (d z p q) (d w r s))
  have hL := linear_term hc w r s
  have hE := errors z p q w r s
  unfold action
  constructor
  · linarith only [ha.1,hb.2,hc'.1,hd.2,hL,hE]
  · linarith only [ha.2,hb.1,hc'.2,hd.1,hL,hE]

def value (h : Data u v) (F G : ℝ → ℝ) (z : ℝ) : ℝ :=
  action F G z (P h z) (Q h z)

def axial (h : Data u v) (z : ℝ) : ℝ := J u v z (P h z) (Q h z)

/-- Compare two actual saddles through the two mixed strategies. -/
theorem value_estimate (h : Data u v) (hf : Primitive u F) (hg : Primitive v G)
    (z w : ℝ) :
    axial h z * (w-z) - 2 * (w-z)^2 ≤ value h F G w - value h F G z ∧
    value h F G w - value h F G z ≤ axial h z * (w-z) + 2 * (w-z)^2 := by
  have hz := action_estimate hf hg (critical h z)
  have hw := action_estimate hf hg (critical h w)
  unfold axial value
  constructor
  · linarith only [(hz w (P h z) (Q h w)).1,(hw w (P h z) (Q h w)).2]
  · linarith only [(hz w (P h w) (Q h z)).2,(hw w (P h w) (Q h z)).1]

theorem value_nonneg (h : Data u v) (hf : Primitive u F) (hg : Primitive v G)
    (z : ℝ) : 0 ≤ value h F G z := by
  have hp := (action_estimate hf hg (critical h z) z 0 (Q h z)).2
  have h0 : action F G z 0 (Q h z) = (Q h z)^2 / 2 := by
    unfold action a b c d
    rw [zero_sub, zero_add, neg_div, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  unfold value
  linarith only [hp, h0, sq_nonneg (Q h z)]

theorem value_zero (h : Data u v) (F G : ℝ → ℝ) : value h F G 0 = 0 := by
  simp [value, (origin h).1, (origin h).2, action, a, b, c, d]

theorem axial_zero (h : Data u v) : axial h 0 = 0 := by
  simp [axial, (origin h).1, (origin h).2, J, a, b, c, d]

theorem continuous_axial (h : Data u v) : Continuous (axial h) := by
  have hu := h.cu
  have hv := h.cv
  have hp := continuous_P h
  have hq := continuous_Q h
  unfold axial J a b c d
  fun_prop

end SquarePeg.Saddle
end
