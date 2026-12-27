import SquarePeg.SaddleAction
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Positive axial derivative at every nonsquare saddle -/

noncomputable section
namespace SquarePeg.Saddle
open Set

variable {u v F G : ℝ → ℝ} {T z p q : ℝ}

/-- A quadratic one-sided increment bound on an interval forces nonincrease.
Bisection improves the coefficient without any differentiability assumptions. -/
private theorem nonincrease {S : ℝ → ℝ}
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ z → S y - S x ≤ 2 * (y-x)^2)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ z) : S y ≤ S x := by
  have hn : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ z →
      ((n : ℝ) + 1) * (S b - S a) ≤ 2 * (b-a)^2 := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hb
      simpa using h a b ha hab hb
    | succ n ih =>
      intro a b ha hab hb
      have h₁ := ih a ((a+b)/2) ha (by linarith) (by linarith)
      have h₂ := ih ((a+b)/2) b (by linarith) (by linarith) hb
      rw [Nat.cast_succ]
      rcases le_total (S b - S a) 0 with h₀ | h₀
      · exact (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((n : ℝ) + 1 + 1) by positivity) h₀).trans (by positivity)
      have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₀
      linarith only [h₁,h₂,h₃]
  by_contra! hlt
  obtain ⟨n,hn'⟩ := exists_nat_gt (2 * (y-x)^2 / (S y - S x))
  have hm := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn'
  linarith only [hn n x y hx hxy hy,hm,hlt]

theorem axial_pos_of_primitive (h : Data u v) (hf : Primitive u F) (hg : Primitive v G)
    (hs : NoSquare u v T) (hz : 0 < z) (ht : z < T) : 0 < axial h z := by
  by_contra! hz'
  have hneg := hz'.lt_of_ne (hs z _ _ hz ht (critical h z))
  have hn : ∀ x ∈ Icc 0 z, axial h x ≤ 0 := by
    intro x hx
    by_contra! hx'
    have hxp : 0 < x := hx.1.lt_of_ne (by
      intro e
      rw [← e, axial_zero] at hx'
      exact lt_irrefl _ hx')
    obtain ⟨y, hy, hey⟩ := intermediate_value_Icc' hx.2
      (continuous_axial h).continuousOn (show (0:ℝ) ∈ Icc (axial h z) (axial h x)
        from ⟨hneg.le,hx'.le⟩)
    exact hs y _ _ (hxp.trans_le hy.1) (hy.2.trans_lt ht) (critical h y) hey
  have hs' : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ z →
      value h F G y - value h F G x ≤ 2 * (y-x)^2 := by
    intro x y hx hxy hy
    have hmul := mul_nonpos_of_nonpos_of_nonneg (hn x ⟨hx,hxy.trans hy⟩) (sub_nonneg.mpr hxy)
    linarith only [hmul,(value_estimate h hf hg x y).2]
  let δ := min z (-axial h z / 4)
  have hd : 0 < δ := lt_min hz (by linarith)
  have hdz : δ ≤ z := min_le_left _ _
  have hd' : δ ≤ -axial h z / 4 := min_le_right _ _
  have hm := nonincrease hs' 0 (z-δ) le_rfl (by linarith) (by linarith)
  rw [value_zero] at hm
  have hp := mul_pos hd (show 0 < -axial h z - 2*δ by linarith)
  linarith only [hp, hm, value_nonneg h hf hg z, (value_estimate h hf hg z (z-δ)).1]

end SquarePeg.Saddle
end
