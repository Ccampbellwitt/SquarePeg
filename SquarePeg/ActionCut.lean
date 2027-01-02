import SquarePeg.ActionPin

/-!
# Strict comparison between radial cutoffs

Subtract a smooth inner correction where the rotation is the identity.
If this does not change the possible high critical values, the same
inequality holds for the two original selected levels. The reversed
inequality treats the inner half-turn after subtracting its generator.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v

def cut (θ a x : ℝ) : ℝ := θ * max (x - a) 0

theorem cut_margin {θ a b x t w δ : ℝ} (p : 0 ≤ θ) (h : a < b)
    (pt : 0 ≤ t) (n : 0 ≤ w) (inner : x ≤ (a+b)/2 → w = 1)
    (d : δ ≤ t) (gap : δ ≤ θ*((b-a)/2)) :
    cut θ b x - t*w + δ ≤ cut θ a x := by
  unfold cut
  by_cases s : x ≤ (a+b)/2
  · rw [inner s,mul_one, max_eq_right (show x-b ≤ 0 by linarith)]
    linarith [mul_nonneg p (le_max_right (x-a) 0)]
  have hi : max (x-b) 0 + (b-a)/2 ≤ max (x-a) 0 := by
    have c := le_max_left (x-a) (0 : ℝ)
    rcases le_total (x-b) 0 with u|u
    · rw [max_eq_right u]; linarith
    rw [max_eq_left u]; linarith
  linarith [mul_le_mul_of_nonneg_left hi p,mul_nonneg pt n]

theorem cut_stable {θ a b x : ℝ} (p : 0 ≤ θ) (h : a ≤ b) :
    0 ≤ cut θ a x - cut θ b x ∧ cut θ a x - cut θ b x ≤ θ*(b-a) := by
  unfold cut
  rw [← mul_sub]
  have l : max (x-b) 0 ≤ max (x-a) 0 := max_le_max (by linarith) le_rfl
  refine ⟨mul_nonneg p (sub_nonneg.mpr l),mul_le_mul_of_nonneg_left ?_ p⟩
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (x-b) 0]) (by linarith [le_max_right (x-b) 0])

variable {I : Type v} {F : Sweep.{u} I} {D : Detector F}

/-- The profile of each generator on a common space. The transfer
allowance is bounded by any pointwise upper bound on the difference. -/
structure Profiles (F : Sweep I) (X : Type*) where
  value : I → X → ℝ
  cost_le : ∀ i j t, (∀ x, value i x - value j x ≤ t) → F.cost i j ≤ t

variable {X : Type*} (P : Profiles F X) (B : Inner D) (i : I) {θ a b δ : ℝ}
  (r w : X → ℝ)

theorem Profiles.lower (p : 0 ≤ θ) (h : a < b)
    (n : ∀ x, 0 ≤ w x) (core : ∀ x, r x ≤ (a+b)/2 → w x = 1)
    (d : δ ≤ B.time) (g : δ ≤ θ*((b-a)/2))
    (eq : ∀ x, P.value (B.path B.time) x - P.value i x =
      cut θ b (r x) - B.time*w x - cut θ a (r x)) :
    D.level (B.path 0) + δ ≤ D.level i := by
  apply B.separate
  apply P.cost_le
  intro x
  rw [eq]
  linarith [cut_margin p h B.pos.le (n x) (core x) d g]

theorem Profiles.upper (p : 0 ≤ θ) (h : a < b)
    (n : ∀ x, 0 ≤ w x) (core : ∀ x, r x ≤ (a+b)/2 → w x = 1)
    (d : δ ≤ B.time) (g : δ ≤ θ*((b-a)/2))
    (eq : ∀ x, P.value i x - P.value (B.path B.time) x =
      cut θ b (r x) - B.time*w x - cut θ a (r x)) :
    D.level i + δ ≤ D.level (B.path 0) := by
  apply B.separate'
  apply P.cost_le
  intro x
  rw [eq]
  linarith [cut_margin p h B.pos.le (n x) (core x) d g]

end SquarePeg.PegScale
