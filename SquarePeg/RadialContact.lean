import SquarePeg.RadialNetwork

/-!
# From opposite determinant signs to a transfer graph

The witnesses can be actual folded paths. Their existence, their coverage
and the connectedness of their lifted differences are geometric inputs.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

/-- The normalized diagonal radii in the two central strips give a
strictly positive factor greater than one in the sine test. -/
theorem determinant_factor {d p : ℝ} (hd : 0.99 ≤ d) (hp : 0.38 ≤ p) :
    1 < 2 * √(d*p) := by
  have h₁ : 0 ≤ d := by linarith
  have h₂ : 0 ≤ p := by linarith
  have hu : 0.25 < d*p := by nlinarith [mul_le_mul hd hp (by norm_num) h₁]
  nlinarith [sq_sqrt (mul_nonneg h₁ h₂),sqrt_nonneg (d*p)]

theorem determinant_upper {d p h m n : ℝ}
    (hd : 0.99 ≤ d) (hp : 0.38 ≤ p)
    (hg : 2 * √(d*p) * sin h - (n-m) < 0) : sin h ≤ |n-m| := by
  by_contra! hv
  have hx : 0 < sin h := (abs_nonneg _).trans_lt hv
  nlinarith [mul_lt_mul_of_pos_right (determinant_factor hd hp) hx,le_abs_self (n-m)]

theorem determinant_lower {d p h m n : ℝ}
    (hd : 0.99 ≤ d) (hp : 0.38 ≤ p)
    (hg : 0 < 2 * √(d*p) * sin h - (n-m)) : -sin h ≤ |n-m| := by
  rw [abs_sub_comm,← sin_neg]
  apply determinant_upper hd hp
  rw [sin_neg]
  linarith

variable {I X Y : Type*} {A : I → Set X} {D : Set X} {d F : X → ℝ}
    {p E : Y → ℝ} {i j : I} {T : Set Y} {V : Set X} {l₁ r₁ l₂ r₂ : ℝ}
    {S₁ S₂ : Set (Hit X Y)} {T₁ T₂ : Set (Hit Y X)}

/-- The first group covers the current component. The second covers
the selected intermediate component. Together they give a graph edge. -/
theorem link_of_corridors
    (h₁ : Corridor (A i) T d F p E l₁ r₁ S₁ S₂)
    (h₂ : Corridor T V p E d F l₂ r₂ T₁ T₂)
    (ho : r₁ ≤ l₂) (hw₁ : r₁-l₁ < 1) (hw₂ : r₂-l₂ < 1)
    (hs : ∃ x ∈ A i, d x = 1.12) (hv : V ⊆ D)
    (hr : ∀ y ∈ V, d y ≤ 1.2 → y ∈ A j) :
    ∃ k : ℤ, Link A D d F (2*(l₂-r₁)) (2*(r₂-l₁)) i j k := by
  obtain ⟨k,hk⟩ := h₁.passage hw₁
  obtain ⟨t,ht⟩ := h₂.passage hw₂
  exact ⟨k+t,hs,V,hv,hr,hk.match_pair ht ho⟩

end SquarePeg.RadialPhase
