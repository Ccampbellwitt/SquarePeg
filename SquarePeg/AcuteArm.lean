import SquarePeg.GermTranslation
import SquarePeg.AcutePin

/-! The two arm possibilities after a failed cut in the acute
comparison. The oriented one-sided translation implication is a
separate planar step. -/
noncomputable section
namespace SquarePeg.AcuteArm
open Set AcutePin GermTranslation Filter Topology
open Complex (I)

theorem displacement (D B : ℂ) :
    dia B (AcutePin.midpoint 0 D) = D + I*B := by
  unfold dia AcutePin.midpoint
  linear_combination -D/2 * Complex.I_sq

variable {γ : ℝ → ℂ} {r : ℝ} {e b : ℂ} {f : ℕ → ℂ} {t : ℕ → ℝ}

/-- The pin is on S itself or is pulled back to S from the other arm. -/
theorem distinct_arms (he : e ≠ 0) (hb : b = 1 ∨ b = 1 - I)
    (htr : ∀ n, t n ∈ Ioo 0 r) (ht : Tendsto t atTop (𝓝 0))
    (hf : ∀ n, f n ≠ 0) (hγ : ∀ n, γ (t n) = b * f n)
    (hl : Tendsto f atTop (𝓝 0))
    (hd : Tendsto (unitDir ∘ f) atTop (𝓝 e)) :
    ∃ a c, 0 < a ∧ a < c ∧ c < r ∧
      0 < det (γ c - γ a) (I*e) ∧
      ∀ᶠ n in atTop, 0 < det (γ c - γ a) (I*f n) := by
  have p := det_corner (z := 1-I) (w := I) he (.inl ⟨rfl,rfl⟩)
  have h : 0 < det (b*e) (I*e) := by
    rcases hb with rfl|rfl
    · simpa only [one_mul] using p.1
    exact p.2
  obtain ⟨a,c,l,m,hc,g⟩ := forward_secant htr ht hf hγ hl hd h
  exact ⟨a,c,l,m,hc,g,eventual_translation_det hf hd g⟩

/-- Coincidence with the same germ makes the inverse similarity
preserve that germ near zero. A finite orbit yields a positive
outward secant for every nonzero limiting direction. -/
theorem same_arm (he : e ≠ 0)
    (hmap : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ γ '' Ioo 0 r → (1-I)*x ∈ γ '' Ioo 0 r)
    (htr : ∀ n, t n ∈ Ioo 0 r) (ht : Tendsto t atTop (𝓝 0))
    (hne : ∀ n, γ (t n) ≠ 0) (hγ : Tendsto (γ ∘ t) atTop (𝓝 0))
    (hf : ∀ n, f n ≠ 0)
    (hd : Tendsto (unitDir ∘ f) atTop (𝓝 e)) :
    ∃ a c, 0 < a ∧ a < c ∧ c < r ∧
      0 < det (γ c - γ a) (I*e) ∧
      ∀ᶠ n in atTop, 0 < det (γ c - γ a) (I*f n) := by
  have ne : -(I*e) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero he)
  obtain ⟨c,a,l,m,hc,g⟩ :=
    preceding_secant (.inl rfl) hmap htr ht hne hγ ne
  have p : 0 < det (γ c - γ a) (I*e) := by
    rw [← neg_sub (γ a) (γ c)]
    simp [det] at g ⊢
    linarith
  exact ⟨a,c,l,m,hc,p,eventual_translation_det hf hd p⟩

end SquarePeg.AcuteArm
end
