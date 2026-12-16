import SquarePeg.HullTail

/-! Two incompatible tests for a single cut on a short embedded arc. -/

noncomputable section
namespace SquarePeg.Hull
open Set

variable {m A M : ℝ} {γ : ℝ → ℂ}

/-- The radial projection at the farthest point has a unique
maximizing image, including when the radius is zero. -/
theorem radial_unique {o v z : ℂ} (r : ‖z-o‖ ≤ ‖v-o‖)
    (h : proj (v-o) v ≤ proj (v-o) z) : z = v := by
  have q := pow_le_pow_left₀ (norm_nonneg _) r 2
  rw [Complex.sq_norm, Complex.sq_norm] at q
  have b : Complex.normSq (z-v) ≤ 0 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, proj] at q h ⊢
    nlinarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm b (Complex.normSq_nonneg _)))

/-- Both sets of strict improvements are impossible on an embedded
compact arc. The extreme parameters m and M need no tests. -/
theorem short_span (c : Continuous γ) (inj : InjOn γ (Icc m M))
    (span : m < M) (cut : A ∈ Icc m M)
    (before : ∀ z ∈ Ioo m A, Behind γ (Icc z M) (γ z))
    (after : ∀ z ∈ Ioo A M, Behind γ (Icc m z) (γ z)) : False := by
  obtain ⟨x,hx,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr span.le)
    (show Continuous (fun t => ‖γ t - γ A‖) from (c.sub continuous_const).norm).continuousOn
  have far (z : ℝ) (hz : z ∈ Icc m M) : ‖γ z - γ A‖ ≤ ‖γ x - γ A‖ := e hz
  have nz : γ x - γ A ≠ 0 := by
    intro eq
    have same (u : ℝ) (hu : u ∈ Icc m M) : u = A := by
      have b := far u hu
      rw [eq, norm_zero] at b
      exact inj hu cut (sub_eq_zero.mp (norm_le_zero_iff.mp b))
    exact span.ne ((same m ⟨le_rfl,span.le⟩).trans (same M ⟨span.le,le_rfl⟩).symm)
  let n := γ x - γ A
  obtain ⟨y,hy,h⟩ := tail_max (proj_cont n c) cut.1 cut.2
    (fun z hz => before z hz n nz)
  obtain ⟨w,hw,g⟩ := head_max (proj_cont n c) cut.1 cut.2
    (fun z hz => after z hz n nz)
  have ry : y ∈ Icc m M := ⟨cut.1.trans hy.1,hy.2⟩
  have rw' : w ∈ Icc m M := ⟨hw.1,hw.2.trans cut.2⟩
  have xy : y = x := inj ry hx (radial_unique (far y ry) (h x hx))
  have xw : w = x := inj rw' hx (radial_unique (far w rw') (g x hx))
  have eq : x = A := by linarith [hy.1,hw.2]
  exact nz (by rw [eq,sub_self])

end SquarePeg.Hull
