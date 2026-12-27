import SquarePeg.MeanCorner

/-!
# Turning to the opposite vertex of a parallelogram

For sides AB and BD with BD no longer than AB, the turn from AB to
the diagonal BC lies outside the open interval of quarter turns about
zero. Its sign therefore persists along a connected family.
-/

noncomputable section
namespace SquarePeg.SkippedTurn
open Set Real ChartBundle InvariantFour TurnLabels MeanCorner

variable {γ : ℝ → ℂ}

/-- Turn from AB to BC, skipping D in the cyclic order A, B, D, C. -/
def skip (D : ChartData γ) (q : Four) : ℝ :=
  turn D (q.1,(q.2.2,q.2.1))

theorem continuous_skip (D : ChartData γ) : ContinuousOn (skip D) {q | Ordered γ q} := by
  let S := {q | Ordered γ q}
  have out : ContinuousOn (fun q : Four => D.χ q.1.2 q.2.2) S := by
    refine D.χcont.comp (f := fun q : Four => (q.1.2,q.2.2)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self b), mem_range_self c,
      D.inj b c (hbd.trans hdc) (by linarith)⟩
  have back : ContinuousOn (fun q : Four => D.χ q.1.2 q.1.1) S := by
    refine D.χcont.comp (f := fun q : Four => (q.1.2,q.1.1)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self b), mem_range_self a,
      (D.inj a b hab (by linarith)).symm⟩
  exact (out.sub back).add continuousOn_const

/-- BC equals BD minus AB. The squared length comparison gives AB ⋅ BC ≤ 0. -/
private theorem dot_nonpos {q : Four} (hm : Midpoint q)
    (hs : ‖side (rot q)‖ ≤ ‖side q‖) (X : ℂ) :
    sideDot (q.1,(q.2.2,X)) ≤ 0 := by
  have e : side (rot (q.1,(q.2.2,X))) = side (rot q) - side q := by
    simp only [side, rot]
    unfold Midpoint at hm
    linear_combination hm
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hs
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  unfold sideDot
  rw [e, Complex.sub_re, Complex.sub_im]
  change (side q).re * _ + (side q).im * _ ≤ 0
  linarith only [h, sq_nonneg ((side (rot q)).re - (side q).re),
    sq_nonneg ((side (rot q)).im - (side q).im)]

/-- The skipped turn cannot lie strictly between minus and plus a quarter turn. -/
theorem bound (D : ChartData γ) {q : Four} (ho : Ordered γ q) (hm : Midpoint q)
    (hs : ‖side (rot q)‖ ≤ ‖side q‖) : 1/4 ≤ |skip D q| := by
  -- Insert any fourth point after C so the ordered angle formula applies.
  obtain ⟨X, hx⟩ : ∃ X : ℂ, Ordered γ (q.1,(q.2.2,X)) := by
    obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := ho
    obtain ⟨x,hcx,hxa⟩ := exists_between hca
    exact ⟨γ x,a,b,c,x,hab,hbd.trans hdc,hcx,hxa,rfl⟩
  have hdot := dot_nonpos hm hs X
  rw [sideDot_eq D hx] at hdot
  by_contra! h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have hc : 0 < cos (2 * π * skip D q) := by
    apply cos_pos_of_mem_Ioo
    exact ⟨by linarith only [mul_lt_mul_of_pos_left hl two_pi_pos],
      by linarith only [mul_lt_mul_of_pos_left hr two_pi_pos]⟩
  exact hdot.not_lt (mul_pos (mul_pos (norm_pos_iff.mpr (side_ne D hx))
    (norm_pos_iff.mpr (side_ne D (ordered_rot D hx)))) hc)

theorem dichotomy (D : ChartData γ) {S : Set Four} (ks : IsConnected S)
    (h : ∀ p ∈ S, Ordered γ p ∧ Midpoint p ∧ ‖side (rot p)‖ ≤ ‖side p‖) :
    (∀ p ∈ S, 1/4 ≤ skip D p) ∨ (∀ p ∈ S, skip D p ≤ -(1/4)) := by
  have hb (p : Four) (hp : p ∈ S) := bound D (h p hp).1 (h p hp).2.1 (h p hp).2.2
  have hc : ContinuousOn (skip D) S :=
    (continuous_skip D).mono (fun p hp => (h p hp).1)
  by_contra! hn
  obtain ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩ := hn
  have hn₁ := (le_abs'.mp (hb p hp)).resolve_right hp'.not_le
  have hn₂ := (le_abs'.mp (hb q hq)).resolve_left hq'.not_le
  obtain ⟨r,hr,he⟩ := ks.isPreconnected.intermediate_value hp hq hc
    (show (0 : ℝ) ∈ Icc (skip D p) (skip D q) from ⟨by linarith, by linarith⟩)
  have := hb r hr
  rw [he, abs_zero] at this
  norm_num at this

end SquarePeg.SkippedTurn
