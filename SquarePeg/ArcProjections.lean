import SquarePeg.FlatRectangle

/-!
# Weakly increasing projections on all sufficiently short arcs

No fixed direction is required globally. Flat stretches are allowed.
-/

namespace SquarePeg.ArcProjections
open Set Metric

variable {γ : ℝ → ℂ}

/-- Every point has a parameter neighborhood on which a nonzero
linear projection of the curve is nondecreasing. -/
def LocalProjection (γ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ w : ℂ, w ≠ 0 ∧
    MonotoneOn (fun x => (w * γ x).re) U

theorem reversed (h : LocalProjection γ) :
    LocalProjection (fun x => γ (1-x)) := by
  intro t
  obtain ⟨U,ho,ht,w,hw,hm⟩ := h (1-t)
  refine ⟨(fun x => 1-x) ⁻¹' U,ho.preimage (continuous_const.sub continuous_id),
    ht,-w,neg_ne_zero.mpr hw,?_⟩
  intro x hx y hy hxy
  simp only [neg_mul,Complex.neg_re,neg_le_neg_iff]
  exact hm hy hx (sub_le_sub_left hxy 1)

/-- The radius is uniform although the projection may vary with
the arc. Periodicity returns its start to the compact unit interval. -/
theorem short_arc (hp : Function.Periodic γ 1) (h : LocalProjection γ) :
    ∃ η > (0:ℝ), ∀ a c : ℝ, c-a < η →
      ∃ w : ℂ, w ≠ 0 ∧ MonotoneOn (fun x => (w * γ x).re) (Icc a c) := by
  let cover := {U : Set ℝ | IsOpen U ∧ ∃ w : ℂ, w ≠ 0 ∧
    MonotoneOn (fun x => (w * γ x).re) U}
  have full : Icc (0:ℝ) 1 ⊆ ⋃₀ cover := by
    intro x _
    obtain ⟨U,ho,hx,hw⟩ := h x
    exact mem_sUnion.mpr ⟨U,⟨ho,hw⟩,hx⟩
  obtain ⟨η,hη,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_Icc
    (fun _ hU => hU.1) full
  refine ⟨η,hη,?_⟩
  intro a c ha
  obtain ⟨U,⟨_,w,hw,hU⟩,sub⟩ := small (Int.fract a)
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have incl (x) (hx : x ∈ Icc a c) : x - ⌊a⌋ ∈ U := by
    apply sub
    rw [mem_ball,Real.dist_eq,Int.fract,sub_sub_sub_cancel_right,
      abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) ha
  have per (x : ℝ) : γ (x - ⌊a⌋) = γ x :=
    by simpa using hp.sub_zsmul_eq (x := x) ⌊a⌋
  refine ⟨w,hw,?_⟩
  intro x hx y hy hxy
  simpa only [per] using hU (incl x hx) (incl y hy) (sub_le_sub_right hxy _)

end SquarePeg.ArcProjections
