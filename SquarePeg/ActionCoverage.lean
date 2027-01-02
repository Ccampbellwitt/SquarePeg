import SquarePeg.ActionCut
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Positive measure of parameters with genuine contacts

A continuous function drops between the two ends of an interval.
Every intermediate level has a last visit. The function cannot
increase weakly just to the right of such a visit. A Lipschitz bound
turns coverage of levels into a lower bound in Lebesgue measure.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set MeasureTheory
open scoped NNReal ENNReal

variable {a b : ℝ} {f : ℝ → ℝ} {S : Set ℝ} {K : ℝ≥0}

def RisesOff (f : ℝ → ℝ) (S : Set ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, x < b → x ∉ S → ∃ y ∈ Icc a b, x < y ∧ f x ≤ f y

theorem RisesOff.covers (h : RisesOff f S a b) (ab : a ≤ b)
    (c : ContinuousOn f (Icc a b)) : Ioo (f b) (f a) ⊆ f '' (S ∩ Icc a b) := by
  classical
  intro v hv
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' ab c
    (show v ∈ Icc (f b) (f a) from ⟨hv.1.le,hv.2.le⟩)
  have compact : IsCompact (Icc a b ∩ f ⁻¹' {v}) :=
    isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨x,⟨hx,w⟩,last⟩ := compact.exists_isGreatest
    ⟨t,ht,show f t = v from e⟩
  change f x = v at w
  refine ⟨x,⟨?_,hx⟩,w⟩
  by_contra n
  have xb : x < b := lt_of_le_of_ne hx.2 (by
    rintro rfl
    exact hv.1.ne w)
  obtain ⟨y,hy,xy,k⟩ := h x hx xb n
  obtain ⟨z,hz,u⟩ := intermediate_value_Icc' hy.2 (c.mono (Icc_subset_Icc hy.1 le_rfl))
    (show v ∈ Icc (f b) (f y) from ⟨hv.1.le,w ▸ k⟩)
  have zx : z ≤ x := last (show z ∈ Icc a b ∩ f ⁻¹' {v} from
    ⟨⟨hy.1.trans hz.1,hz.2⟩,u⟩)
  exact (not_le_of_gt xy) (hz.1.trans zx)

theorem RisesOff.volume_bound (h : RisesOff f S a b) (ab : a ≤ b)
    (c : LipschitzOnWith K f (Icc a b)) :
    ENNReal.ofReal (f a - f b) ≤ K * volume (S ∩ Icc a b) := by
  have k := (c.mono (inter_subset_right (s := S))).hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at k
  rw [← Real.volume_Ioo]
  exact le_trans (measure_mono (h.covers ab c.continuousOn)) k

theorem RisesOff.positive (h : RisesOff f S a b) (ab : a ≤ b)
    (c : LipschitzOnWith K f (Icc a b)) (d : f b < f a) :
    0 < volume (S ∩ Icc a b) := by
  have p := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr d))
    (h.volume_bound ab c)
  by_contra! n
  rw [le_zero_iff.mp n, mul_zero] at p
  exact lt_irrefl _ p

end SquarePeg.PegScale
