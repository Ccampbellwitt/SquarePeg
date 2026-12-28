import SquarePeg.PairedDepthsReduction

/-! Algebra of several stationary shifts at the same two depths. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g : ℝ → ℝ} {t x D E : ℝ}

theorem shift_gap_sum (d : armShift f t x D = 0) (g : ℝ → ℝ) :
    axisGap f g t x D + endGap f g t x D = D + g t - g x := by
  unfold axisGap endGap
  unfold armShift at d
  linarith

theorem stationary_order (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    (a : armShift f t x D = 0) (b : armShift f t x E = 0)
    (h : D < E) (g : ℝ → ℝ) :
    axisGap f g t x D ≤ axisGap f g t x E ∧
    endGap f g t x D ≤ endGap f g t x E := by
  have l := lip (t-D) (t-E)
  have r := lip (x-D) (x-E)
  rw [abs_of_nonneg (show 0 ≤ t-D-(t-E) by linarith),abs_le] at l
  rw [abs_of_nonneg (show 0 ≤ x-D-(x-E) by linarith),abs_le] at r
  unfold axisGap endGap
  unfold armShift at a b
  constructor <;> linarith [l.1,r.2]

theorem averaged_shift {ι : Type*} (I : Finset ι) (d w : ι → ℝ)
    (norm : ∑ i ∈ I, w i = 1)
    (stationary : ∀ i ∈ I, armShift f t x (d i) = 0)
    (u : ∑ i ∈ I, w i * axisGap f g t x (d i) = 0)
    (v : ∑ i ∈ I, w i * endGap f g t x (d i) = 0) :
    (∑ i ∈ I, w i * d i) = g x - g t := by
  calc
    _ = ∑ i ∈ I, (w i * axisGap f g t x (d i) +
            w i * endGap f g t x (d i) + w i * (g x - g t)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have e := shift_gap_sum (stationary i hi) g
        linarith only [congrArg (fun z => w i * z) e]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,u,v,
                    ← Finset.sum_mul,norm]; ring

theorem mixed_heights {ι : Type*} (I : Finset ι) (d w : ι → ℝ)
    (norm : ∑ i ∈ I, w i = 1)
    (u : ∑ i ∈ I, w i * axisGap f g t x (d i) = 0)
    (v : ∑ i ∈ I, w i * endGap f g t x (d i) = 0) :
    (∑ i ∈ I, w i * f (t-d i)) = t-x-g t ∧
    (∑ i ∈ I, w i * f (x-d i)) = t-x-g x := by
  unfold axisGap at u
  unfold endGap at v
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at u v
  have m (z : ℝ) : (∑ i ∈ I, w i * z) = z := by rw [← Finset.sum_mul,norm,one_mul]
  rw [m (g t),m t,m x] at u
  rw [m t,m x,m (g x)] at v
  constructor <;> linarith

end SquarePeg.ArcReturn.PairedDepths
