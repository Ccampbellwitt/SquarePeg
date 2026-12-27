import SquarePeg.SectorLimit

/-!
# Tests on radial heights at a tip of two graphs

One sufficiently large lower bound or two smaller lower bounds
suffice. There is a separate criterion when the ratio on a single
arm tends to a finite positive limit, however small.
-/

noncomputable section
namespace SquarePeg.SectorTests
open Set Real Exchange ChartBundle SectorTip SectorLimit SectorAlgebra LocalizedSweep

variable {γ : ℝ → ℂ} {t r l U V : ℝ} {w : ℂ}

/-- The bound coming from two simultaneous height estimates. -/
def joint : ℝ := (5 * √5 - 11) / 2

theorem joint_range : 0 < joint ∧ joint < 1/10 := by
  have a := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
  have x := Real.sqrt_nonneg (5:ℝ)
  unfold joint
  constructor <;> nlinarith

theorem diagonal (hu : U ∈ Icc (0:ℝ) 1) (hv : V ∈ Icc (0:ℝ) 1)
    (hvu : V ≤ U) (h : Bound U V l) : l ≤ joint := by
  have sq := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
  have e : joint * (1+U)^2 - U*(1-U)^2 =
      (U - (√5-2))^2 * ((1+√5)/2-U) := by
    unfold joint
    linear_combination ((4*U - √5 + 3)/2) * sq
  have hj : 1 < √5 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have hn : 0 ≤ joint * (1+U)^2 - U*(1-U)^2 := e.symm ▸
    mul_nonneg (sq_nonneg _) (show 0 ≤ (1+√5)/2-U by linarith [hu.2])
  have hcoef : 0 ≤ 1 - U + U^2 - joint := by
    linarith only [sq_nonneg (U - 1/2),joint_range.2]
  have hs := mul_nonneg (sub_nonneg.mpr hvu) hcoef
  have pos : 0 < 1 + U + V + U^2 := by linarith only [hu.1,hv.1,sq_nonneg U]
  unfold Bound at h
  apply (mul_le_mul_iff_of_pos_right pos).mp
  linarith only [hs,hn,h]

theorem both (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4)
    (hl : l ∈ Icc (0:ℝ) 1) (a : Above γ t r w l) (b : Below γ t r w l) : l ≤ joint := by
  obtain ⟨U,hu,V,hv,f,j⟩ := bounds D hn st g hr hl hl a b
  rcases le_total V U with e|e
  · exact diagonal hu hv e f
  · exact diagonal hv hu e j


theorem oscillation {H : ℝ} (hu : U ∈ Icc (0:ℝ) 1) (hv : V ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (h : Bound U V l) (hh : V ≤ H) : l * (1+H) ≤ H := by
  have e := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl.2)
  have f := mul_nonneg (sq_nonneg U) (sub_nonneg.mpr hv.2)
  have j := mul_nonneg hl.1 (add_nonneg hu.1 (sq_nonneg U))
  unfold Bound at h
  linarith only [h,e,f,j,mul_nonneg hu.1 hv.1]

private theorem le_inf {S : Set ℝ} (hS : S.Nonempty) (hs : S ⊆ Icc (0:ℝ) 1) :
    sInf S ∈ Icc (0:ℝ) 1 :=
  closure_minimal hs isClosed_Icc (csInf_mem_closure hS ⟨0,fun _ h => (hs h).1⟩)

/-- A narrow radial interval is an obstruction even if its endpoints
are small. No regularity of the other arm is required. -/
theorem narrow (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4)
    {H : ℝ} (hl : l ∈ Icc (0:ℝ) 1)
    (e : (Above γ t r w l ∧ H ∈ Upper γ t w) ∨
      (Below γ t r w l ∧ H ∈ Lower γ t w)) :
    l * (1+H) ≤ H := by
  obtain ⟨ha,hb⟩ := SectorLimit.nonempty D hn st g hr
  have ua : Upper γ t w ⊆ Icc (0:ℝ) 1 := fun _ h => h.1
  have ub : Lower γ t w ⊆ Icc (0:ℝ) 1 := fun _ h => h.1
  rcases e with ⟨a,hH⟩|⟨b,hH⟩
  · exact oscillation (le_inf hb ub) (le_inf ha ua) hl
      (SectorBounds.bound hb ha ub ua hl (control_right D hn st g hr a))
      (csInf_le ⟨0,fun _ h => (ua h).1⟩ hH)
  · exact oscillation (le_inf ha ua) (le_inf hb ub) hl
      (SectorBounds.bound ha hb ua ub hl (control_left D hn st g hr b))
      (csInf_le ⟨0,fun _ h => (ub h).1⟩ hH)

def Obstruction (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Prop :=
  ∃ l ∈ Icc (0:ℝ) 1,
    (2/11 < l ∧ (Above γ t r w l ∨ Below γ t r w l)) ∨
    (joint < l ∧ Above γ t r w l ∧ Below γ t r w l) ∨
    ∃ H : ℝ, H < l * (1+H) ∧
      ((Above γ t r w l ∧ H ∈ Upper γ t w) ∨
       (Below γ t r w l ∧ H ∈ Lower γ t w))

theorem exclude (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) (h : Obstruction γ t r w) :
    False := by
  obtain ⟨l,hl,h⟩ := h
  rcases h with ⟨f,a⟩|⟨f,a,b⟩|⟨H,f,a⟩
  · exact f.not_le (SectorLimit.threshold D hn st g hr hl a)
  · exact f.not_le (both D hn st g hr hl a b)
  · exact f.not_le (narrow D hn st g hr hl a)

end SquarePeg.SectorTests
end
