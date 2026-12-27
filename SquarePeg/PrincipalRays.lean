import SquarePeg.CornerShape
import SquarePeg.RayGeometry
import SquarePeg.ShortRectangles

/-!
# Principal rhombi and principal long-side rectangles

From the origin in the shape plane, the two open segments ending at
the omitted points select the two principal rhombus angles. The
negative real ray selects a long-side rectangle. Both integer offsets
stay zero on every continuum selected here.
-/

noncomputable section
namespace SquarePeg.PrincipalRays
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner CornerShape
  GapContinuation CrossingMask AlignedIncidence GapSlice BandLocalization ShortRectangles
open scoped unitInterval

variable {γ : ℝ → ℂ} {q : Four} {u : ℝ} {b : I → ℝ} {l : ℝ} {w : I × Four → ℂ}

def selected (D : ChartData γ) (q : Four) : Prop := labels D q = (0,0)

def OrderedRhombus (D : ChartData γ) (u : ℝ) (q : Four) : Prop :=
  selected D q ∧ ‖side (rot q)‖ = ‖side q‖ ∧
    meanLift D q ∈ Ioo (0:ℝ) (1/2) ∧ (1/4-u) * imbalance q > 0

def OrderedRectangle (D : ChartData γ) (q : Four) : Prop :=
  selected D q ∧ Long q ∧ Quarters D q

theorem crossing (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cw : Continuous w) (uw : ∀ p, ‖w p‖ = 1) :
    Crosses {p ∈ fieldRoots γ b (corner D) w | selected D p.2} :=
  zero_pair D cb hb (continuous_corner D) (fun _ ho _ _ => corner_rot D ho)
    (fun _ ho hm _ => corner_ne D hn ho hm) cw uw

/-- The moving direction points from the actual shape toward the pole. -/
theorem field (D : ChartData γ) (hu : u = 0 ∨ u = 1/2) (hl : 0 < l) :
    ∃ a : Four → ℝ, Continuous a ∧ ∀ q ∈ band γ l,
      (Circle.exp (a q) : ℂ) = (bearing (corner D q - pole u) : ℂ) := by
  have ho : ∀ q ∈ band γ l, Ordered γ q := by
    rintro p ⟨β,hβ,hp⟩
    exact ordered_root D (interior_of_band hl hβ) hp
  obtain ⟨a,ca,ea⟩ := lift_pole D (compact_band D l) ho hu
  exact ⟨a,ca,fun q hq => congrArg (fun z : Circle => (z:ℂ)) (ea q hq)⟩

theorem rhombus_of_ray (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (ho : Ordered γ q) (hm : Midpoint q) (hz : selected D q)
    (hu : u = 0 ∨ u = 1/2)
    (e : corner D q = (‖corner D q‖:ℂ) * -(bearing (corner D q - pole u) : ℂ)) :
    OrderedRhombus D u q := by
  obtain ⟨s,hs,h⟩ := RayGeometry.between (corner_ne D hn ho hm) (avoids D ho hu) e
  have ep : prodDiff q = 0 := by
    simpa [corner,pole] using congrArg Complex.re h
  have ea : meanLift D q - 1/4 = s * (u-1/4) := by
    simpa [corner,pole] using congrArg Complex.im h
  have ht : meanLift D q ∈ Ioo (0:ℝ) (1/2) := by
    rcases hu with he|he <;> rw [he] at ea <;> constructor <;> linarith only [ea,hs.1,hs.2]
  refine ⟨hz,equal_sides hm ep,ht,?_⟩
  obtain ⟨h₀,h₁⟩ := imbalance_sign D ho hm hz ht
  rcases hu with rfl|hu
  · exact mul_pos (by norm_num) (h₀.mpr (by linarith only [hs.1,ea]))
  rw [hu] at ea ⊢
  exact mul_pos_of_neg_of_neg (by norm_num) (h₁.mpr (by linarith only [hs.1,ea]))

theorem rectangle_of_ray (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (ho : Ordered γ q) (hm : Midpoint q) (hz : selected D q)
    (e : corner D q = (‖corner D q‖:ℂ) * -1) : OrderedRectangle D q := by
  have hx := norm_pos_iff.mpr (corner_ne D hn ho hm)
  have hd : prodDiff q = -‖corner D q‖ := by
    simpa [corner] using congrArg Complex.re e
  have he : meanLift D q - 1/4 = 0 := by
    simpa [corner] using congrArg Complex.im e
  have ht := sub_eq_zero.mp he
  exact ⟨hz,⟨imbalance_zero_of_mean_quarter D ho hm ht,
    by rw [← prodDiff_eq_dot hm,hd]; exact neg_neg_of_pos hx⟩,
    quarters_of_labels D ho hz ((meanLift_eq_turn D hz).symm.trans ht)⟩

/-- Each of the two open principal angular intervals separately
carries a continuum along any prescribed spacing path. -/
theorem rhombi (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (hu : u = 0 ∨ u = 1/2) :
    Crosses {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ OrderedRhombus D u p.2} := by
  obtain ⟨l,hl,h⟩ := compact_spacing cb hb
  obtain ⟨a,ca,ha⟩ := field D hu hl
  let z : I × Four → ℂ := fun p => -(Circle.exp (a p.2) : ℂ)
  have cz : Continuous z :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (ca.comp continuous_snd))).neg
  obtain ⟨S,hS,cs,ks,cover⟩ := crossing D hn cb hb cz (by simp [z])
  refine ⟨S,?_,cs,ks,cover⟩
  intro p hp
  obtain ⟨⟨hq,e⟩,hz⟩ := hS hp
  refine ⟨hq,rhombus_of_ray D hn (ordered_root D (hb p.1) hq) hq.1 hz hu ?_⟩
  unfold z at e
  rwa [ha _ ⟨_,h p.1,hq⟩] at e

theorem rectangles (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) :
    Crosses {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ OrderedRectangle D p.2} := by
  obtain ⟨S,hS,cs,ks,cover⟩ := crossing D hn cb hb
    (w := fun _ => -1) continuous_const (by simp)
  refine ⟨S,?_,cs,ks,cover⟩
  intro p hp
  obtain ⟨⟨hq,e⟩,hz⟩ := hS hp
  exact ⟨hq,rectangle_of_ray D hn (ordered_root D (hb p.1) hq) hq.1 hz e⟩

end SquarePeg.PrincipalRays
end
