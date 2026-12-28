import SquarePeg.PairedDepthsOutgoing
import SquarePeg.PairedDepthsProfileClamp

/-!
# Local restrictions on each arm of an active outer chart

Testing one arm requires no regularity beyond the continuous cone
hypotheses on the other. The two sets of witnesses are independent.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g : ℝ → ℝ} {L S : ℝ}

/-- Four obstructions on every neighborhood of the tip. The last
comparison uses actual values of the height divided by the depth. -/
structure ArmOscillation (f : ℝ → ℝ) (S : ℝ) : Prop where
  steep : ∃ u ∈ Icc 0 S, ∃ v ∈ Icc 0 S, |u-v| < |f u - f v|
  rise : ∃ u ∈ Icc 0 S, ∃ v ∈ Icc 0 S, u < v ∧ 2/3*(v-u) < f v - f u
  low : ∃ y s, 0 < y ∧ y < s ∧ s ≤ S ∧
    23/100*(s-y) < f s-f y ∧ f y ≤ 251/500*f s
  ratios : ∃ u ∈ Ioc 0 S, ∃ v ∈ Ioc 0 S, f u/u < 27/50*(f v/v)

theorem ratio_spread (hf : InCone f) (sp : 0 < S)
    (no : ¬ ArmTest (clampProfile f S)) :
    ∃ u ∈ Ioc 0 S, ∃ v ∈ Ioc 0 S, f u/u < 27/50*(f v/v) := by
  by_contra! n
  let B := (fun z => f z/z) '' Ioc 0 S
  have ub : BddAbove B := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (div_le_iff₀ hz.1).mpr (by simpa using (hf.2 z hz.1).2.le)
  have hit : f S/S ∈ B := ⟨S,⟨sp,le_rfl⟩,rfl⟩
  have bp : 0 < sSup B := (div_pos (hf.2 S sp).1 sp).trans_le (le_csSup ub hit)
  apply no
  refine Or.inr (Or.inr ⟨27/50*sSup B,sSup B,S,by positivity,le_rfl,sp,?_,?_⟩)
  · intro z hz
    rw [clampProfile,min_eq_left hz.2]
    have c : sSup B ≤ (f z/z)/(27/50) := by
      apply csSup_le ⟨_,hit⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 27/50)).mpr
        (by rw [mul_comm]; exact n z hz v hv)
    exact ⟨(le_div_iff₀ hz.1).mp (by linarith only [(le_div_iff₀
      (by norm_num : (0:ℝ) < 27/50)).mp c]),
      (div_le_iff₀ hz.1).mp (le_csSup ub ⟨z,hz,rfl⟩)⟩
  intro z hz
  rw [clampProfile,clampProfile,min_eq_right hz,min_self]

theorem arm_oscillation (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) (sp : 0 < S) : ArmOscillation f S := by
  have c := clampProfile_cont S cf
  have d := clampProfile_cont S cg
  obtain ⟨F,e⟩ := profile_primitive c
  obtain ⟨G,j⟩ := profile_primitive d
  have no := no_arm_test (w.clampOuter hf hg sp) (clampProfile_cone hf sp)
    (clampProfile_cone hg sp) c d e j (lt_min lp sp)
  refine ⟨?_,?_,?_,ratio_spread hf sp no⟩
  · by_contra! n
    exact no (Or.inl (clampProfile_lip hf sp n))
  · by_contra! n
    apply no
    refine Or.inr (Or.inl (clampProfile_rise hf sp ?_))
    intro u hu v hv huv
    rcases huv.eq_or_lt with rfl|lt
    · simp
    exact n u hu v hv lt
  obtain ⟨P,hp⟩ := profile_primitive cf
  obtain ⟨Q,hq⟩ := profile_primitive cg
  have low := no_height_test w hf hg cf cg hp hq lp sp
  unfold HeightTest at low
  push_neg at low
  exact low

theorem both_arms_oscillate (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) : ∀ S > 0, ArmOscillation f S ∧ ArmOscillation g S :=
  fun _ sp => ⟨arm_oscillation w hf hg cf cg lp sp,
    arm_oscillation w.swapOuter hg hf cg cf lp sp⟩

end SquarePeg.ArcReturn.PairedDepths
end
