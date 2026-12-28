import SquarePeg.PairedDepthsTip
import SquarePeg.PairedDepthsSouthSum

/-! # Exact cancellation of principal-argument jumps on a closed row -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real Filter Topology AlignedIncidence

variable {V W X : ℝ → ℂ} {a : ℝ} {I : Set ℝ}

private theorem slit_if {z : ℂ} (nz : z ≠ 0)
    (avoid : z.re < 0 → z.im = 0 → False) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases j : z.im = 0
  · exact Or.inl (lt_of_le_of_ne (not_lt.mp (fun l => avoid l j))
      (fun e => nz (Complex.ext e.symm j)))
  exact Or.inr j

/-- On the left half-plane the jumps cancel even when a value is exactly
on the cut. The strict comparison is made on a relative neighborhood. -/
theorem arg_sub_cont (cv : Continuous V) (cw : Continuous W)
    (lv : (V a).re < 0) (lw : (W a).re < 0) (ha : a ∈ I)
    (same : ∀ᶠ u in 𝓝[I] a, (V u).im < 0 ↔ (W u).im < 0) :
    ContinuousWithinAt (fun u => Complex.arg (V u) - Complex.arg (W u)) I a := by
  have v := Complex.continuous_re.comp cv
  have w := Complex.continuous_re.comp cw
  have eq : (fun u => Complex.arg (V u) - Complex.arg (W u)) =ᶠ[𝓝[I] a]
      (fun u => Complex.arg (-V u) - Complex.arg (-W u)) := by
    filter_upwards [same,(v.continuousAt.eventually (gt_mem_nhds lv)).filter_mono
      nhdsWithin_le_nhds,(w.continuousAt.eventually (gt_mem_nhds lw)).filter_mono
      nhdsWithin_le_nhds] with u h l r
    have j : jump (V u).im = jump (W u).im := by simp only [jump,h]
    change (V u).re < 0 at l
    change (W u).re < 0 at r
    linarith only [left_correction l,left_correction r,j]
  have nx : -V a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (by simpa using lv))
  have ny : -W a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (by simpa using lw))
  have cx := (Complex.continuousAt_arg nx).comp (f := fun u => -V u) cv.neg.continuousAt
  have cy := (Complex.continuousAt_arg ny).comp (f := fun u => -W u) cw.neg.continuousAt
  exact (cx.sub cy).continuousWithinAt.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin ha)

theorem arg_split_cont (cv : Continuous V) (cw : Continuous W) (cx : Continuous X)
    (nv : V a ≠ 0) (nw : W a ≠ 0) (nx : X a ≠ 0) (ha : a ∈ I)
    (ord : (V a).re ≤ (X a).re) (im : ∀ u, (X u).im = (V u).im)
    (contact : (W a).re < 0 → (W a).im = 0 →
      (V a).re < 0 ∧ (V a).im = 0 ∧ 0 < (X a).re ∧
      ∀ᶠ u in 𝓝[I] a, (V u).im < 0 ↔ (W u).im < 0)
    (trueHit : (V a).re < 0 → (V a).im = 0 → 0 < (X a).re →
      (W a).re < 0 ∧ (W a).im = 0) :
    ContinuousWithinAt (fun u => Complex.arg (V u) - Complex.arg (W u) -
      Complex.arg (X u)) I a := by
  have arg {Y : ℝ → ℂ} (c : Continuous Y) (h : Y a ∈ Complex.slitPlane) :
      ContinuousWithinAt (fun u => Complex.arg (Y u)) I a :=
    ((Complex.continuousAt_arg h).comp (f := Y) c.continuousAt).continuousWithinAt
  by_cases k : (V a).re < 0 ∧ (V a).im = 0
  · have j : (X a).im = 0 := (im a).trans k.2
    rcases lt_or_gt_of_ne (show (X a).re ≠ 0 from fun e => nx (Complex.ext e j)) with l|r
    · have sw := slit_if nw (fun b c => not_le.mpr l (contact b c).2.2.1.le)
      have e := arg_sub_cont cv cx k.1 l ha (Eventually.of_forall fun t => by rw [im])
      simp only [sub_right_comm (Complex.arg (V _)) (Complex.arg (W _))]
      exact e.sub (arg cw sw)
    obtain ⟨b,c⟩ := trueHit k.1 k.2 r
    exact (arg_sub_cont cv cw k.1 b ha (contact b c).2.2.2).sub
      (arg cx (Complex.mem_slitPlane_iff.mpr (.inl r)))
  have sv := slit_if nv (fun l e => k ⟨l,e⟩)
  have sw := slit_if nw (fun l e => k ⟨(contact l e).1,(contact l e).2.1⟩)
  have sx := slit_if nx (fun l e => k ⟨ord.trans_lt l,(im a).symm.trans e⟩)
  exact ((arg cv sv).sub (arg cw sw)).sub (arg cx sx)

end SquarePeg.ArcReturn.PairedDepths.Localization
end
