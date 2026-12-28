import SquarePeg.PairedDepthsEarlierStationary

/-! # Opposite fixed-shift stationary signs between two inner angle sheets -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Set AlignedIncidence

variable {f g : ℝ → ℝ} {L s t h H y : ℝ}

private theorem angle_components {z : ℂ} {φ : ℝ} (hz : Circle.exp φ = bearing z) :
    z.re = ‖z‖ * cos φ ∧ z.im = ‖z‖ * sin φ := by
  have r := Exchange.radial z
  rw [← hz, Circle.coe_exp] at r
  have a := congrArg Complex.re r
  have b := congrArg Complex.im r
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at a b
  exact ⟨a.symm,b.symm⟩

private theorem sector_exclusion {z : ℂ} {φ : ℝ} (hz : Circle.exp φ = bearing z)
    (pos : 0 < z.re + z.im) :
    φ < southwest - π/2 ∨ southwest + π/2 < φ := by
  by_contra! neg
  have p := cos_nonneg_of_mem_Icc
    (show φ - southwest ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [neg.1],by linarith [neg.2]⟩)
  obtain ⟨a,b⟩ := angle_components hz
  rw [a,b,← mul_add] at pos
  have t := pos_of_mul_pos_right pos (norm_nonneg z)
  rw [cos_sub,southwest,cos_add_pi,sin_add_pi,cos_pi_div_four,sin_pi_div_four] at p
  linarith only [p,mul_pos t (show 0 < √2 by positivity)]

private theorem angle_ends {z : ℂ} {φ : ℝ} (nz : z ≠ 0)
    (hz : Circle.exp φ = bearing z) :
    (φ = southwest - π/2 → z.re + z.im = 0 ∧ z.re < 0) ∧
    (φ = southwest + π/2 → z.re + z.im = 0 ∧ 0 < z.re) := by
  obtain ⟨a,b⟩ := angle_components hz
  rw [a,b]
  have p : 0 < ‖z‖ := norm_pos_iff.mpr nz
  constructor <;> intro e <;> rw [e]
  · rw [cos_sub,sin_sub,cos_pi_div_two,sin_pi_div_two,southwest,
      cos_add_pi,sin_add_pi,cos_pi_div_four,sin_pi_div_four]
    exact ⟨by ring,by linarith only [mul_pos p (show 0 < √2 by positivity)]⟩
  rw [cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,southwest,
    cos_add_pi,sin_add_pi,cos_pi_div_four,sin_pi_div_four]
  exact ⟨by ring,by linarith only [mul_pos p (show 0 < √2 by positivity)]⟩

private theorem sum_inner_vector (f g : ℝ → ℝ) (s t y : ℝ) :
    (innerVector f g (s-y) (t-y)).re + (innerVector f g (s-y) (t-y)).im =
      earlierResidual f g s t y := by
  rw [inner_re,inner_im]
  unfold earlierResidual earlierHeight innerLeft outerLeft
  simp only [add_comm (g (t-y)) (f (s-y))]
  ring

theorem earlierResidual_stationary (hf : InCone f) (hg : InCone g)
    (dep : y < min s t) (z : earlierResidual f g s t y = 0) :
    let k := earlierHeight f g s t y
    FixedShiftStationary f g (t-s) (s-y+k) (t-y+k) k := by
  obtain ⟨l,r⟩ := lt_min_iff.mp dep
  have i := sub_pos.mpr l
  have j := sub_pos.mpr r
  exact ⟨by ring,add_pos (hf.2 _ i).1 (hg.2 _ j).1,
    lt_min (by linarith) (by linarith),sub_eq_zero.mp z,
    by simp only [add_sub_cancel_right]; rfl⟩

/-- Two retreats on opposite sides of the southwest lift have two
fixed-shift stationary points strictly between their inner marks.
The left changes at the two points have opposite signs. -/
theorem stationary_between_sheets (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (hs : s ≤ L) (ht : t ≤ L)
    (small : NonnegativeInner f g (s,t,h)) (large : NonnegativeInner f g (s,t,H))
    (order : h < H) (gap : H < f s + g t)
    (split : (w.angle (s-h,t-h) < southwest ∧ southwest < w.angle (s-H,t-H)) ∨
      (w.angle (s-H,t-H) < southwest ∧ southwest < w.angle (s-h,t-h))) :
    let stationary := fun y =>
      let k := earlierHeight f g s t y
      FixedShiftStationary f g (t-s) (s-y+k) (t-y+k) k
    let change := fun y =>
      let k := earlierHeight f g s t y
      leftChange f (s-y+k) (t-y+k) k
    (∃ u ∈ Ioo h H, stationary u ∧ change u < 0) ∧
    (∃ v ∈ Ioo h H, stationary v ∧ 0 < change v) := by
  let p := fun y : ℝ => (s-y,t-y)
  let V := fun y => innerVector f g (s-y) (t-y)
  let φ := fun y => w.angle (p y)
  have hp : 0 < h := small.pos
  have dep : H < min s t := large.depth
  have mem (y : ℝ) (hy : y ∈ Icc h H) : p y ∈ chart L := by
    obtain ⟨l,r⟩ := lt_min_iff.mp (hy.2.trans_lt dep)
    have yp := hp.trans_le hy.1
    exact ⟨⟨(sub_pos.mpr l).le,by dsimp [p]; linarith⟩,
      ⟨(sub_pos.mpr r).le,by dsimp [p]; linarith⟩,add_pos (sub_pos.mpr l) (sub_pos.mpr r)⟩
  have c : ContinuousOn φ (Icc h H) :=
    w.continuous.comp (show Continuous p by unfold p; fun_prop).continuousOn mem
  have ex (y : ℝ) (hy : y ∈ Icc h H) (e : f (s-y)+g (t-y) = y) :
      φ y < southwest - π/2 ∨ southwest + π/2 < φ y := by
    apply sector_exclusion (w.lift _ (mem y hy))
    change 0 < (V y).re + (V y).im
    unfold V
    rw [sum_inner_vector]
    simp only [earlierResidual,earlierHeight,e,sub_add_cancel]
    linarith [hy.2]
  have a := ex h (left_mem_Icc.mpr order.le) small.inner
  have b := ex H (right_mem_Icc.mpr order.le) large.inner
  have hit (θ : ℝ) (l : southwest - π/2 ≤ θ) (r : θ ≤ southwest + π/2) :
      ∃ y ∈ Ioo h H, φ y = θ := by
    have found : θ ∈ φ '' Icc h H := by
      change (φ h < southwest ∧ southwest < φ H) ∨
        (φ H < southwest ∧ southwest < φ h) at split
      rcases split with ⟨j,k⟩|⟨j,k⟩
      · apply intermediate_value_Icc order.le c
        exact ⟨by rcases a with e|e <;> linarith [pi_pos],
          by rcases b with e|e <;> linarith [pi_pos]⟩
      apply intermediate_value_Icc' order.le c
      exact ⟨by rcases b with e|e <;> linarith [pi_pos],
        by rcases a with e|e <;> linarith [pi_pos]⟩
    obtain ⟨y,hy,eq⟩ := found
    refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,eq⟩
    · rintro rfl
      rcases a with e|e <;> linarith
    rintro rfl
    rcases b with e|e <;> linarith
  have ord : southwest - π/2 ≤ southwest + π/2 := by linarith [pi_pos]
  obtain ⟨u,hu,eu⟩ := hit _ le_rfl ord
  obtain ⟨v,hv,ev⟩ := hit _ ord le_rfl
  have ends (y : ℝ) (hy : y ∈ Ioo h H) :=
    angle_ends (w.nonzero _ (mem y (Ioo_subset_Icc_self hy)))
      (w.lift _ (mem y (Ioo_subset_Icc_self hy)))
  have nu : (V u).re + (V u).im = 0 ∧ (V u).re < 0 := (ends u hu).1 eu
  have nv : (V v).re + (V v).im = 0 ∧ 0 < (V v).re := (ends v hv).2 ev
  unfold V at nu nv
  rw [sum_inner_vector] at nu nv
  exact ⟨⟨u,hu,earlierResidual_stationary hf hg (hu.2.trans dep) nu.1,
    by simpa only [innerVector,changes,coords_re] using nu.2⟩,
    ⟨v,hv,earlierResidual_stationary hf hg (hv.2.trans dep) nv.1,
      by simpa only [innerVector,changes,coords_re] using nv.2⟩⟩

end SquarePeg.ArcReturn.PairedDepths
