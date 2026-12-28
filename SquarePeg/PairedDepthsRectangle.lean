import SquarePeg.PairedDepthsCrossing
import SquarePeg.MaskedFlux

/-!
# Exact circulation on a rectangular grid cell

The y coordinates need not have equal magnitudes. They avoid zero,
but the x coordinates may vanish. The principal argument of a
half-turn is π, which fixes the convention at a vertical edge.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real Grid AlignedIncidence

def jump (x : ℝ) : ℝ := if x < 0 then 2*π else 0
def correction (x y : ℝ) : ℝ := if y < 0 then jump x else 0

variable {a b : ℂ} {x u y v : ℝ}

theorem delta_from_arg (h : Complex.arg b - Complex.arg a ∈ Ioc (-π) π) :
    delta a b = Complex.arg b - Complex.arg a := by
  rw [delta,bearing,bearing,← Circle.exp_sub]
  exact Circle.arg_exp h.1 h.2

theorem upper_argument (h : 0 < a.im) : Complex.arg a ∈ Ioo 0 π := by
  have u := Complex.arg_nonneg_iff.mpr h.le
  refine ⟨u.lt_of_ne ?_,Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
  intro e
  have t := Complex.norm_mul_exp_arg_mul_I a
  rw [← e] at t
  have q := congrArg Complex.im t
  simp at q
  exact h.ne q

theorem same_half_delta (h : (a.im < 0 ∧ b.im < 0) ∨ (0 < a.im ∧ 0 < b.im)) :
    delta a b = Complex.arg b - Complex.arg a := by
  apply delta_from_arg
  rcases h with h|h
  · have aa := Complex.arg_neg_iff.mpr h.1
    have bb := Complex.arg_neg_iff.mpr h.2
    exact ⟨by linarith [Complex.neg_pi_lt_arg b],by linarith [Complex.neg_pi_lt_arg a]⟩
  obtain ⟨aa,ab⟩ := upper_argument h.1
  obtain ⟨ba,bb⟩ := upper_argument h.2
  exact ⟨by linarith,by linarith⟩

theorem horizontal_delta (hy : y ≠ 0) (x u : ℝ) :
    delta (coords x y) (coords u y) =
      Complex.arg (coords u y) - Complex.arg (coords x y) := by
  apply same_half_delta
  simp only [coords_im]
  rcases lt_or_gt_of_ne hy with l|r
  · exact Or.inl ⟨l,l⟩
  exact Or.inr ⟨r,r⟩

theorem left_half_delta (xneg : x < 0) (ys : y < 0) (vp : 0 < v) :
    delta (coords x y) (coords x v) =
      Complex.arg (coords x v) - Complex.arg (coords x y) - 2*π := by
  let a := coords x y
  let b := coords x v
  have aa : Complex.arg (-a) = Complex.arg a + π :=
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa [a] using ys)
  have bb : Complex.arg (-b) = Complex.arg b - π :=
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa [b] using vp)
  have l := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (-a).re by simpa [a] using xneg)))
  have r := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (-b).re by simpa [b] using xneg)))
  change delta a b = Complex.arg b - Complex.arg a - 2*π
  rw [delta,bearing,bearing,← Circle.exp_sub]
  have e : Circle.exp (Complex.arg b - Complex.arg a) =
      Circle.exp (Complex.arg b - Complex.arg a - 2*π) := by
    rw [Circle.exp_sub (Complex.arg b - Complex.arg a),Circle.exp_two_pi,div_one]
  rw [e]
  exact Circle.arg_exp (by linarith only [l.2,r.1,aa,bb]) (by linarith only [l.1,r.2,aa,bb])

theorem vertical_delta (hy : y ≠ 0) (hv : v ≠ 0) (ord : y ≤ v) (x : ℝ) :
    delta (coords x y) (coords x v) =
      Complex.arg (coords x v) - Complex.arg (coords x y) +
      correction x v - correction x y := by
  rcases lt_or_gt_of_ne hy with ys|yp
  · rcases lt_or_gt_of_ne hv with vs|vp
    · rw [same_half_delta (Or.inl ⟨by simpa using ys,by simpa using vs⟩)]
      simp [correction,ys,vs]
    rw [correction,if_neg (not_lt.mpr vp.le),correction,if_pos ys,add_zero]
    rcases lt_or_ge x 0 with xs|xp
    · rw [jump,if_pos xs]
      exact left_half_delta xs ys vp
    rw [jump,if_neg (not_lt.mpr xp),sub_zero]
    apply delta_from_arg
    have ba := (upper_argument (show 0 < (coords x v).im by simpa using vp)).1
    have an := Complex.arg_neg_iff.mpr (show (coords x y).im < 0 by simpa using ys)
    have b := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
      (show 0 ≤ (coords x v).re by simpa using xp))
    have a := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
      (show 0 ≤ (coords x y).re by simpa using xp))
    exact ⟨by linarith only [ba,an,pi_pos],by linarith only [a.1,b.2]⟩
  have vp := yp.trans_le ord
  rw [same_half_delta (Or.inr ⟨by simpa using yp,by simpa using vp⟩)]
  simp [correction,not_lt.mpr yp.le,not_lt.mpr vp.le]

theorem rectangle_curl (hy : y ≠ 0) (hv : v ≠ 0) (ord : y ≤ v) (x u : ℝ) :
    faceChange (coords x y) (coords u y) (coords x v) (coords u v) =
      (correction u v - correction x v) - (correction u y - correction x y) := by
  rw [faceChange,vertical_delta hy hv ord,vertical_delta hy hv ord,
    horizontal_delta hv,horizontal_delta hy]
  ring

end SquarePeg.ArcReturn.PairedDepths
end
