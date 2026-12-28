import SquarePeg.PairedDepthsRays
import SquarePeg.PairedDepthsRaySupport
import SquarePeg.MirrorVector

/-! # Avoiding a supporting point and the strict projection cone -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence
open scoped ComplexConjugate

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ} {d e : Circle}

private theorem shifted (d : Circle) (E O U V : ℂ) :
    depth d E (third U V) = depth d E U + height d O V - height d O U ∧
    depth d E (fourth U V) = depth d E V + height d O V - height d O U := by
  simp only [depth,height,third,fourth,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

theorem ray_cone (s : Setting γ ρ O) (r : Ray γ O d e) {z w : Circle}
    (up : 0 < height d O (γ z)) (down : height d O (γ w) < 0)
    (iu : 0 < ρ (third (γ z) (γ w))) (iv : 0 < ρ (fourth (γ z) (γ w))) :
    |height d O (γ z)| < depth d (γ e) (γ z) ∧
    |height d O (γ w)| < depth d (γ e) (γ w) := by
  have u := strict_support s r iu
  have v := strict_support s r iv
  rw [(shifted d (γ e) O _ _).1] at u
  rw [(shifted d (γ e) O _ _).2] at v
  rw [abs_of_pos up,abs_of_neg down]
  constructor <;> linarith

private theorem radial_height {X : ℂ} {α : ℝ}
    (h : Circle.exp α = bearing (X-O) / d) :
    height d O X = ‖X-O‖ * sin α := by
  have m := congrArg (fun z : Circle => (z:ℂ).im) h
  dsimp only at m
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,div_eq_mul_inv,Circle.coe_mul,
    Circle.coe_inv_eq_conj,mul_comm] at m
  rw [m,height,← Complex.im_ofReal_mul,mul_left_comm,Exchange.radial]

private theorem tip_projection (s : Setting γ ρ O) (r : Ray γ O d e)
    {z w : Circle} {θ : ℝ}
    (turn : Circle.exp θ = bearing (O-γ w) / bearing (O-γ z)) :
    (z = e → depth d (γ e) (third (γ z) (γ w)) = ‖γ w-O‖ * sin θ) ∧
    (w = e → depth d (γ e) (fourth (γ z) (γ w)) = ‖γ z-O‖ * sin θ) := by
  have flip (a : Circle) : bearing (O-γ a) = bearing (-1) * bearing (γ a-O) := by
    rw [← Mirror.bearing_mul (by simp) (sub_ne_zero.mpr
      (show γ a ≠ O from fun h => s.inside.ne' ((s.bd _).mpr ⟨a,h⟩))),neg_one_mul,neg_sub]
  rw [flip,flip,mul_div_mul_left_eq_div] at turn
  have zero : depth d (γ e) (γ e) = 0 := by simp [depth]
  constructor
  · rintro rfl
    rw [r.points] at turn
    rw [(shifted d _ O _ _).1,zero,tip_height s r,radial_height turn,zero_add,sub_zero]
  · rintro rfl
    have inv : Circle.exp (-θ) = bearing (γ z-O) / d := by
      rw [Circle.exp_neg,turn,r.points,inv_div]
    rw [(shifted d _ O _ _).2,zero,tip_height s r,radial_height inv,sin_neg]
    ring

theorem ray_avoid (s : Setting γ ρ O) (r : Ray γ O d e) {z w : Circle} {θ : ℝ}
    (a : θ ∈ Icc π (2*π))
    (turn : Circle.exp θ = bearing (O-γ w) / bearing (O-γ z))
    (iu : 0 < ρ (third (γ z) (γ w))) (iv : 0 < ρ (fourth (γ z) (γ w))) :
    z ≠ e ∧ w ≠ e := by
  have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr a.1)
    (show θ-π ≤ π by linarith [a.2])
  rw [sin_sub_pi,neg_nonneg] at h
  have u := strict_support s r iu
  have v := strict_support s r iv
  constructor
  · intro eq
    rw [(tip_projection s r turn).1 eq] at u
    exact u.not_le (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h)
  · intro eq
    rw [(tip_projection s r turn).2 eq] at v
    exact v.not_le (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h)

theorem ray_avoid_closed (s : Setting γ ρ O) (r : Ray γ O d e) {z w : Circle} {θ : ℝ}
    (a : θ ∈ Ioo π (2*π))
    (turn : Circle.exp θ = bearing (O-γ w) / bearing (O-γ z))
    (iu : 0 ≤ ρ (third (γ z) (γ w))) (iv : 0 ≤ ρ (fourth (γ z) (γ w))) :
    z ≠ e ∧ w ≠ e := by
  have support (X) (p : 0 ≤ ρ X) : 0 ≤ depth d (γ e) X := by
    rcases p.eq_or_lt with h|h
    · obtain ⟨b,rfl⟩ := (s.bd _).mp h.symm
      exact r.support b
    exact (strict_support s r h).le
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr a.1)
    (show θ-π < π by linarith [a.2])
  rw [sin_sub_pi,neg_pos] at h
  have pos (b : Circle) : 0 < ‖γ b-O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun eq => s.inside.ne' ((s.bd _).mpr ⟨b,eq⟩)))
  have u := support _ iu
  have v := support _ iv
  constructor
  · intro eq
    rw [(tip_projection s r turn).1 eq] at u
    exact u.not_lt (mul_neg_of_pos_of_neg (pos w) h)
  · intro eq
    rw [(tip_projection s r turn).2 eq] at v
    exact v.not_lt (mul_neg_of_pos_of_neg (pos z) h)

end SquarePeg.ArcReturn.PairedDepths.Localization
end
