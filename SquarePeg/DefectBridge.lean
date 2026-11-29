import SquarePeg.GeometricContact

namespace SquarePeg

theorem contact_residual_lower (g : ℝ → ℝ) (b s e u v : ℝ)
    (he : 0 ≤ e) (hs : |s| ≤ e) (huv : u ≤ v)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|) :
    (1-e^2)*(v-u) ≤ v-u+g (b+s*v)-g (b+s*u) := by
  have h := hg (b+s*v) (b+s*u)
  rw [show b+s*v-(b+s*u)=s*(v-u) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr huv)] at h
  have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr huv)
  have h2 := mul_le_mul_of_nonneg_left h1 he
  nlinarith only [(abs_le.mp (h.trans h2)).1]

theorem defect_width_order (g : ℝ → ℝ) (b H s e w l : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hs : |s| ≤ e)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hw : w=H-g (b+s*w))
    (hd : H-l-g (b+s*l) ≤ 0) : w ≤ l := by
  by_contra! hn
  have h := contact_residual_lower g b s e l w he hs (le_of_lt hn) hg
  have hp : 0 < 1-e^2 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hh := mul_pos hp (sub_pos.mpr hn)
  linarith only [h,hh,hw,hd]

theorem defect_signed_ratio (g : ℝ → ℝ) (b H s t e w l k : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hs : |s| ≤ e) (ht : |t| ≤ e)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hw : w=H-g (b+s*w)) (hk : k=H-g (b+t*k))
    (hd : H-l-g (b+s*l) ≤ 0) (hl : 0 < l) :
    k ≤ l*(1+(e/(1-e^2))*|s-t|) := by
  have ho := defect_width_order g b H s e w l he he1 hs hg hw hd
  obtain ⟨m,hm,heq⟩ := geometric_signed_contact g b H w k s t e he hg hw hk
  have hms : |m*s| ≤ e^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hm hs (abs_nonneg _) he
  have hp : 0 ≤ 1+m*s := by
    have hh := (abs_le.mp hms).1
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hle := mul_le_mul_of_nonneg_right ho hp
  rw [heq] at hle
  exact signed_contact_ratio_bound k l m t s e he he1 hl hm ht hle

end SquarePeg
