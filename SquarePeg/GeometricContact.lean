import SquarePeg.BVPotential
import SquarePeg.SignedContact

namespace SquarePeg

theorem bounded_secant (g : ℝ → ℝ) (x y e : ℝ)
    (he : 0 ≤ e)
    (hg : ∀ a b, |g a-g b| ≤ e*|a-b|) :
    ∃ m : ℝ, |m| ≤ e ∧ g x-g y=m*(x-y) := by
  by_cases h : x=y
  · subst y
    exact ⟨0, by simpa using he, by simp⟩
  · have hd : x-y ≠ 0 := sub_ne_zero.mpr h
    refine ⟨(g x-g y)/(x-y), ?_, (div_mul_cancel₀ _ hd).symm⟩
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hd)).2 (hg x y)

theorem geometric_signed_contact (g : ℝ → ℝ) (a H w v s t e : ℝ)
    (he : 0 ≤ e)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hw : w=H-g (a+s*w)) (hv : v=H-g (a+t*v)) :
    ∃ m : ℝ, |m| ≤ e ∧ w*(1+m*s)=v*(1+m*t) := by
  obtain ⟨m,hm,hsec⟩ := bounded_secant g (a+t*v) (a+s*w) e he hg
  refine ⟨m,hm,?_⟩
  apply signed_contact_cross
  nlinarith only [hw,hv,hsec]

theorem contact_parameter_stability (f g L : ℝ → ℝ) (p q a b : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : q*p < 1)
    (hf : ∀ x y, |f x-f y| ≤ p*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ q*|x-y|)
    (hL : ∀ x, contactOperator f g x (L x)=L x) :
    (1-q*p)*|L a-L b| ≤ (p+q*(1+2*p))*|a-b| := by
  apply contact_fixed_point_stability (contactOperator f g a) (contactOperator f g b)
    (L a) (L b) (q*p) _ hc (hL a) (hL b)
  · exact contactOperator_bound f g a (L a) (L b) p q hq hf hg
  · unfold contactOperator
    let X := a+f (a+L b)-f a
    let Y := b+f (b+L b)-f b
    change |f a-g X-(f b-g Y)| ≤ _
    have h1 := hf a b
    have h2 := hf (a+L b) (b+L b)
    rw [show a+L b-(b+L b)=a-b by ring] at h2
    have h3 : |X-Y| ≤ (1+2*p)*|a-b| := by
      have heq : X-Y=(a-b)+(f (a+L b)-f (b+L b))-(f a-f b) := by dsimp [X,Y]; ring
      rw [heq]
      have h4 := abs_sub ((a-b)+(f (a+L b)-f (b+L b))) (f a-f b)
      have h5 := abs_add (a-b) (f (a+L b)-f (b+L b))
      nlinarith only [h1,h2,h4,h5]
    have h4 := hg X Y
    have h5 := mul_le_mul_of_nonneg_left h3 hq
    have h6 := abs_sub (f a-f b) (g X-g Y)
    rw [show f a-g X-(f b-g Y)=(f a-f b)-(g X-g Y) by ring]
    nlinarith only [h1,h4,h5,h6]

end SquarePeg
