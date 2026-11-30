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


namespace SquarePeg

/-- Uniform perturbations of a half-Lipschitz graph at two evaluation points. -/
theorem contact_cross_graph_bound (f F : ℝ → ℝ) (x y d : ℝ)
    (hf : ∀ u v, |f u-f v| ≤ |u-v|/2)
    (hclose : ∀ u, |f u-F u| ≤ d) :
    |f x-F y| ≤ |x-y|/2+d := by
  have h := abs_add (f x-f y) (f y-F y)
  rw [show f x-f y+(f y-F y)=f x-F y by ring] at h
  linarith only [h,hf x y,hclose y]

/-- Contact widths are stable under uniform graph perturbations.
The second pair need only have an exact contact at the same base point. -/
theorem contact_graph_perturbation (f g F G : ℝ → ℝ) (a l k d : ℝ)
    (hf : ∀ x y, |f x-f y| ≤ |x-y|/2)
    (hg : ∀ x y, |g x-g y| ≤ |x-y|/2)
    (hF : ∀ x, |f x-F x| ≤ d)
    (hG : ∀ x, |g x-G x| ≤ d)
    (hl : contactOperator f g a l=l)
    (hk : contactOperator F G a k=k) :
    |l-k| ≤ 4*d := by
  have hf' : ∀ x y, |f x-f y| ≤ (1/2:ℝ)*|x-y| := by
    intro x y
    linarith only [hf x y]
  have hg' : ∀ x y, |g x-g y| ≤ (1/2:ℝ)*|x-y| := by
    intro x y
    linarith only [hg x y]
  have hLip := contactOperator_bound f g a l k (1/2) (1/2)
    (by norm_num) hf' hg'
  have hLip' : |contactOperator f g a l-contactOperator f g a k| ≤
      (1/4:ℝ)*|l-k| := by linarith only [hLip]
  have hparam : |contactOperator f g a k-contactOperator F G a k| ≤ 3*d := by
    let x := a+f (a+k)-f a
    let y := a+F (a+k)-F a
    have hxy : |x-y| ≤ 2*d := by
      have ht := abs_sub (f (a+k)-F (a+k)) (f a-F a)
      dsimp [x,y]
      rw [show a+f (a+k)-f a-(a+F (a+k)-F a)=
        (f (a+k)-F (a+k))-(f a-F a) by ring]
      linarith only [ht,hF (a+k),hF a]
    have hgg := contact_cross_graph_bound g G x y d hg hG
    change |f a-g x-(F a-G y)| ≤ _
    rw [show f a-g x-(F a-G y)=(f a-F a)-(g x-G y) by ring]
    linarith only [abs_sub (f a-F a) (g x-G y),hF a,hgg,hxy]
  have h := contact_fixed_point_stability
    (contactOperator f g a) (contactOperator F G a) l k (1/4) (3*d)
    (by norm_num) hl hk hLip' hparam
  linarith only [h]

/-- The second-contact defects differ by at most twelve times the uniform
graph error. This includes the displacement of the exact first contact. -/
theorem contact_defect_perturbation (f g F G : ℝ → ℝ) (a l k d : ℝ)
    (hf : ∀ x y, |f x-f y| ≤ |x-y|/2)
    (hg : ∀ x y, |g x-g y| ≤ |x-y|/2)
    (hF : ∀ x, |f x-F x| ≤ d)
    (hG : ∀ x, |g x-G x| ≤ d)
    (hl : contactOperator f g a l=l)
    (hk : contactOperator F G a k=k) :
    |(f (a+l)-l-g (a+l+f (a+l)-f a))-
      (F (a+k)-k-G (a+k+F (a+k)-F a))| ≤ 12*d := by
  have hw := contact_graph_perturbation f g F G a l k d hf hg hF hG hl hk
  have htop := contact_cross_graph_bound f F (a+l) (a+k) d hf hF
  rw [show a+l-(a+k)=l-k by ring] at htop
  let x := a+l+f (a+l)-f a
  let y := a+k+F (a+k)-F a
  have hxy : |x-y| ≤ |l-k|+|f (a+l)-F (a+k)|+|f a-F a| := by
    dsimp [x,y]
    rw [show a+l+f (a+l)-f a-(a+k+F (a+k)-F a)=
      ((l-k)+(f (a+l)-F (a+k)))-(f a-F a) by ring]
    linarith only [abs_sub ((l-k)+(f (a+l)-F (a+k))) (f a-F a),
      abs_add (l-k) (f (a+l)-F (a+k))]
  have hbot := contact_cross_graph_bound g G x y d hg hG
  change |f (a+l)-l-g x-(F (a+k)-k-G y)| ≤ _
  rw [show f (a+l)-l-g x-(F (a+k)-k-G y)=
    ((f (a+l)-F (a+k))-(l-k))-(g x-G y) by ring]
  linarith only [abs_sub ((f (a+l)-F (a+k))-(l-k)) (g x-G y),
    abs_sub (f (a+l)-F (a+k)) (l-k), hbot,hxy,htop,hF a,hw]

/-- A strict cutoff survives any perturbation below one twelfth of its margin. -/
theorem positive_cutoff_survives (f g F G : ℝ → ℝ) (a l k d : ℝ)
    (hf : ∀ x y, |f x-f y| ≤ |x-y|/2)
    (hg : ∀ x y, |g x-g y| ≤ |x-y|/2)
    (hF : ∀ x, |f x-F x| ≤ d)
    (hG : ∀ x, |g x-G x| ≤ d)
    (hl : contactOperator f g a l=l)
    (hk : contactOperator F G a k=k)
    (hmargin : 12*d < f (a+l)-l-g (a+l+f (a+l)-f a)) :
    0 < F (a+k)-k-G (a+k+F (a+k)-F a) := by
  have h := contact_defect_perturbation f g F G a l k d hf hg hF hG hl hk
  linarith only [(abs_le.mp h).2,hmargin]

end SquarePeg
