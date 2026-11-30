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


namespace SquarePeg

/-- First-contact equation viewed from the other end of the upper edge. -/
def backwardContactOperator (f g : ℝ → ℝ) (d l : ℝ) : ℝ :=
  f d-g (d+f d-f (d-l))

theorem backward_contact_bound (f g : ℝ → ℝ) (d l k e : ℝ)
    (he : 0 ≤ e)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|) :
    |backwardContactOperator f g d l-backwardContactOperator f g d k|
      ≤ (e*e)*|l-k| := by
  let F : ℝ → ℝ := fun x => f (-x)
  let G : ℝ → ℝ := fun x => g (-x)
  have hF : ∀ x y, |F x-F y| ≤ e*|x-y| := by
    intro x y
    dsimp [F]
    simpa only [show -x- -y=-(x-y) by ring,abs_neg] using hf (-x) (-y)
  have hG : ∀ x y, |G x-G y| ≤ e*|x-y| := by
    intro x y
    dsimp [G]
    simpa only [show -x- -y=-(x-y) by ring,abs_neg] using hg (-x) (-y)
  have h := contactOperator_bound F G (-d) l k e e he hF hG
  have heq (v : ℝ) : contactOperator F G (-d) v =
      backwardContactOperator f g d v := by
    unfold contactOperator backwardContactOperator F G
    simp only [neg_neg]
    congr 2 <;> ring_nf
  rw [heq l,heq k] at h
  exact h

/-- A contraction residual has exactly the sign of the displacement
toward its fixed point, without any differentiability assumption. -/
theorem contraction_residual_sign (T : ℝ → ℝ) (l k c : ℝ)
    (hc : c < 1) (hfix : T k=k)
    (hLip : |T l-T k| ≤ c*|l-k|) :
    (0 < T l-l ↔ l<k) ∧ (T l-l<0 ↔ k<l) ∧
      (T l-l=0 ↔ l=k) := by
  have hp (h : l<k) : 0 < T l-l := by
    have hL := hLip
    rw [hfix,abs_of_neg (sub_neg.mpr h)] at hL
    have hh := mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)
    linarith only [(abs_le.mp hL).1,hh]
  have hn (h : k<l) : T l-l<0 := by
    have hL := hLip
    rw [hfix,abs_of_pos (sub_pos.mpr h)] at hL
    have hh := mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)
    linarith only [(abs_le.mp hL).2,hh]
  have hz (h : l=k) : T l-l=0 := by rw [h,hfix,sub_self]
  rcases lt_trichotomy l k with h | h | h
  · have hh := hp h
    simp [h,not_lt_of_gt h,ne_of_lt h,hh,not_lt_of_gt hh,ne_of_gt hh]
  · subst k
    simp [hfix]
  · have hh := hn h
    simp [h,not_lt_of_gt h,ne_of_gt h,hh,not_lt_of_gt hh,ne_of_lt hh]

/-- The forward square defect is the backward contraction residual.
Its sign therefore compares the two contact widths exactly. -/
theorem two_sided_contact_sign (f g : ℝ → ℝ) (a l k e : ℝ)
    (he : 0 ≤ e) (he1 : e<1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hk : backwardContactOperator f g (a+l) k=k) :
    let D := f (a+l)-l-g (a+l+f (a+l)-f a)
    (0<D ↔ l<k) ∧ (D<0 ↔ k<l) ∧ (D=0 ↔ l=k) := by
  have hc : e*e<1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0<1+e by linarith)]
  have h := contraction_residual_sign (backwardContactOperator f g (a+l))
    l k (e*e) hc hk (backward_contact_bound f g (a+l) l k e he hf hg)
  have hEq : backwardContactOperator f g (a+l) l-l =
      f (a+l)-l-g (a+l+f (a+l)-f a) := by
    unfold backwardContactOperator
    rw [show a+l-l=a by ring]
    ring
  simpa only [hEq] using h

/-- In sufficiently flat graph charts the forward end coordinate is
strictly increasing, not merely continuous. -/
theorem contact_forward_strict_mono (f g L : ℝ → ℝ) (e : ℝ)
    (he : 0 ≤ e) (he3 : e < 1/3)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hL : ∀ a, contactOperator f g a (L a)=L a) :
    StrictMono (fun a => a+L a) := by
  have hc : e*e<1 := by
    nlinarith [mul_pos (show 0<1-e by linarith) (show 0<1+e by linarith)]
  have hcoef : e+e*(1+2*e)<1-e*e := by
    nlinarith only [mul_pos (show 0<1-3*e by linarith) (show 0<1+e by linarith)]
  intro a b hab
  have hh := contact_parameter_stability f g L e e a b he he hc hf hg hL
  rw [abs_of_neg (sub_neg.mpr hab)] at hh
  have hstrict := mul_lt_mul_of_pos_right hcoef (sub_pos.mpr hab)
  have hsmall : |L a-L b|<b-a := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn (show 0≤1-e*e by linarith)
    linarith only [hm,hh,hstrict]
  have hp := le_abs_self (L a-L b)
  change a+L a < b+L b
  linarith only [hp,hsmall]

end SquarePeg


namespace SquarePeg

/-- Reflecting a contact chart and matching cutoffs via F reverses the
scalar defect sign, because F preserves strict order. -/
theorem reverse_contact_transport_sign (F B : ℝ → ℝ)
    (hF : StrictMono F) (a : ℝ) :
    (0<a-B (F a) ↔ F (B (F a))-F a<0) ∧
    (a-B (F a)<0 ↔ 0<F (B (F a))-F a) := by
  constructor
  · constructor
    · intro h
      exact sub_neg.mpr (hF (sub_pos.mp h))
    · intro h
      exact sub_pos.mpr (hF.lt_iff_lt.mp (sub_neg.mp h))
  · constructor
    · intro h
      exact sub_pos.mpr (hF (sub_neg.mp h))
    · intro h
      exact sub_neg.mpr (hF.lt_iff_lt.mp (sub_pos.mp h))

/-- Telescoping a chain of sign bits with explicit chart transition bits.
The transition bit is one precisely when a seam reverses the sign. -/
theorem contact_chain_parity (L R T : ℕ → ZMod 2)
    (h : ∀ n, L (n+1)=R n+T n) (n : ℕ) :
    (∑ i ∈ Finset.range n, (L i+R i)) =
      L 0+L n+(∑ i ∈ Finset.range n,T i) := by
  have htwo : (2 : ZMod 2)=0 := by decide
  have hadd (x : ZMod 2) : x+x=0 := by rw [← two_mul,htwo,zero_mul]
  induction n with
  | zero => simp [hadd]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,h n]
    have hz := hadd (L n)
    have ht := hadd (T n)
    calc
      _ = L 0+R n+(∑ i ∈ Finset.range n,T i)+(L n+L n) := by ring
      _ = L 0+R n+(∑ i ∈ Finset.range n,T i)+(T n+T n) := by rw [hz,ht]
      _ = _ := by ring

end SquarePeg

namespace SquarePeg

/-- A residual measured along one chart's vertical direction keeps its
sign in another chart if its vertical projection dominates the error
from horizontal displacement. -/
theorem rotated_graph_residual_sign (G : ℝ → ℝ) (x D c s e : ℝ)
    (he : 0 ≤ e) (hc : e*|s| < c)
    (hG : ∀ a b, |G a-G b| ≤ e*|a-b|) :
    let E := c*D+G x-G (x+s*D)
    (0<D ↔ 0<E) ∧ (D<0 ↔ E<0) ∧ (D=0 ↔ E=0) := by
  dsimp
  have h := hG x (x+s*D)
  rw [show x-(x+s*D)=-(s*D) by ring,abs_neg,abs_mul] at h
  have hp (hd : 0<D) : 0<c*D+G x-G (x+s*D) := by
    have hh := (abs_le.mp h).1
    rw [abs_of_pos hd] at hh
    have hm := mul_pos (sub_pos.mpr hc) hd
    linarith only [hh,hm]
  have hn (hd : D<0) : c*D+G x-G (x+s*D)<0 := by
    have hh := (abs_le.mp h).2
    rw [abs_of_neg hd] at hh
    have hm := mul_pos (sub_pos.mpr hc) (neg_pos.mpr hd)
    linarith only [hh,hm]
  rcases lt_trichotomy D 0 with hd | hd | hd
  · have hh := hn hd
    simp [hd,not_lt_of_gt hd,ne_of_lt hd,hh,not_lt_of_gt hh,ne_of_lt hh]
  · simp [hd]
  · have hh := hp hd
    simp [hd,not_lt_of_gt hd,ne_of_gt hd,hh,not_lt_of_gt hh,ne_of_gt hh]

/-- The upper/lower branch exchange, retaining the positive horizontal
direction and reversing the quarter turn. -/
def lowerContactOperator (f g : ℝ → ℝ) (b k : ℝ) : ℝ :=
  f (b-(g (b+k)-g b))-g b

theorem lower_contact_contraction (f g : ℝ → ℝ) (b k l e : ℝ)
    (he : 0 ≤ e)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|) :
    |lowerContactOperator f g b k-lowerContactOperator f g b l|
      ≤ (e*e)*|k-l| := by
  let F : ℝ → ℝ := fun x => -g x
  let G : ℝ → ℝ := fun x => -f x
  have hF : ∀ x y, |F x-F y| ≤ e*|x-y| := by
    intro x y
    dsimp [F]
    rw [show -g x- -g y=-(g x-g y) by ring,abs_neg]
    exact hg x y
  have hG : ∀ x y, |G x-G y| ≤ e*|x-y| := by
    intro x y
    dsimp [G]
    rw [show -f x- -f y=-(f x-f y) by ring,abs_neg]
    exact hf x y
  have h := contactOperator_bound F G b k l e e he hF hG
  have heq (v : ℝ) : contactOperator F G b v=lowerContactOperator f g b v := by
    unfold contactOperator lowerContactOperator F G
    rw [show b+ -g (b+v)- -g b=b-(g (b+v)-g b) by ring]
    ring
  rwa [heq k,heq l] at h

/-- Matched lower anchor b=a+q. Its contact width differs from the
upper contact width by at most the upper defect times e/(1-e²). -/
theorem branch_exchange_width_bound (f g : ℝ → ℝ)
    (a b l k q D e : ℝ) (he : 0 ≤ e) (he1 : e<1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hq : q=f (a+l)-f a) (hb : b=a+q)
    (hfirst : f a-g b=l)
    (hD : D=q-(g (b+l)-g b))
    (hk : lowerContactOperator f g b k=k) :
    (1-e*e)*|k-l| ≤ e*|D| := by
  have hc : e*e<1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0<1+e by linarith)]
  have hres : |lowerContactOperator f g b l-l| ≤ e*|D| := by
    unfold lowerContactOperator
    rw [show b-(g (b+l)-g b)=a+D by linarith only [hb,hD]]
    rw [show f (a+D)-g b-l=f (a+D)-f a by linarith only [hfirst]]
    simpa only [show a+D-a=D by ring] using hf (a+D) a
  have hLip := lower_contact_contraction f g b k l e he hf hg
  have htri := abs_add (lowerContactOperator f g b k-lowerContactOperator f g b l)
    (lowerContactOperator f g b l-l)
  rw [show lowerContactOperator f g b k-lowerContactOperator f g b l+
      (lowerContactOperator f g b l-l)=k-l by rw [hk]; ring] at htri
  nlinarith only [htri,hLip,hres]

/-- The branch-exchange defect differs by at most the horizontal
displacement error accumulated at its two endpoints. -/
theorem branch_exchange_defect_bound (f g : ℝ → ℝ)
    (a b l k q D E e : ℝ) (he : 0 ≤ e)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hq : q=f (a+l)-f a) (hb : b=a+q)
    (hD : D=q-(g (b+l)-g b))
    (hE : E=f (b+k-(g (b+k)-g b))-f (b-(g (b+k)-g b))-(g (b+k)-g b)) :
    |E-D| ≤ 2*e*|D|+(2*e+2*e*e)*|k-l| := by
  let r := g (b+k)-g b
  let r0 := g (b+l)-g b
  have hr : |r-r0| ≤ e*|k-l| := by
    dsimp [r,r0]
    rw [show g (b+k)-g b-(g (b+l)-g b)=g (b+k)-g (b+l) by ring]
    simpa only [show b+k-(b+l)=k-l by ring] using hg (b+k) (b+l)
  have hqr : |q-r| ≤ |D|+e*|k-l| := by
    have hh := abs_add D (r0-r)
    rw [show D+(r0-r)=q-r by dsimp [r0]; linarith only [hD],abs_sub_comm r0 r] at hh
    linarith only [hh,hr]
  have hleft : |b-r-a| ≤ |D|+e*|k-l| := by
    rw [show b-r-a=q-r by linarith only [hb]]
    exact hqr
  have hright : |b+k-r-(a+l)| ≤ |D|+(1+e)*|k-l| := by
    rw [show b+k-r-(a+l)=(q-r)+(k-l) by linarith only [hb]]
    nlinarith only [abs_add (q-r) (k-l),hqr]
  have h1 := hf (b+k-r) (a+l)
  have h2 := hf (b-r) a
  have h3 := mul_le_mul_of_nonneg_left hright he
  have h4 := mul_le_mul_of_nonneg_left hleft he
  have hEq : E-D=(f (b+k-r)-f (a+l))-(f (b-r)-f a)-(r-r0) := by
    dsimp [r,r0] at *
    linarith only [hE,hD,hq]
  rw [hEq]
  have ht := abs_sub (f (b+k-r)-f (a+l)-(f (b-r)-f a)) (r-r0)
  have ht2 := abs_sub (f (b+k-r)-f (a+l)) (f (b-r)-f a)
  nlinarith only [ht,ht2,h1,h2,h3,h4,hr]

/-- The width estimate and error estimate yield strict relative
defect control for e<1/3. This is a purely numerical combination. -/
theorem branch_exchange_relative_error (D E w e : ℝ)
    (he : 0 ≤ e) (he3 : e<1/3) (hw : 0 ≤ w)
    (hwidth : (1-e*e)*w ≤ e*|D|)
    (herr : |E-D| ≤ 2*e*|D|+(2*e+2*e*e)*w) :
    (0<D ↔ 0<E) ∧ (D<0 ↔ E<0) ∧ (D=0 ↔ E=0) := by
  have hp : 0<1-e := by linarith
  have hq : 0≤1+e := by linarith
  have hm := mul_le_mul_of_nonneg_left herr hp.le
  have hn := mul_le_mul_of_nonneg_left hwidth (show 0≤2*e by linarith)
  have hbound : (1-e)*|E-D| ≤ 2*e*|D| := by
    nlinarith only [hm,hn]
  have hsmall (hD : D≠0) : |E-D| < |D| := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h hp.le
    have hstrict := mul_pos (show 0<1-3*e by linarith) (abs_pos.mpr hD)
    nlinarith only [hmul,hbound,hstrict]
  rcases lt_trichotomy D 0 with h | h | h
  · have hh := hsmall (ne_of_lt h)
    rw [abs_of_neg h] at hh
    have hE' : E<0 := by
      have hh' := (abs_lt.mp hh).2
      linarith
    simp [h,not_lt_of_gt h,ne_of_lt h,hE',not_lt_of_gt hE',ne_of_lt hE']
  · have hh : (1-e)*|E|≤0 := by simpa [h] using hbound
    have hE' : E=0 := by
      by_contra hn
      exact (not_lt_of_ge hh) (mul_pos hp (abs_pos.mpr hn))
    simp [h,hE']
  · have hh := hsmall (ne_of_gt h)
    rw [abs_of_pos h] at hh
    have hE' : 0<E := by
      have hh' := (abs_lt.mp hh).1
      linarith
    simp [h,not_lt_of_gt h,ne_of_gt h,hE',not_lt_of_gt hE',ne_of_gt hE']

end SquarePeg


namespace SquarePeg

/-- A connector interval amplified by a slope ratio strictly
greater than one has room for a full lattice step with margin. -/
theorem nonlinear_coil_amplified_margin (r mesh err : ℝ)
    (hr : 1 < r) (hm : 0 < mesh)
    (he : |err| < (r-1)*mesh/2) :
    mesh < r*mesh+err := by
  have hp := mul_pos (sub_pos.mpr hr) hm
  obtain ⟨hel,heu⟩ := abs_lt.mp he
  nlinarith only [hp,hel]

/-- A lattice target within half a step of the midpoint has a
positive margin on both ends of a longer interval. -/
theorem nonlinear_coil_midpoint_margin (lo hi target mesh : ℝ)
    (hm : 0 < mesh) (hgap : mesh < hi-lo)
    (ht : |target-(lo+hi)/2| ≤ mesh/2) :
    (hi-lo-mesh)/2 ≤ target-lo ∧
    (hi-lo-mesh)/2 ≤ hi-target := by
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  constructor <;> linarith only [htl,htu]

/-- Perturbing both adjacent squared radii changes the opposite
squared radius by their sum minus the anchor's change. -/
theorem nonlinear_coil_radius_increment (p q s r P Q S R : ℝ)
    (h1 : q+s-r=p) (h2 : Q+S-R=P) :
    R-r=(Q-q)+(S-s)-(P-p) := by linarith only [h1,h2]

/-- Positive inner slope and a larger outer slope give an
amplification ratio strictly greater than one. -/
theorem nonlinear_coil_slope_ratio (inner outer : ℝ)
    (hi : 0 < inner) (ho : inner < outer) :
    1 < outer/inner := by
  apply (lt_div_iff₀ hi).2
  simpa using ho

end SquarePeg
