import SquarePeg.ProtectedPeriodicContact

namespace SquarePeg

/-! Scalar certificates for the consolidated post-202 winding research.
All contact existence, winding topology, and recurrence extraction are paper-level. -/

theorem turnaround_mixed_one (R x y z t u₁ u₂ u₃ u₄ : ℝ)
    (h₁ : u₁=y+t) (h₂ : u₂=y+z) (h₃ : u₃=x-z) (h₄ : u₄=y-z) :
    x+R+z=R+u₃+u₂-u₄ ∧ x-t=u₃+u₂-u₁ ∧
    y-t=u₂+u₄-u₁ ∧ x+t=u₃+u₁-u₄ ∧ z=(u₂-u₄)/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem turnaround_mixed_two (R x y z t u₁ u₂ u₃ u₄ : ℝ)
    (h₁ : u₁=y+t) (h₂ : u₂=x-t) (h₃ : u₃=x-z) (h₄ : u₄=y-z) :
    x+R+z=R+u₁+u₂-u₄ ∧ y+R+z=R+u₁+u₂-u₃ ∧
    y-t=u₂-u₃+u₄ ∧ x+t=u₁+u₃-u₄ ∧
    z=(u₁+u₂-u₃-u₄)/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem turnaround_contact_padding (u v w e : ℝ)
    (hu : |u| ≤ 2*e) (hv : |v| ≤ 2*e) (hw : |w| ≤ 2*e) :
    |u+v-w| ≤ 6*e := by
  have h₁ := abs_le.mp hu
  have h₂ := abs_le.mp hv
  have h₃ := abs_le.mp hw
  apply abs_le.mpr
  constructor <;> linarith

theorem turnaround_one_noncollapse (R e z u v : ℝ)
    (he : 0 < e) (hR : 200*e < R) (hu : |u| ≤ 2*e)
    (hv : |v| ≤ 2*e) (hz : z=(u-v)/2) : 0 < R+z := by
  have h₁ := abs_le.mp hu
  have h₂ := abs_le.mp hv
  linarith

theorem turnaround_opposite_radii (x y u v : ℝ) :
    ((x+u-v+y)/2)^2+((y+v+u-x)/2)^2 +
      ((x+u+v-y)/2)^2+((y+v-u+x)/2)^2 = x^2+y^2+u^2+v^2 ∧
    ((x+u-v+y)/2)^2+((y+v+u-x)/2)^2 -
      (((x+u+v-y)/2)^2+((y+v-u+x)/2)^2) = 2*(y*u-x*v) := by
  constructor <;> ring

theorem turnaround_inner_outer_faces (m n p q : ℝ)
    (hm : 99/100 ≤ m ∧ m ≤ 101/100)
    (hn : 99/100 ≤ n ∧ n ≤ 101/100)
    (hp : 0 ≤ p ∧ p ≤ (12/100)^2)
    (hq : q=19/10 ∨ q=21/10) :
    (q=19/10 → 0 < m+n-p-q) ∧
    (q=21/10 → m+n-p-q < 0) := by
  constructor <;> intro h <;> linarith [hm.1,hm.2,hn.1,hn.2,hp.1,hp.2]

theorem turnaround_broad_radial_faces (a e m n p : ℝ)
    (he : 0 < e) (hm : a-e ≤ m ∧ m ≤ a+e)
    (hn : a-e ≤ n ∧ n ≤ a+e) (hp : 0 ≤ p ∧ p ≤ e) :
    2*a-7*e/2 < m+n-p ∧ m+n-p < 2*a+5*e/2 := by
  constructor <;> linarith [hm.1,hm.2,hn.1,hn.2,hp.1,hp.2]

theorem turnaround_broad_radicand (a e p X : ℝ)
    (ha : 0 < a) (he : 0 < e)
    (hp : 4*e^2/a ≤ p) (hX : X^2 ≤ e^2/a) : 0 < p-X^2 := by
  have hpos : 0 < e^2/a := by positivity
  have h : 4*e^2/a = 4*(e^2/a) := by ring
  linarith

theorem turnaround_transfer_faces (a b e f m n p : ℝ)
    (hf : 0 < f) (hm : a-e ≤ m ∧ m ≤ a+e)
    (hn : a-e ≤ n ∧ n ≤ a+e) (hp : b-f ≤ p ∧ p ≤ b+f) :
    2*a-b-(2*e+2*f) < m+n-p ∧ m+n-p < 2*a-b+(2*e+2*f) := by
  constructor <;> linarith [hm.1,hm.2,hn.1,hn.2,hp.1,hp.2]

theorem turnaround_block_center (a b T : ℝ) :
    2*(b+T*(a-b))-b=b+(2*T)*(a-b) := by ring

theorem turnaround_block_width (e f T : ℝ) :
    2*(T*(e+2*f)-2*f)+2*f=(2*T)*(e+2*f)-2*f := by ring

theorem turnaround_growth (a b : ℝ) (h : b ≤ 2*a/3) :
    4*a/3 ≤ 2*a-b := by linarith

theorem turnaround_critical_radii (a b r : ℝ) (h : a^2+b^2=r) :
    (a+b)^2=r+2*a*b ∧ (a-b)^2=r-2*a*b := by constructor <;> nlinarith only [h]

theorem turnaround_phase_cancel (phi k u w aB aD aC m n : ℝ)
    (hB : phi+k*u-aB=m) (hD : phi+k*w-aD=n) :
    phi+k*(u+w)-aC-(m+n)=aB+aD-aC-phi := by
  linarith [hB,hD]

theorem turnaround_hollow_mass (a N eta pi : ℝ)
    (h : 1 ≤ a*N) (hp : 0 ≤ pi) :
    pi ≤ pi*a*N := by
  have hh := mul_le_mul_of_nonneg_left h hp
  nlinarith only [hh]

theorem turnaround_hollow_area (a N eta pi gap : ℝ)
    (hN : 0 < N) (hg : gap=eta*a/(2*N)) :
    (2*pi*N)*gap/2=pi*eta*a/2 := by
  have hh := (eq_div_iff (ne_of_gt (show 0 < 2*N by positivity))).mp hg
  calc
    (2*pi*N)*gap/2 = pi*(gap*(2*N))/2 := by ring
    _ = pi*(eta*a)/2 := by rw [hh]
    _ = pi*eta*a/2 := by ring

theorem turnaround_support_witness (d dq ds eps lam : ℝ)
    (h : dq-d < eps*lam*ds) : dq < d+eps*lam*ds := by linarith

theorem turnaround_repeated_area (A B : ℝ) : A-A+B-B=0 := by ring

end SquarePeg
