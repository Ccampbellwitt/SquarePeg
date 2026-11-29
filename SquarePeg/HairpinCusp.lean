import Mathlib
namespace SquarePeg

theorem hairpin_balance (a b : ℝ) (h₁ : a+b=1) (h₂ : a-b=0) :
    a=1/2 ∧ b=1/2 := by constructor <;> linarith

theorem hairpin_remaining_turn (a b c p : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a+b+c=p) (hb : b=p) :
    a=0 ∧ c=0 := by constructor <;> linarith

theorem cusp_contact_stability (x e d : ℝ)
    (he : 0 ≤ e) (he' : e < 1)
    (h : x ≤ e^2*x+2*(1+e)*d) :
    x ≤ 2*d/(1-e) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-e)).2
  have hp : 0 < 1+e := by linarith
  by_contra! hn
  have hm := mul_pos hp (sub_pos.mpr hn)
  nlinarith

theorem cusp_ray_contact (p q a l : ℝ)
    (h : l=(p-q)*a-p*q*l) :
    (1+p*q)*l=(p-q)*a := by nlinarith

theorem cusp_ray_defect (p q a l : ℝ)
    (h : l=(p-q)*a-p*q*l) :
    p*(a+l)-l-q*(a+l+p*l)=(p-q)*l := by nlinarith

theorem cusp_ray_positive (p q l : ℝ) (hp : q<p) (hl : 0<l) :
    0<(p-q)*l := mul_pos (sub_pos.mpr hp) hl

theorem cusp_defect_cutoff (d dn k : ℝ)
    (hd : d=k) (hk : 0<k) (h : |dn-d|<k) :
    0<dn := by
  have hh := (abs_lt.mp h).1
  linarith

theorem cusp_defect_increment (h₁ h₂ k e l : ℝ)
    (h : h₂-h₁=k) (hk : |k| ≤ 2*e^2*l) :
    |h₂-h₁| ≤ 2*e^2*l := by rw [h]; exact hk

theorem cusp_cutoff_numerator (e : ℝ) (he : 0 ≤ e) (hh : e < 1/2) :
    0 < 1-3*e^2 := by nlinarith [mul_nonneg he (show 0 ≤ 1/2-e by linarith)]

end SquarePeg
