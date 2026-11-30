import SquarePeg.ContactExistence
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


namespace SquarePeg

/-- A common first affine mesh interval gives a positive inner cutoff.
The ray formulas are evaluated only inside that interval. -/
theorem local_affine_inner_cutoff (f g : ℝ → ℝ) (p q b a r : ℝ)
    (hp : |p| ≤ 1/2) (hq : |q| ≤ 1/2) (hpq : q < p)
    (ha : 0 < a) (hr : 3*a < r)
    (hf : ∀ x ∈ Set.Icc 0 r, f x=b+p*x)
    (hg : ∀ x ∈ Set.Icc 0 r, g x=b+q*x)
    (hLipf : ∀ x y, |f x-f y| ≤ (1/2:ℝ)*|x-y|)
    (hLipg : ∀ x y, |g x-g y| ≤ (1/2:ℝ)*|x-y|) :
    ∃ l, (∀ k, contactOperator f g a k=k ↔ k=l) ∧
      0 < l ∧ l=(p-q)*a/(1+p*q) ∧
      0 < f (a+l)-l-g (a+l+f (a+l)-f a) := by
  have hprod : |p*q| ≤ (1/2:ℝ)*(1/2:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul hp hq (abs_nonneg q) (by norm_num)
  have hd : (3/4:ℝ) ≤ 1+p*q := by
    nlinarith only [(abs_le.mp hprod).1]
  have hdpos : 0 < 1+p*q := by linarith
  let l := (p-q)*a/(1+p*q)
  have hl : 0 < l := div_pos (mul_pos (sub_pos.mpr hpq) ha) hdpos
  have heq : l*(1+p*q)=(p-q)*a := by
    dsimp [l]
    exact div_mul_cancel₀ _ (ne_of_gt hdpos)
  have hpq1 : p-q ≤ 1 := by
    linarith only [(abs_le.mp hp).2,(abs_le.mp hq).1]
  have hlow := mul_le_mul_of_nonneg_right hd hl.le
  have hhigh := mul_le_mul_of_nonneg_right hpq1 ha.le
  have hlmax : l ≤ 4*a/3 := by nlinarith only [hlow,hhigh,heq]
  have hpl := mul_le_mul_of_nonneg_right (abs_le.mp hp).1 hl.le
  have hpu := mul_le_mul_of_nonneg_right (abs_le.mp hp).2 hl.le
  have h0 : a ∈ Set.Icc 0 r := ⟨ha.le,by linarith⟩
  have h1 : a+l ∈ Set.Icc 0 r := ⟨by linarith,by linarith⟩
  have h2 : a+p*l ∈ Set.Icc 0 r := ⟨by linarith,by linarith⟩
  have h3 : a+l+p*l ∈ Set.Icc 0 r := ⟨by linarith,by linarith⟩
  have hi : f (a+l)-f a=p*l := by rw [hf _ h1,hf _ h0]; ring
  have hc : contactOperator f g a l=l := by
    unfold contactOperator
    rw [show a+f (a+l)-f a=a+p*l by linarith only [hi],
      hf _ h0,hg _ h2]
    nlinarith only [heq]
  refine ⟨l,?_,hl,rfl,?_⟩
  · intro k
    constructor
    · intro hk
      have hh := contactOperator_bound f g a k l (1/2) (1/2)
        (by norm_num) hLipf hLipg
      rw [hk,hc] at hh
      exact cusp_fixed_point_unique k l _ (by norm_num) hh
    · intro hk
      rw [hk]
      exact hc
  · rw [show a+l+f (a+l)-f a=a+l+p*l by linarith only [hi],
      hf _ h1,hg _ h3]
    have hpos := mul_pos (sub_pos.mpr hpq) hl
    nlinarith only [heq,hpos]

end SquarePeg
