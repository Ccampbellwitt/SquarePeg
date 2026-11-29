import Mathlib
import SquarePeg.CuspCancellation

namespace SquarePeg

def contactOperator (f g : ℝ → ℝ) (a l : ℝ) : ℝ :=
  f a - g (a + f (a+l) - f a)

theorem contactOperator_bound (f g : ℝ → ℝ) (a l k ef eg : ℝ)
    (heg : 0 ≤ eg)
    (hf : ∀ x y, |f x-f y| ≤ ef*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ eg*|x-y|) :
    |contactOperator f g a l-contactOperator f g a k| ≤ (eg*ef)*|l-k| := by
  unfold contactOperator
  rw [show f a-g (a+f (a+l)-f a)-(f a-g (a+f (a+k)-f a)) =
    -(g (a+f (a+l)-f a)-g (a+f (a+k)-f a)) by ring, abs_neg]
  calc
    _ ≤ eg*|a+f (a+l)-f a-(a+f (a+k)-f a)| := hg _ _
    _ = eg*|f (a+l)-f (a+k)| := by congr 2 <;> ring
    _ ≤ eg*(ef*|(a+l)-(a+k)|) := mul_le_mul_of_nonneg_left (hf _ _) heg
    _ = (eg*ef)*|l-k| := by rw [show a+l-(a+k)=l-k by ring]; ring

theorem contact_positive_fixed_point (T : ℝ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (h0 : 0 < T 0)
    (hcont : Continuous T)
    (hLip : ∀ x y, |T x-T y| ≤ c*|x-y|) :
    ∃! l : ℝ, T l = l := by
  let b := T 0 / (1-c)
  have hb : 0 < b := div_pos h0 (sub_pos.mpr hc1)
  have hbe : b*(1-c)=T 0 := by
    dsimp [b]
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hc1))
  have hTb : T b ≤ b := by
    have h := hLip b 0
    rw [sub_zero, abs_of_pos hb] at h
    have hh := (abs_le.mp h).2
    nlinarith only [hh,hbe]
  let F : ℝ → ℝ := fun x => x-T x
  have hF : Continuous F := continuous_id.sub hcont
  have hz : (0:ℝ) ∈ Set.Icc (F 0) (F b) := by
    constructor <;> dsimp [F] <;> linarith
  have hi := intermediate_value_Icc (le_of_lt hb) hF.continuousOn hz
  obtain ⟨l, _, hl⟩ := hi
  have he : T l = l := by
    change l-T l=0 at hl
    linarith
  refine ⟨l, he, ?_⟩
  intro y hy
  have h := hLip y l
  rw [hy,he] at h
  exact cusp_fixed_point_unique y l c hc1 h

theorem contact_fixed_point_bounds (T : ℝ → ℝ) (c l : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (h0 : 0 < T 0)
    (hLip : ∀ x y, |T x-T y| ≤ c*|x-y|)
    (hl : T l = l) :
    0 < l ∧ T 0 ≤ (1+c)*l ∧ (1-c)*l ≤ T 0 := by
  have h := hLip l 0
  rw [hl,sub_zero] at h
  have hp : 0 < l := by
    by_contra hn
    have hn' : l ≤ 0 := le_of_not_gt hn
    rw [abs_of_nonpos hn'] at h
    have hh := (abs_le.mp h).1
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_lt hc1)) hn'
    nlinarith only [hh,hm,h0]
  rw [abs_of_pos hp] at h
  exact ⟨hp, by nlinarith only [(abs_le.mp h).1], by nlinarith only [(abs_le.mp h).2]⟩

theorem contact_fixed_point_stability (T S : ℝ → ℝ) (l k c E : ℝ)
    (hc : c < 1)
    (hT : T l = l) (hS : S k = k)
    (hLip : |T l-T k| ≤ c*|l-k|)
    (hparam : |T k-S k| ≤ E) :
    (1-c)*|l-k| ≤ E := by
  have h := abs_add (T l-T k) (T k-S k)
  rw [show T l-T k+(T k-S k)=l-k by calc
    T l-T k+(T k-S k) = T l-S k := by ring
    _ = l-k := by rw [hT,hS]] at h
  nlinarith only [h,hLip,hparam]

end SquarePeg
