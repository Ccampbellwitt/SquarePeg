import Mathlib

/-! Scalar support-sign and parity identities for the global marked
incidence conservation. Actual Jordan degree is paper-level. -/
namespace SquarePeg.SupportIncidence

theorem supporting_mark {u m p s : ℝ}
    (hu : u < p) (hm : m ≤ p) (hs : 0 ≤ s) (ht : s ≤ 1)
    (he : p = (1-s)*u+s*m) : s = 1 ∧ m = p := by
  have h : s = 1 := by
    by_contra hne
    have hlt : s < 1 := lt_of_le_of_ne ht hne
    have hp : 0 < (1-s)*(p-u) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hu)
    have hq : 0 ≤ s*(p-m) := mul_nonneg hs (sub_nonneg.mpr hm)
    nlinarith
  constructor
  · exact h
  · rw [h] at he
    linarith

theorem prediction_beyond_support {u w p s : ℝ}
    (hu : u < p) (hs : 0 < s) (ht : s < 1)
    (he : p = (1-s)*u+s*w) : p < w := by
  by_contra! hw
  have hp : 0 < (1-s)*(p-u) :=
    mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)
  have hq : 0 ≤ s*(p-w) :=
    mul_nonneg hs.le (sub_nonneg.mpr hw)
  nlinarith

theorem triangle_dichotomy {xy yz yw xw zw ym mw : ℤ}
    (hxy : xy%2=0) (hyz : yz%2=0)
    (hx : (xy+xw+yw)%2=0) (hz : (yz+zw+yw)%2=0)
    (hm : (ym+mw+yw)%2=0) (hym : ym%2=1) :
    (yw%2=1 ∧ xw%2=1 ∧ zw%2=1 ∧ mw%2=0) ∨
      (yw%2=0 ∧ xw%2=0 ∧ zw%2=0 ∧ mw%2=1) := by
  omega

end SquarePeg.SupportIncidence
