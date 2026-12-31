import SquarePeg.ObserverMarker

/-! Scalar consequences of capped-side equality. The existence of
an actual connected pairing is a separate paper argument. -/

namespace SquarePeg.CappedPair

theorem low_equal {s t b : ℝ} (h : min s b = min t b)
    (hs : s < b) : t < b ∧ s = t := by
  rw [min_eq_left hs.le] at h
  have ht : t < b := by
    by_contra hn
    rw [min_eq_right (le_of_not_gt hn)] at h
    linarith
  rw [min_eq_left ht.le] at h
  exact ⟨ht, h⟩

theorem equal_or_above {s t b : ℝ} (h : min s b = min t b) :
    s = t ∨ b ≤ s ∧ b ≤ t := by
  by_cases hs : s < b
  · exact Or.inl (low_equal h hs).2
  · by_cases ht : t < b
    · exact Or.inl (low_equal h.symm ht).2.symm
    · exact Or.inr ⟨le_of_not_gt hs, le_of_not_gt ht⟩

theorem comparable {s t b D : ℝ}
    (hb : 0 < b) (hD : b ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : s ≤ D) (hT : t ≤ D) (h : min s b = min t b) :
    b*s ≤ D*t ∧ b*t ≤ D*s := by
  rcases equal_or_above h with he | ⟨hsb, htb⟩
  · subst t
    exact ⟨mul_le_mul_of_nonneg_right hD hs, mul_le_mul_of_nonneg_right hD hs⟩
  · have D0 : 0 ≤ D := hb.le.trans hD
    constructor
    · calc
        b*s ≤ b*D := mul_le_mul_of_nonneg_left hS hb.le
        _ = D*b := mul_comm _ _
        _ ≤ D*t := mul_le_mul_of_nonneg_left htb D0
    · calc
        b*t ≤ b*D := mul_le_mul_of_nonneg_left hT hb.le
        _ = D*b := mul_comm _ _
        _ ≤ D*s := mul_le_mul_of_nonneg_left hsb D0

end SquarePeg.CappedPair
