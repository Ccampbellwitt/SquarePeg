import SquarePeg.AnnularMultiscaleTransfer

namespace SquarePeg

/-- Exact coordinate formulas for the opposite-diagonal square completions. -/
theorem diagBridge_completion_identity (ax ay bx bY : ℝ) :
    let px := (ax+bx-ay+bY)/2
    let py := (ay+bY+ax-bx)/2
    let qx := (ax+bx+ay-bY)/2
    let qy := (ay+bY-ax+bx)/2
    px+qx=ax+bx ∧ py+qy=ay+bY ∧
      px-qx=bY-ay ∧ py-qy=ax-bx ∧
      (px-qx)^2+(py-qy)^2=(ax-bx)^2+(ay-bY)^2 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

/-- A perpendicular nonzero translation strictly increases the cross-diagonal distance. -/
theorem diagBridge_shift_strict (D t : ℝ) (ht : 0 < t) :
    D^2 < D^2+t^2 := by
  have h := mul_pos ht ht
  nlinarith

/-- A point inside and a point outside a diameter satisfy a sum bound
    once their depths are bounded by the diameter comparison. -/
theorem diagBridge_diameter_sum (D r e : ℝ) (h : D+r ≤ D+e) :
    0 ≤ -r+e := by linarith

/-- Disk contact estimate in bisector coordinates; c and s are half-angle
    cosine and sine, and the signed distances are bounded by disk depths. -/
theorem diagBridge_disk_sum (r c s dp dq : ℝ)
    (hr : 0 < r) (hc : 0 ≤ c) (hs : 0 < s)
    (hu : c^2+s^2=1)
    (hp : dp ≤ r*(c+s)-r) (hq : dq ≤ r*|c-s|-r) :
    dp+dq ≤ 0 := by
  have hc1 : c ≤ 1 := by
    nlinarith [sq_nonneg s]
  have hs1 : s ≤ 1 := by
    nlinarith [sq_nonneg c]
  rcases le_total s c with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hq
    have hm := mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hc1)
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hq
    have hm := mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hs1)
    nlinarith

/-- At a zero of the sum, a nonzero pair strictly straddles the boundary. -/
theorem diagBridge_balanced_straddle (p q : ℝ)
    (h : p+q=0) (hn : p ≠ 0) : p*q < 0 := by
  have he : q = -p := by linarith
  rw [he]
  have hs : 0 < p*p := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · exact mul_pos_of_neg_of_neg hneg hneg
    · exact mul_pos hpos hpos
  nlinarith

/-- Equal distances and opposite distances can coincide only at a square. -/
theorem diagBridge_equal_and_balanced (p q : ℝ)
    (h : p=q) (hs : p+q=0) : p=0 ∧ q=0 := by
  constructor <;> linarith

/-- A product bound at equal signed distances implies quantitative contact. -/
theorem diagBridge_equal_error (p q e : ℝ)
    (he : 0 ≤ e) (h : p=q) (hp : p*q ≤ e^2) :
    |p| ≤ e := by
  rw [← h] at hp
  by_contra hn
  have hlt : e < |p| := lt_of_not_ge hn
  have hs : 0 < (|p|-e)*(|p|+e) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith [sq_abs p]

end SquarePeg
