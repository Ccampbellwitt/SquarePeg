import SquarePeg.CapSector

/-! At a maximal middle mark, rotate to C = (m,0).
Write A = C + (x,y), B = C + (x-y,x+y). -/
noncomputable section
namespace SquarePeg.ReturnSector

def score (a b c d : ℝ) := a*c + b*d - (a*d - b*c)

theorem corner (m x y : ℝ) :
    score (m+x) y (m+x-y) (x+y) = m*(m+x-y) := by
  unfold score
  ring

theorem outward {m x y : ℝ} (hm : 0 < m) (dir : y ≤ x) :
    m^2 ≤ score (m+x) y (m+x-y) (x+y) := by
  rw [corner]
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr dir)]

theorem incompatible {m x y K a b ε : ℝ} (hm : 0 < m) (dir : y ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ca : a ≤ K*m) (cb : b ≤ K*m)
    (pe : 0 ≤ ε) (margin : ε*K^2 < 1)
    (upper : score (m+x) y (m+x-y) (x+y) ≤ ε*(a*b)) : False := by
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul ca cb hb (ha.trans ca)) pe
  have strict := mul_lt_mul_of_pos_right margin (sq_pos_of_pos hm)
  nlinarith [le_trans (outward hm dir) (le_trans upper bound)]

theorem radial_gap {m w q N σ δ : ℝ}
    (ret : σ ≤ w - m) (sep : δ ≤ q - w) (cap : q ≤ N) :
    σ + δ ≤ N - m := by linarith

end SquarePeg.ReturnSector
