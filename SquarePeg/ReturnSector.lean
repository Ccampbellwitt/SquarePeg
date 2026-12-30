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

/-- Real coordinates of Q and A in the support frame of section 6. -/
theorem moving_dot (m p z d c : ℝ) :
    (m+p)*(m+z-(d+c)) + z*(c-p-d) =
      m*(m+p-z) - (m+p+z)*(d+c) + 2*z*(m+c) := by ring

/-- The angular error has already been bounded on missed chords.
No assumption of a uniform distance to the boundary enters here. -/
theorem transverse {m b d c E : ℝ} (hb : 0 < b) (hc : 0 ≤ m+c)
    (upper : d+c ≤ b → (m+b)*(m+b-(d+c)) + b*(c-b-d) ≤ E) :
    b < d+c ∨ m^2 - E ≤ (m+2*b)*(d+c) := by
  by_cases h : b < d+c
  · exact Or.inl h
  right
  have u := upper (le_of_not_gt h)
  rw [moving_dot] at u
  nlinarith [mul_nonneg hb.le hc]

theorem strong_transverse {m b d c E : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hc : 0 ≤ m+c) (small : (m+2*b)*b < m^2 - E)
    (upper : d+c ≤ b → (m+b)*(m+b-(d+c)) + b*(c-b-d) ≤ E) :
    (b^2 + b^2)/2 < b*(d+c) := by
  rcases transverse hb hc upper with h | h
  · nlinarith [mul_lt_mul_of_pos_left h hb]
  have h' : b < d+c := by
    by_contra! bad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad (by linarith : 0 ≤ m+2*b)))
      (small.trans_le h)
  nlinarith [mul_lt_mul_of_pos_left h' hb]

/-- The angular band in the outgoing argument. The sector bounds at
A and Q are needed only when the corresponding real part is positive. -/
theorem outgoing_gap {x y u v : ℝ} (hx : 0 < x) (hy : y ≤ 0)
    (band : 0 < x+y) (hv : 0 ≤ v)
    (apex : 0 < x+v-y → x+y-u ≤ 0)
    (prediction : 0 < u → u ≤ v) :
    0 < x+v-u ∧ x+v-u < u+v-y := by
  have a := apex (by linarith)
  have b := prediction (by linarith)
  constructor <;> linarith

/-- At the maximum of a cone on the incoming projection, if A
falls at or below the real axis then B is inside the missing sector.
The displacement from C to A is (p,q). -/
theorem incoming_gap {x y p q : ℝ} (hx : 0 < x) (cone : x ≤ y)
    (dir : 0 ≤ p+q) (apex : y+q ≤ 0) :
    0 < y+p+q ∧ y+p+q < x+p-q := by
  constructor <;> linarith

end SquarePeg.ReturnSector
