import SquarePeg.MissingCornerTransport

namespace SquarePeg

/-- If a square side passes through the protected point, its two
    endpoint distances bound its side length. -/
theorem spatialEscape_side_bound (a b d : ℝ)
    (ha : d ≤ a) (hb : d ≤ b) : 2*d ≤ a+b := by
  linarith

/-- Squared distance to each opposite vertex of an escaping square. -/
theorem spatialEscape_far_vertices (a b d : ℝ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : d ≤ b) :
    5*d^2 ≤ a^2+(a+b)^2 ∧ 5*d^2 ≤ b^2+(a+b)^2 := by
  have ha0 : 0 ≤ a := le_trans hd ha
  have hb0 : 0 ≤ b := le_trans hd hb
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg ha0 hd)
  have h2 := mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hb0 hd)
  have h3 := mul_nonneg (show 0 ≤ a+b-2*d by linarith)
    (show 0 ≤ a+b+2*d by linarith)
  constructor <;> nlinarith

/-- At a simultaneous bottommost and leftmost vertex, a positively
    ordered nonzero quarter-turn pair has a vertical adjacent edge. -/
theorem localExtension_left_corner (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hqx : 0 ≤ -y)
    (hn : 0 < x^2+y^2) : y = 0 ∧ 0 < x := by
  have h : y = 0 := by linarith
  refine ⟨h, ?_⟩
  by_contra hnot
  have hx0 : x = 0 := by linarith
  rw [hx0, h] at hn
  norm_num at hn

/-- The reflected/rightmost version, with the other adjacent edge vertical. -/
theorem localExtension_right_corner (x y : ℝ)
    (hx : x ≤ 0) (hy : 0 ≤ y) (hqy : 0 ≤ x)
    (hn : 0 < x^2+y^2) : x = 0 ∧ 0 < y := by
  have h : x = 0 := by linarith
  refine ⟨h, ?_⟩
  by_contra hnot
  have hy0 : y = 0 := by linarith
  rw [h, hy0] at hn
  norm_num at hn

/-- Near-cap variant: if a left tail contact is leftmost and
    all square vertices have height at least -eps, its quarter-turned
    neighbor is at most eps to its right. -/
theorem localExtension_near_left (y eps : ℝ)
    (hy : -eps ≤ y) (hqx : 0 ≤ -y) : 0 ≤ -y ∧ -y ≤ eps := by
  constructor
  · exact hqx
  · linarith

/-- An odd finite split has at least one odd child. -/
theorem localExtension_odd_child (a b : ℕ)
    (h : (a+b)%2 = 1) : a%2 = 1 ∨ b%2 = 1 := by
  omega

/-- Even total line parity and odd internal parity imply odd mixed parity. -/
theorem localExtension_mixed_odd (a b : ℕ)
    (ha : a%2 = 1) (ht : (a+b)%2 = 0) : b%2 = 1 := by
  omega

/-- A leftmost contact on the exterior tail cannot belong to an
    exact square in the upper cap plus its horizontal tails. -/
theorem localExtension_no_left_tail (l X x y : ℝ)
    (hX : X < l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hqx : 0 ≤ -y)
    (hn : 0 < x^2+y^2) (hq : l ≤ X-y ∨ x = 0) : False := by
  obtain ⟨hy0, hxpos⟩ := localExtension_left_corner x y hx hy hqx hn
  rcases hq with hq | hq <;> linarith

/-- A rightmost contact on the exterior tail cannot belong to an
    exact square in the upper cap plus its horizontal tails. -/
theorem localExtension_no_right_tail (r X x y : ℝ)
    (hX : r < X) (hx : x ≤ 0) (hy : 0 ≤ y) (hqy : 0 ≤ x)
    (hn : 0 < x^2+y^2) (hp : X+x ≤ r ∨ y = 0) : False := by
  obtain ⟨hx0, hypos⟩ := localExtension_right_corner x y hx hy hqy hn
  rcases hp with hp | hp <;> linarith

/-- If the cap drops at most eps below its endpoint line, any
    leftmost exterior contact of a nonzero square is within eps
    of the endpoint abscissa. -/
theorem localExtension_near_tail_gap (l X x y eps : ℝ)
    (hX : X < l) (hx : 0 ≤ x) (hy : -eps ≤ y)
    (hqx : 0 ≤ -y) (hn : 0 < x^2+y^2)
    (hp : l ≤ X+x ∨ y = 0) (hq : l ≤ X-y ∨ x = 0) :
    l-X ≤ eps := by
  rcases hq with hq | hx0
  · linarith
  · rcases hp with hp | hy0
    · linarith
    · rw [hx0, hy0] at hn
      norm_num at hn

end SquarePeg
