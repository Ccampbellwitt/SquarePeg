import SquarePeg.ConcentrationBudget

namespace SquarePeg

/-- Reconstruction with the missing vertex on the negative vertical ray. -/
theorem sweep_radii (x y r : ℝ) :
    ((x+y+r)/2)^2 + ((y-r-x)/2)^2 = (x^2+y^2+r^2+2*r*x)/2 ∧
    ((x-y-r)/2)^2 + ((y-r+x)/2)^2 = (x^2+y^2+r^2-2*r*x)/2 := by
  constructor <;> ring

theorem sweep_center_product (a b x y : ℝ) :
    (a*x+b*y)^2 + (b*x-a*y)^2 = (a^2+b^2)*(x^2+y^2) := by ring

/-- Uniqueness of the larger root (squared half-diagonal) when the
origin lies strictly inside both circumdisks. -/
theorem sweep_root (c v d w : ℝ) (hc : c < v) (hd : d < w)
    (hs : c+v = d+w) (hp : c*v = d*w) : v = w := by
  have h : (v-w)*(v-d) = 0 := by
    nlinarith only [hp, congrArg (fun t : ℝ => t*v) hs]
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- The first outward contact costs one clearance, every later one two. -/
theorem sweep_pack (r : ℕ → ℝ) (base δ : ℝ) (n : ℕ)
    (first : base+δ ≤ r 0)
    (gaps : ∀ j < n, r j + 2*δ ≤ r (j+1)) :
    base+(2*(n:ℝ)+1)*δ ≤ r n := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    have h := ih (fun j hj => gaps j (Nat.lt_succ_of_lt hj))
    rw [Nat.cast_succ]
    linarith [gaps n (Nat.lt_succ_self n)]

theorem sweep_gain (H N p δ r w : ℝ)
    (hN : 1 ≤ N) (hp : 0 < p) (hd : 0 ≤ δ) (hr : 0 < r)
    (hH : H < 2*p*N+5*p/2) (pack : (2*N-1)*δ*r ≤ w) :
    2*H*δ*r ≤ 9*p*w := by
  have h : 2*H ≤ 9*p*(2*N-1) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hd hr.le),
    mul_le_mul_of_nonneg_left pack hp.le]

/-- Combine the end terms, through-crossings and single crossings. -/
theorem grid_overlap (E G Q C H F D U p N : ℝ)
    (hid : H = E+G+Q-C) (hend : E+G ≤ 2*F+2*U)
    (hq : Q ≤ 2*F+2*D*U+2*p*(N-1))
    (hc : -C ≤ F+D*U+p*N) (hp : 0 ≤ p) :
    H ≤ 5*F+(3*D+2)*U+3*p*N := by linarith

theorem grid_dichotomy (H F A cost : ℝ)
    (h : H ≤ 5*F + A + 3*cost) (ha : A ≤ H/4) :
    H/12 ≤ cost ∨ H/10 ≤ F := by
  by_cases hc : H/12 ≤ cost
  · exact Or.inl hc
  · exact Or.inr (by linarith)

/-- One outward continuation step, in units of squared radius. -/
theorem cascade_step (s h W u v : ℝ) (hh : 0 < h)
    (hs : 1+0.8*h ≤ s) (hs' : s ≤ 1+W+0.2*h)
    (hu : 0.27*h < u) (hv : 0.27*h < v) (ht : u+v < 0.76*h) :
    1 < s-u-v ∧ s-u < 1+W ∧ s-v < 1+W := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem cascade_sign (a b c ψ E : ℝ) (he : 0 < E)
    (ha : a ≤ E) (hb : b ≤ E) (hc : -E ≤ c) (hp : ψ ≤ 0.05*E) :
    ψ-4*E+a+b-c < 0 := by linarith

end SquarePeg
