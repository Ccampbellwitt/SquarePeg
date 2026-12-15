import Mathlib

namespace SquarePeg

/-!
Supporting exact algebra for C4-G sections 8–19.
The geometric input (Jordan collars, relative winding and degree transfer,
component extraction, and first-exit geometry) remains a paper argument.
-/

/-- The two representations of the total localized side charge agree. -/
theorem c4g_equal_strip_charges (m0 m1 delta : ℤ)
    (hd : delta ≠ 0)
    (h : delta * (m0-m1) = -(delta * (m0-m1))) :
    m0 = m1 := by
  have hz : delta * (m0-m1) = 0 := by omega
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact (hd h0).elim
  · omega

/-- Opposite integer ray counts within one unit must both vanish. -/
theorem c4g_zero_diagonal_counts (a b : ℤ)
    (hs : a+b=0) (hlo : -1 ≤ a-b) (hhi : a-b ≤ 1) :
    a=0 ∧ b=0 := by omega

/-- The orientation-weighted middle charges at one prescribed length. -/
theorem c4g_signed_middle_charges (P R C k : ℤ)
    (h1 : R-C+P=2*k) (h2 : R+C-P=0)
    (h3 : -R+C+P= -2*k) :
    R=k ∧ C= -k ∧ P=0 := by omega

/-- The six-order decomposition cancels the right-angle-middle terms. -/
theorem c4g_order_marginal_difference
    (rpos rneg cpos cneg ppos pneg : ℤ) :
    (rpos+cneg+ppos) - (rneg+cpos+ppos) =
      (rpos-rneg)-(cpos-cneg) := by ring

/-- The shared-anchor shear and signed chart reversal identities. -/
theorem c4g_anchored_charge_transfer (lp lm rp rm dp dm : ℤ)
    (h1 : rm= -lp) (h2 : rp= -lm) (h3 : dm= -dp)
    (h4 : lp-lm= -(rp-rm)) (h5 : lp-lm=dp-dm) :
    lm=lp ∧ rp= -lp ∧ rm= -lp ∧ dp=0 ∧ dm=0 := by omega

/-- Row and column constraints force a nonzero cross-arm charge. -/
theorem c4g_straddling_charge (xpp xpm xmp xmm k : ℤ)
    (hr : xpp+xpm=k) (hc : xpp+xmp=0) :
    xpm-xmp=k := by omega

theorem c4g_straddling_nonzero (xpp xpm xmp xmm k : ℤ)
    (hr : xpp+xpm=k) (hc : xpp+xmp=0) (hk : k ≠ 0) :
    xpm ≠ 0 ∨ xmp ≠ 0 := by
  by_contra h
  push_neg at h
  omega

/-- The integer conservation laws alone admit nonzero straddling. -/
theorem c4g_straddling_consistent (k : ℤ) :
    ∃ a b c d : ℤ, a+b=k ∧ c+d= -k ∧ a+c=0 ∧ b+d=0 := by
  exact ⟨0,k,0,-k,by omega,by omega,by omega,by omega⟩

/-- A side vector v and diagonal vector (I+J)v have squared lengths
    in the exact ratio 1:2. -/
theorem c4g_side_diagonal_norm (x y : ℝ) :
    (x-y)^2+(x+y)^2=2*(x^2+y^2) := by ring

/-- Inverse diagonal-to-side chart: (I-J)(I+J)/2 = I. -/
theorem c4g_diagonal_chart_inverse (x y : ℝ) :
    ((x-y)+(x+y))/2=x ∧ ((x+y)-(x-y))/2=y := by
  constructor <;> ring

/-- At a protected scale, a missing-vertex separation bounded by
    three endpoint errors forces at least one large endpoint error. -/
theorem c4g_full_configuration_gap (mu a b c : ℝ)
    (h : 2*mu ≤ a+b+c) : 2*mu/3 ≤ max a (max b c) := by
  have ha := le_max_left a (max b c)
  have hb := le_trans (le_max_left b c) (le_max_right a (max b c))
  have hc := le_trans (le_max_right b c) (le_max_right a (max b c))
  linarith

/-- The angular contraction cannot persist for four steps within
    an angular width of at most a full turn. Angle units: quarter-turns. -/
theorem c4g_four_angular_steps (w0 w1 w2 w3 w4 : ℝ)
    (h0 : 0 ≤ w0) (h4 : w4 ≤ 4)
    (h1 : w0+1 < w1) (h2 : w1+1 < w2)
    (h3 : w2+1 < w3) (h5 : w3+1 < w4) : False := by linarith

/-- Quantitative covering deficit, once the covering theorem and
    geometric interval inequality have been proved separately. -/
theorem c4g_covering_deficit (A core projection selected k : ℝ)
    (hk : 0 ≤ k) (hcover : core/5 ≤ selected)
    (hdef : k*selected ≤ A-projection) :
    projection+k*(core/5) ≤ A := by
  have h := mul_le_mul_of_nonneg_left hcover hk
  linarith

end SquarePeg
