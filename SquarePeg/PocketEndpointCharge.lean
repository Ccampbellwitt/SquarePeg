import SquarePeg.ExactSquareRadiusCoverage

namespace SquarePeg

/-! Scalar certificates for the endpoint-charge pocket forest argument.
No planar topology, integration, or general square-peg theorem is formalized. -/

theorem pocketCharge_turn_difference (a b : ℤ)
    (h : a-b=1 ∨ a-b= -1) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a=0
  · right
    intro hb
    rcases h with h | h <;> omega
  · exact Or.inl ha

theorem pocketCharge_same_sign_count (pos neg equal : ℤ)
    (h : pos-neg ≤ equal+1) (h' : neg-pos ≤ equal+1) :
    |pos-neg| ≤ equal+1 := by
  exact abs_le.mpr ⟨by linarith, h⟩

theorem pocketCharge_exception_budget (w n : ℝ)
    (h : w-1 ≤ n+4) : w ≤ n+5 := by linarith

theorem pocketCharge_integral_bound (s d A I W : ℝ)
    (hs : 0 ≤ s) (hd : 0 < d)
    (h : d*(W-5*A) ≤ s^2*I/2) :
    W ≤ 5*A+s^2*I/(2*d) := by
  have hh : W-5*A ≤ s^2*I/(2*d) := by
    apply (le_div_iff₀ (show 0 < 2*d by linarith)).2
    nlinarith only [h]
  linarith only [hh]

theorem pocketCharge_endpoint_bound (s d A I W : ℝ)
    (hs : 0 ≤ s) (hd : 0 < d)
    (hW : W ≤ 5*A+s^2*I/(2*d))
    (hI : I ≤ 8*Real.pi*s) :
    W ≤ 5*A+4*Real.pi*s^3/d := by
  have hmul : s^2*I ≤ s^2*(8*Real.pi*s) :=
    mul_le_mul_of_nonneg_left hI (sq_nonneg s)
  have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2*d by linarith)
  calc
    W ≤ 5*A+s^2*I/(2*d) := hW
    _ ≤ 5*A+s^2*(8*Real.pi*s)/(2*d) := add_le_add_left hdiv _
    _ = 5*A+4*Real.pi*s^3/d := by field_simp [ne_of_gt hd] <;> ring

theorem pocketCharge_tube_bound (s l d A W : ℝ)
    (hA : A ≤ 4*s*l+4*Real.pi*s^2)
    (hW : W ≤ 5*A+4*Real.pi*s^3/d) :
    W ≤ 20*s*l+20*Real.pi*s^2+4*Real.pi*s^3/d := by
  linarith

theorem pocketCharge_bottleneck_term (s d c : ℝ)
    (hs : 0 ≤ s) (hc : 0 < c) (hd : c*s^2 ≤ d) (hd' : 0 < d) :
    s^3/d ≤ s/c := by
  apply (div_le_div_iff₀ hd' hc).2
  have h := mul_le_mul_of_nonneg_left hd hs
  nlinarith only [h]

theorem pocketCharge_near_square_bound (a b c d e : ℝ)
    (h : a+c=b+d) (ha : a ≤ e) (hc : c ≤ e) (hb : 0 ≤ b) :
    d ≤ 2*e := by linarith

end SquarePeg
