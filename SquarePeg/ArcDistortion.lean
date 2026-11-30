import Mathlib

namespace SquarePeg

-- Arithmetic consequences of arc-length bounds, not an integration theorem.
theorem rhombus_arc_length_sum (r a b c : ℝ)
    (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    3*r ≤ a+b+c := by linarith

theorem rhombus_arc_excess (r L : ℝ)
    (h : 3*r ≤ L) : 2*r ≤ L-r := by linarith

theorem rhombus_chord_arc_excludes (r L K : ℝ)
    (hr : 0 < r) (h : 3*r ≤ L) (hk : L ≤ K*r)
    (hK : K < 3) : False := by
  have hp := mul_pos (sub_pos.mpr hK) hr
  nlinarith only [h,hk,hp]

theorem rhombus_arc_variance_squared (r L : ℝ)
    (hr : 0 ≤ r) (h : 3*r ≤ L) :
    9*r^2 ≤ L^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ L+3*r by linarith)
  nlinarith only [hp]

theorem rhombus_arc_variance (r L : ℝ)
    (hr : 0 ≤ r) (hL : 0 < L) (h : 3*r ≤ L) :
    8/9 ≤ 1-r^2/L^2 := by
  have hs := rhombus_arc_variance_squared r L hr h
  have hd : r^2/L^2 ≤ (1:ℝ)/9 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    linarith
  linarith

end SquarePeg


namespace SquarePeg

/-- If the signed area is bounded away from zero but low multiplicity
occupies a shrinking support, the high-multiplicity signed area must
retain mass. This is the scalar step, not a winding integral theorem. -/
theorem signed_winding_tail_concentration (lo hi c M d : ℝ)
    (htotal : c ≤ |lo+hi|)
    (hlow : |lo| ≤ M*Real.pi*d^2) :
    c-M*Real.pi*d^2 ≤ |hi| := by
  have h := abs_add lo hi
  linarith only [htotal,hlow,h]

/-- A lower bound on signed winding area forces inverse-square
multiplicity if the support is contained in a disk of radius d. -/
theorem winding_multiplicity_lower (c M d : ℝ)
    (hd : 0 < d) (h : c ≤ M*Real.pi*d^2) :
    c/(Real.pi*d^2) ≤ M := by
  apply (div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hd 2))).2
  simpa only [mul_assoc] using h

end SquarePeg


namespace SquarePeg

/-- A finite dyadic radial crossing budget: if the kth shell of
radius R*(1/2)^k has count bounded by C*2^k, its weighted energy
is bounded by a summable geometric series. -/
theorem dyadic_radial_crossing_budget (R C : ℝ) (N : ℕ → ℝ)
    (hC : 0 ≤ C) (hN : ∀ k, N k ≤ C*2^k) (n : ℕ) :
    (∑ k ∈ Finset.range n, N k*(R*(1/2:ℝ)^k)^2) ≤ 2*C*R^2 := by
  have hstep (k : ℕ) :
      N k*(R*(1/2:ℝ)^k)^2 ≤ (C*R^2)*(1/2:ℝ)^k := by
    calc
      _ ≤ (C*2^k)*(R*(1/2:ℝ)^k)^2 :=
        mul_le_mul_of_nonneg_right (hN k) (sq_nonneg _)
      _ = (C*R^2)*(1/2:ℝ)^k := by
        have hpow : (2:ℝ)^k*(1/2:ℝ)^k=1 := by
          rw [← mul_pow]
          norm_num
        calc
          _ = C*R^2*((2:ℝ)^k*(1/2:ℝ)^k)*(1/2:ℝ)^k := by ring
          _ = _ := by rw [hpow,mul_one]
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (C*R^2)*(1/2:ℝ)^k) =
      2*C*R^2*(1-(1/2:ℝ)^m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (C*R^2)*(1/2:ℝ)^k :=
      Finset.sum_le_sum (fun k _ => hstep k)
    _ = 2*C*R^2*(1-(1/2:ℝ)^n) := hsum n
    _ ≤ _ := by
      have h := mul_nonneg (show 0 ≤ 2*C*R^2 by positivity)
        (pow_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) n)
      nlinarith only [h]

/-- Dense same-ray returns: a gap budget together with a count
bound yields the quadratic radial spacing estimate. -/
theorem radial_return_gap_bound (c R r N g : ℝ)
    (hc : 0 < c) (hR : 0 < R) (hr : 0 < r)
    (hN : 2 ≤ N) (hcount : c < 16*Real.pi*R*r*N)
    (hgap : 0 ≤ g) (hspan : (N-1)*g ≤ r) :
    g ≤ 32*Real.pi*R*r^2/c := by
  have hn : N*g ≤ 2*r := by
    have h := mul_nonneg (show 0 ≤ N-2 by linarith) hgap
    nlinarith only [h,hspan]
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hcount) hgap
  have hscale := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 16*Real.pi*R*r by positivity)
  apply (le_div_iff₀ hc).2
  nlinarith only [hmul,hscale]

end SquarePeg
