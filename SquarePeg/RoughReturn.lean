import SquarePeg.ReturnRank

namespace SquarePeg

private def roughMinor (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- First-row expansion of the scaled Jacobian for the square
with a radial diagonal. The other angles carry derivatives q and w. -/
theorem rough_det (R t p q w : ℝ) :
    let a := 2*R*(1+t)^2
    let b := 2*R*(1-t)^2
    let c := 2*R*(1+t^2)+q*t
    let d := 2*R*t*(1+t^2)-q
    let e := 2*R*(1+t^2)-w*t
    let f := -2*R*t*(1+t^2)-w
    a * roughMinor d d (-c) (-p) (-b) p f (-f) e +
    p * roughMinor c d (-c) b (-b) p e (-f) e +
    a * roughMinor c d (-c) b (-p) p e f e +
    p * roughMinor c d d b (-p) (-b) e f (-f) =
    -4*R*(4*(2*p-q-w)*(1-t^4)^2*R^2 + 8*p*(q-w)*t*(1-t^4)*R +
      p^2*(q+w)*(1+t^2)^2-2*p*q*w*(1+6*t^2+t^4)) := by
  simp only [roughMinor]
  ring

theorem rough_coefficients (p q w t : ℝ) (hp : p ≠ 0) (ht : t ≠ 0)
    (hu : 1-t^4 ≠ 0)
    (ha : 4*(2*p-q-w)*(1-t^4)^2 = 0)
    (hb : 8*p*(q-w)*t*(1-t^4) = 0) :
    p^2*(q+w)*(1+t^2)^2-2*p*q*w*(1+6*t^2+t^4) ≠ 0 := by
  have h₁ := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero 2 hu)
  have h₂ := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hu)).resolve_right ht
  have h₃ := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) hp)
  have hq : q = p := by linarith
  have hw : w = p := by linarith
  rw [hq, hw]
  have h : -8*p^3*t^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 3 hp)) (pow_ne_zero 2 ht)
  convert h using 1
  ring

/-- A signed threshold count cannot agree along a chain from its
zero tail to its nonzero tail. -/
theorem threshold_chain (S : ℕ → ℤ) (n : ℕ)
    (h₀ : S 0 = 0) (hn : S n ≠ 0) :
    ∃ j < n, S j ≠ S (j+1) := by
  by_contra h
  have step : ∀ j < n, S j = S (j+1) := by
    intro j hj
    by_contra hne
    exact h ⟨j,hj,hne⟩
  have zero : ∀ i ≤ n, S i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h₀
    | succ i ih =>
      intro hi
      rw [← step i hi]
      exact ih (Nat.le_of_succ_le hi)
  exact hn (zero n le_rfl)

/-- At a nonzero box center c the signed tuning is exact. -/
theorem threshold_tuning (c t : ℝ) (hc : c ≠ 0) :
    ((c+t/c)^2-(c-t/c)^2)/4 = t := by
  have h : c*(t/c) = t := mul_div_cancel₀ t hc
  linarith

theorem threshold_error (a b c d q : ℝ)
    (ha : |a| ≤ q) (hb : |b| ≤ 4*q) (hc : |c| ≤ 4*q) (hd : |d| ≤ 4*q) :
    |a+b+c-d| ≤ 13*q := by
  rw [abs_le] at *
  constructor <;> linarith

theorem threshold_budget (N q : ℝ) (hn : 0 ≤ N) (hq : 0 ≤ q) :
    40*N*(N+2)^3*q+4*(N+1)*q ≤ 100*(N+2)^4*q := by
  have h₂ := sq_nonneg N
  have h₃ := mul_nonneg hn h₂
  have h₄ := sq_nonneg (N^2)
  have h : 40*N*(N+2)^3+4*(N+1) ≤ 100*(N+2)^4 := by
    linarith only [hn, h₂, h₃, h₄]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hq

theorem rough_midpoint (a b c d : ℝ)
    (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d) :
    |a+c-b| ≤ 3*d := by
  rw [abs_le] at *
  constructor <;> linarith

end SquarePeg
