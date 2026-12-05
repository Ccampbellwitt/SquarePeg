import SquarePeg.IntrinsicSpiral

open scoped BigOperators

namespace SquarePeg

/-! Exact scalar support for angular profile rigidity. The topological
phase-map argument, affine-flow classification, approximation of arcs,
and profile compactness are not asserted as Lean theorems here. -/

theorem angular_square_completion_c_norm (x y : ℝ) :
    ((1+x-y)/2)^2+((1+x+y)/2)^2 =
      ((1+x)^2+y^2)/2 := by ring

theorem angular_square_completion_d_norm (x y : ℝ) :
    ((1-x-y)/2)^2+((-1+x-y)/2)^2 =
      ((1-x)^2+y^2)/2 := by ring

theorem angular_affine_balance (a b s0 s1 s2 s3 : ℝ)
    (h : s0+s2=s1+s3) :
    (a*s0+b)+(a*s2+b)-(a*s1+b)-(a*s3+b)=0 := by
  linear_combination a*h

theorem angular_quotient_imaginary (a b : ℝ) :
    (2*a*b)*(a^2-b^2+1)-(a^2-b^2-1)*(2*a*b)=4*a*b := by ring

theorem angular_real_quotient_axes (a b : ℝ)
    (h : (2*a*b)*(a^2-b^2+1)-(a^2-b^2-1)*(2*a*b)=0) :
    a=0 ∨ b=0 := by
  have h' : a*b=0 := by
    rw [angular_quotient_imaginary] at h
    linarith
  exact mul_eq_zero.mp h'

theorem angular_equal_opposite_radii (a b : ℝ) (h : a=0 ∨ b=0) :
    (a+1)^2+b^2=(a-1)^2+b^2 ∨
      a^2+(b+1)^2=a^2+(b-1)^2 := by
  rcases h with h | h
  · left
    rw [h]
    ring
  · right
    rw [h]
    ring

theorem angular_origin_adjacent_radii (a b : ℝ) :
    a^2+b^2=(-b)^2+a^2 := by ring

theorem angular_midpoint_defect_balance
    (f : ℝ → ℝ) (s0 s1 s2 s3 : ℝ) (h : s0+s2=s1+s3) :
    f s0+f s2-f s1-f s3 =
      (f s0+f s2-2*f ((s0+s2)/2))-
      (f s1+f s3-2*f ((s1+s3)/2)) := by
  rw [h]
  ring

theorem angular_phase_determinant (a b c d : ℝ) :
    (a-d)*((b+d)*(c-d)+d*d)
      -d*((-d)*(c-d)-d*d)
      +(-d)*((-d)*d+(b+d)*d)
      = a*b*c-b*c*d+a*c*d-a*b*d := by ring

theorem angular_phase_reciprocal_factor (a b c d p q r s : ℝ)
    (ha : a*p=1) (hb : b*q=1) (hc : c*r=1) (hd : d*s=1) :
    a*b*c-b*c*d+a*c*d-a*b*d = a*b*c*d*(q+s-p-r) := by
  linear_combination b*c*d*ha-a*c*d*hb+a*b*d*hc-a*b*c*hd

theorem angular_reciprocal_affine_zero (a b s0 s1 s2 s3 : ℝ)
    (h : s0+s2=s1+s3) :
    (a*s1+b)+(a*s3+b)-(a*s0+b)-(a*s2+b)=0 := by
  linear_combination -a*h

theorem angular_midpoint_translation_additive (f : ℝ → ℝ)
    (h : ∀ x y : ℝ, 2*f ((x+y)/2)=f x+f y)
    (x y : ℝ) :
    f (x+y)-f 0=(f x-f 0)+(f y-f 0) := by
  have h1 := h x y
  have h2 := h (x+y) 0
  simp only [add_zero] at h2
  linarith

theorem angular_affine_flow_composition (a b c d x : ℝ) :
    a*(c*x+d)+b=(a*c)*x+(a*d+b) := by ring

theorem angular_face_gap (lo hi M e P : ℝ)
    (h : M+2*e+P < hi-lo) :
    P < (hi-M-e)-(lo+e) := by linarith

theorem angular_radial_interval_balance
    (a0 b0 a1 b1 a2 b2 s0 s1 s2 : ℝ)
    (h0 : a0≤s0 ∧ s0≤b0) (h1 : a1≤s1 ∧ s1≤b1)
    (h2 : a2≤s2 ∧ s2≤b2) :
    a0+a2-b1≤s0+s2-s1 ∧ s0+s2-s1≤b0+b2-a1 := by
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

theorem angular_log_ratio_order (c : ℝ) (hc : 0≤c) :
    (2+c)*(2+c)≤(1+c)*(4+c) := by nlinarith

theorem angular_scale_growth (M : ℕ → ℝ) (C K : ℝ)
    (hC : 0≤C) (hK : K≤C) (h0 : M 0≤C)
    (h : ∀ n : ℕ, M (n+1) ≤ max K ((3/2:ℝ)*M n)) :
    ∀ n : ℕ, M n≤C*(3/2:ℝ)^n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hpAll : ∀ k : ℕ, (1:ℝ)≤(3/2:ℝ)^k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k hk =>
        rw [pow_succ]
        nlinarith
    have hp := hpAll (n+1)
    have hCp : C≤C*(3/2:ℝ)^(n+1) := by
      calc
        C = C*1 := by ring
        _ ≤ C*(3/2:ℝ)^(n+1) := mul_le_mul_of_nonneg_left hp hC
    apply (h n).trans
    apply max_le
    · exact hK.trans hCp
    · calc
        (3/2:ℝ)*M n ≤ (3/2:ℝ)*(C*(3/2:ℝ)^n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = C*(3/2:ℝ)^(n+1) := by rw [pow_succ]; ring

theorem angular_weighted_geometric_sum (W : ℕ → ℝ) (C : ℝ)
    (hC : 0≤C) (h : ∀ n : ℕ, W n≤C*(3/4:ℝ)^n) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, W i) ≤
      4*C*(1-(3/4:ℝ)^n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ i ∈ Finset.range n, W i)+W n ≤
          4*C*(1-(3/4:ℝ)^n)+C*(3/4:ℝ)^n := add_le_add ih (h n)
      _ = 4*C*(1-(3/4:ℝ)^(n+1)) := by rw [pow_succ]; ring

end SquarePeg
